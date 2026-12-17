module
public import Proofs.integral_closure_valuation_transcendence
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Localization.Module

@[expose] public section
noncomputable section

namespace bounded_height_framework.valuation_transcendence_main
open Polynomial IntermediateField

namespace localization_adjoin_transcendental

variable {k K : Type} [Field k] [Field K] [Algebra k K]

abbrev ideal_span_X (k : Type) [Field k] : Ideal k[X] := Ideal.span {X}

instance ideal_span_X_is_prime : (ideal_span_X k).IsPrime :=
  (Ideal.span_singleton_prime X_ne_zero).mpr prime_X

abbrev localization_at_X (k : Type) [Field k] := Localization.AtPrime (ideal_span_X k)

instance localization_at_X_is_dvr : IsDiscreteValuationRing (localization_at_X k) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain k[X] (P := ideal_span_X k) (by simp [ideal_span_X]) _

theorem mem_prime_compl_iff_coeff_zero_ne_zero {q : k[X]} : q ∈ (ideal_span_X k).primeCompl ↔ q.coeff 0 ≠ 0 := by
  rw [Ideal.mem_primeCompl_iff, ideal_span_X, Ideal.mem_span_singleton, X_dvd_iff]

theorem prime_compl_ne_zero {q : k[X]} (hq : q ∈ (ideal_span_X k).primeCompl) : q ≠ 0 := by
  rintro rfl
  exact mem_prime_compl_iff_coeff_zero_ne_zero.mp hq (coeff_zero _)

theorem reflect_eval_relation {x : K} (hx : x ≠ 0) {N : ℕ} {p : k[X]} (hp : p.natDegree ≤ N) :
    aeval x⁻¹ (reflect N p) * x ^ N = aeval x p := by
  let _ := invertibleOfNonzero hx
  simpa only [aeval_def, invOf_eq_inv] using eval₂_reflect_mul_pow (algebraMap k K) x N p hp

theorem reflect_coeff_zero_eq_coeff_N (N : ℕ) (p : k[X]) : (reflect N p).coeff 0 = p.coeff N := by
  rw [coeff_reflect, revAt_le (Nat.zero_le N), Nat.sub_zero]

theorem reflect_coeff_N_eq_coeff_zero (N : ℕ) (p : k[X]) : (reflect N p).coeff N = p.coeff 0 := by
  rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self]

theorem reflect_natDegree_le {N : ℕ} {p : k[X]} (hp : p.natDegree ≤ N) :
    (reflect N p).natDegree ≤ N :=
  natDegree_reflect_le.trans (max_le le_rfl hp)

theorem transcendental_ne_zero_localization_adjoin_transcendental {t : K} (ht : Transcendental k t) : t ≠ 0 := by
  rintro rfl
  exact ht isAlgebraic_zero

theorem transcendental_inv_localization_adjoin_transcendental {t : K} (ht : Transcendental k t) : Transcendental k t⁻¹ := by
  rintro ⟨q, zero_character_bounded_denominator, hq⟩
  have height_of_finite_family_nonneg := transcendental_ne_zero_localization_adjoin_transcendental ht
  apply ht
  refine ⟨reflect q.natDegree q, by rwa [Ne, reflect_eq_zero_iff], ?_⟩
  have h := reflect_eval_relation (inv_ne_zero height_of_finite_family_nonneg) (le_refl q.natDegree)
  rw [inv_inv, hq] at h
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (inv_ne_zero height_of_finite_family_nonneg))

def adjoin_simple_inv_gen (t : K) : k⟮t⟯ := (AdjoinSimple.gen k t)⁻¹

theorem adjoin_simple_inv_gen_coe (t : K) : (adjoin_simple_inv_gen (k := k) t : K) = t⁻¹ := by
  simp [adjoin_simple_inv_gen]

theorem aeval_adjoin_simple_inv_gen (t : K) (p : k[X]) : ((aeval (adjoin_simple_inv_gen (k := k) t) p : k⟮t⟯) : K) = aeval t⁻¹ p := by
  rw [← adjoin_simple_inv_gen_coe (k := k) t]
  exact (aeval_algebraMap_apply K (adjoin_simple_inv_gen (k := k) t) p).symm

theorem aeval_adjoin_simple_inv_gen_is_unit {t : K} (ht : Transcendental k t) (q : (ideal_span_X k).primeCompl) :
    IsUnit (aeval (adjoin_simple_inv_gen (k := k) t) (q : k[X])) := by
  rw [isUnit_iff_ne_zero]
  intro h
  have h' := congrArg (fun z : k⟮t⟯ => (z : K)) h
  simp only [aeval_adjoin_simple_inv_gen, ZeroMemClass.coe_zero] at h'
  exact transcendental_inv_localization_adjoin_transcendental ht ⟨q, prime_compl_ne_zero q.2, h'⟩

def localization_lift_to_adjoin {t : K} (ht : Transcendental k t) : localization_at_X k →+* k⟮t⟯ :=
  IsLocalization.lift (M := (ideal_span_X k).primeCompl) (g := (aeval (adjoin_simple_inv_gen (k := k) t)).toRingHom)
    (aeval_adjoin_simple_inv_gen_is_unit ht)

def to_polynomial {t : K} (ht : Transcendental k t) : localization_at_X k →+* K :=
  (algebraMap k⟮t⟯ K).comp (localization_lift_to_adjoin ht)

@[instance_reducible]
def algebra_localization_adjoin {t : K} (ht : Transcendental k t) : Algebra (localization_at_X k) k⟮t⟯ :=
  (localization_lift_to_adjoin ht).toAlgebra

theorem localization_lift_mk_coe {t : K} (ht : Transcendental k t) (p : k[X]) (q : (ideal_span_X k).primeCompl) :
    (localization_lift_to_adjoin ht (IsLocalization.mk' (localization_at_X k) p q) : K) = aeval t⁻¹ p / aeval t⁻¹ (q : k[X]) := by
  have hq := aeval_adjoin_simple_inv_gen_is_unit ht q
  have h : localization_lift_to_adjoin ht (IsLocalization.mk' _ p q) = aeval (adjoin_simple_inv_gen (k := k) t) p / aeval (adjoin_simple_inv_gen (k := k) t) (q : k[X]) := by
    rw [localization_lift_to_adjoin, IsLocalization.lift_mk'_spec]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    field_simp [hq.ne_zero]
  rw [h, IntermediateField.coe_div, aeval_adjoin_simple_inv_gen, aeval_adjoin_simple_inv_gen]

theorem localization_lift_algebraMap_poly {t : K} (ht : Transcendental k t) (p : k[X]) :
    (localization_lift_to_adjoin ht (algebraMap k[X] (localization_at_X k) p) : K) = aeval t⁻¹ p := by
  rw [localization_lift_to_adjoin, IsLocalization.lift_eq]
  exact aeval_adjoin_simple_inv_gen t p

theorem localization_lift_algebraMap_C {t : K} (ht : Transcendental k t) (c : k) :
    (localization_lift_to_adjoin ht (algebraMap k[X] (localization_at_X k) (C c)) : K) = algebraMap k K c := by
  rw [localization_lift_algebraMap_poly, aeval_C]

theorem exists_r_mu_bound {t : K} (ht : Transcendental k t) (r : localization_at_X k) :
    ∃ a b : k[X], b ≠ 0 ∧ a.natDegree ≤ b.natDegree ∧ (localization_lift_to_adjoin ht r : K) = aeval t a / aeval t b := by
  obtain ⟨p, q, rfl⟩ := IsLocalization.exists_mk'_eq (ideal_span_X k).primeCompl r
  have height_of_finite_family_nonneg := inv_ne_zero (transcendental_ne_zero_localization_adjoin_transcendental ht)
  set N := max p.natDegree (q : k[X]).natDegree
  have zero_character_bounded_denominator : (reflect N (q : k[X])).coeff N ≠ 0 := by
    rw [reflect_coeff_N_eq_coeff_zero]
    exact mem_prime_compl_iff_coeff_zero_ne_zero.mp q.2
  refine ⟨reflect N p, reflect N q, fun h => zero_character_bounded_denominator (by rw [h, coeff_zero]),
    (reflect_natDegree_le (le_max_left _ _)).trans (le_natDegree_of_ne_zero zero_character_bounded_denominator), ?_⟩
  rw [localization_lift_mk_coe, ← reflect_eval_relation height_of_finite_family_nonneg (le_max_left _ _ : p.natDegree ≤ N),
    ← reflect_eval_relation height_of_finite_family_nonneg (le_max_right _ _ : (q : k[X]).natDegree ≤ N), inv_inv,
    mul_div_mul_right _ _ (pow_ne_zero _ height_of_finite_family_nonneg)]

theorem localization_lift_surjective_from_ratfunc {t : K} (ht : Transcendental k t) {a b : k[X]} (hb : b ≠ 0)
    (hab : a.natDegree ≤ b.natDegree) :
    ∃ r : localization_at_X k, (localization_lift_to_adjoin ht r : K) = aeval t a / aeval t b := by
  have height_of_finite_family_nonneg := transcendental_ne_zero_localization_adjoin_transcendental ht
  have hq : reflect b.natDegree b ∈ (ideal_span_X k).primeCompl := by
    rw [mem_prime_compl_iff_coeff_zero_ne_zero, reflect_coeff_zero_eq_coeff_N]
    exact leadingCoeff_ne_zero.mpr hb
  refine ⟨IsLocalization.mk' _ (reflect b.natDegree a) ⟨_, hq⟩, ?_⟩
  rw [localization_lift_mk_coe, ← reflect_eval_relation height_of_finite_family_nonneg hab, ← reflect_eval_relation height_of_finite_family_nonneg le_rfl]
  exact (mul_div_mul_right _ _ (pow_ne_zero _ height_of_finite_family_nonneg)).symm

theorem localization_lift_injective {t : K} (ht : Transcendental k t) : Function.Injective (localization_lift_to_adjoin ht) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  obtain ⟨p, q, rfl⟩ := IsLocalization.exists_mk'_eq (ideal_span_X k).primeCompl r
  have h := congrArg (fun z : k⟮t⟯ => (z : K)) hr
  simp only [localization_lift_mk_coe, ZeroMemClass.coe_zero, div_eq_zero_iff] at h
  have hp : p = 0 := by
    by_contra hp
    rcases h with h | h
    · exact transcendental_inv_localization_adjoin_transcendental ht ⟨p, hp, h⟩
    · exact transcendental_inv_localization_adjoin_transcendental ht ⟨q, prime_compl_ne_zero q.2, h⟩
  rw [hp, IsLocalization.mk'_zero]

theorem localization_adjoin_instance {t : K} (ht : Transcendental k t) :
    letI := algebra_localization_adjoin ht; IsFractionRing (localization_at_X k) k⟮t⟯ := by
  let _ := algebra_localization_adjoin ht
  have height_of_finite_family_nonneg := transcendental_ne_zero_localization_adjoin_transcendental ht
  have : FaithfulSMul (localization_at_X k) k⟮t⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (localization_lift_injective ht)
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨p, q, hz⟩ := (mem_adjoin_simple_iff k (z : K)).mp z.2
  set N := max p.natDegree q.natDegree
  have hX : (X ^ N : k[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  obtain ⟨x, hx⟩ := localization_lift_surjective_from_ratfunc ht (a := p) hX (by rw [natDegree_X_pow]; exact le_max_left _ _)
  obtain ⟨y, hy⟩ := localization_lift_surjective_from_ratfunc ht (a := q) hX (by rw [natDegree_X_pow]; exact le_max_right _ _)
  refine ⟨x, y, Subtype.ext ?_⟩
  change (z : K) = (localization_lift_to_adjoin ht x : K) / (localization_lift_to_adjoin ht y : K) at *
  rw [hz, hx, hy, map_pow, aeval_X, div_div_div_cancel_right₀ (pow_ne_zero _ height_of_finite_family_nonneg)]

theorem coord_ratios_algebraic (hK : intermediate_field_condition k K) {t : K} (ht : Transcendental k t) :
    Algebra.IsAlgebraic k⟮t⟯ K := by
  have hb : IsTranscendenceBasis k (fun _ : Unit => t) :=
    (algebraicIndependent_unique_type_iff.mpr ht).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [hK.trdeg]; simp)
  have h := hb.isAlgebraic_field
  rwa [Set.range_const] at h

theorem finite_dimensional_adjoin_transcendental_localization_adjoin_transcendental (hK : intermediate_field_condition k K) {t : K} (ht : Transcendental k t) :
    FiniteDimensional k⟮t⟯ K := by
  have := coord_ratios_algebraic hK ht
  have : Algebra.EssFiniteType k K := fg_top_iff.mp hK.fg
  have : Algebra.EssFiniteType k⟮t⟯ K := Algebra.EssFiniteType.of_comp k k⟮t⟯ K
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

theorem aeval_in_valuation_subring_mv_poly_coefficient_bounds {V : ValuationSubring K} (hk : valuation_subring_contains_base k K V) {y : K} (hy : y ∈ V) (p : k[X]) :
    aeval y p ∈ V := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hk _) (pow_mem hy _)

theorem valuation_of_scalar_nonzero_is_one {V : ValuationSubring K} (hk : valuation_subring_contains_base k K V) {c : k} (hc : c ≠ 0) :
    V.valuation (algebraMap k K c) = 1 := by
  have h1 := (V.valuation_le_one_iff _).mpr (hk c)
  have h2 := (V.valuation_le_one_iff _).mpr (hk c⁻¹)
  have kernel_nonzero : V.valuation (algebraMap k K c) ≠ 0 := by simp [hc]
  rw [map_inv₀, map_inv₀] at h2
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr kernel_nonzero)).mp h2)

theorem localization_element_in_valuation_subring {t : K} (ht : Transcendental k t) {V : ValuationSubring K} (hk : valuation_subring_contains_base k K V)
    (htV : t ∉ V) (r : localization_at_X k) : (localization_lift_to_adjoin ht r : K) ∈ V := by
  obtain ⟨p, q, rfl⟩ := IsLocalization.exists_mk'_eq (ideal_span_X k).primeCompl r
  have hu : t⁻¹ ∈ V := (V.mem_or_inv_mem t).resolve_left htV
  have hvu : V.valuation t⁻¹ < 1 := by
    refine lt_of_le_of_ne ((V.valuation_le_one_iff _).mpr hu) fun h => htV ?_
    rw [← V.valuation_le_one_iff, ← inv_inv t, map_inv₀, h, inv_one]
  have hc := valuation_of_scalar_nonzero_is_one hk (mem_prime_compl_iff_coeff_zero_ne_zero.mp q.2)
  have hq : V.valuation (aeval t⁻¹ (q : k[X])) = 1 := by
    rw [← divX_mul_X_add (q : k[X]), map_add, map_mul, aeval_X, aeval_C, add_comm,
      Valuation.map_add_eq_of_lt_left _ ?_, hc]
    rw [hc, map_mul]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr (aeval_in_valuation_subring_mv_poly_coefficient_bounds hk hu _))).trans_lt hvu
  rw [localization_lift_mk_coe, div_eq_mul_inv]
  refine mul_mem (aeval_in_valuation_subring_mv_poly_coefficient_bounds hk hu p) ?_
  rw [← V.valuation_le_one_iff, map_inv₀, hq, inv_one]

theorem integral_iff_mem_all_valuation_subrings (s : Set K) (x : K) :
    (∀ V : ValuationSubring K, s ⊆ V → x ∈ V) ↔ IsIntegral (Subring.closure s) x := by
  have h := congrArg (x ∈ ·) (iInf_valuationSubring_superset (s := s))
  simp only [eq_iff_iff, Subring.mem_iInf, Subtype.forall, Subalgebra.mem_toSubring,
    mem_integralClosure_iff] at h
  exact h

theorem isIntegral_iff_algebraMap_injective {R : Type} [CommRing R] [Algebra R K]
    (hinj : Function.Injective (algebraMap R K)) (x : K) :
    IsIntegral (Subring.closure (Set.range (algebraMap R K))) x ↔ IsIntegral R x := by
  rw [← RingHom.coe_range, Subring.closure_eq]
  let e := RingEquiv.ofBijective (algebraMap R K).rangeRestrict
    ⟨fun a b h => hinj (congrArg Subtype.val h), (algebraMap R K).rangeRestrict_surjective⟩
  constructor
  · intro h
    exact IsIntegral.map_of_comp_eq e.symm.toRingHom (RingHom.id K)
      (RingHom.ext fun y => congrArg Subtype.val (e.apply_symm_apply y)) h
  · intro h
    exact IsIntegral.map_of_comp_eq (algebraMap R K).rangeRestrict (RingHom.id K) rfl h

theorem transcendental_adjoin_subset_valuation (hK : intermediate_field_condition k K) {t : K} (ht : Transcendental k t)
    {V : ValuationSubring K} (hV : (k⟮t⟯ : Set K) ⊆ V) (y : K) : y ∈ V := by
  have := coord_ratios_algebraic hK ht
  have hy : IsIntegral k⟮t⟯ y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  refine (integral_iff_mem_all_valuation_subrings _ y).mpr ?_ V hV
  exact IsIntegral.map_of_comp_eq
    ((algebraMap k⟮t⟯ K).codRestrict _ fun z => Subring.subset_closure z.2) (RingHom.id K) rfl hy

theorem adjoin_subset_of_valuation_membership {t : K} (ht : Transcendental k t) {V : ValuationSubring K}
    (hV : ∀ r, (localization_lift_to_adjoin ht r : K) ∈ V) (htV : t ∈ V) : (k⟮t⟯ : Set K) ⊆ V := by
  intro z hz
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff k z).mp hz
  have hk : valuation_subring_contains_base k K V := fun c => by
    simpa only [localization_lift_algebraMap_C] using hV (algebraMap k[X] _ (C c))
  rw [div_eq_mul_inv]
  refine mul_mem (aeval_in_valuation_subring_mv_poly_coefficient_bounds hk htV p) ?_
  by_cases hq : q = 0
  · simp [hq]
  · obtain ⟨r, hr⟩ := localization_lift_surjective_from_ratfunc ht (a := 1) hq (by simp)
    rw [map_one, one_div] at hr
    exact hr ▸ hV r

theorem mem_iff_valuation_subrings (hK : intermediate_field_condition k K) {t : K} (ht : Transcendental k t) (x : K) :
    x ∈ elements_in_all_valuation_rings_not_containing_t k K t ↔ ∀ V : ValuationSubring K, Set.range (to_polynomial ht) ⊆ V → x ∈ V := by
  simp only [elements_in_all_valuation_rings_not_containing_t, Set.mem_ofPred_eq]
  constructor
  · intro hx V hV
    have hV' : ∀ r, (localization_lift_to_adjoin ht r : K) ∈ V := fun r => hV ⟨r, rfl⟩
    by_cases htV : t ∈ V
    · exact transcendental_adjoin_subset_valuation hK ht (adjoin_subset_of_valuation_membership ht hV' htV) x
    · exact hx V (fun c => by simpa only [localization_lift_algebraMap_C] using hV' (algebraMap k[X] _ (C c))) htV
  · intro hx O hk t_in_o
    exact hx O (Set.range_subset_iff.mpr (localization_element_in_valuation_subring ht hk t_in_o))

end localization_adjoin_transcendental

open localization_adjoin_transcendental in
theorem fraction_ring_module_basis_valuation_transcendence_main_3 : localization_adjoin_transcendental := by
  intro k K _ _ _ _ hK t ht
  let _ := algebra_localization_adjoin ht
  let _ : Algebra (localization_at_X k) K := (to_polynomial ht).toAlgebra
  have : IsScalarTower (localization_at_X k) k⟮t⟯ K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := localization_adjoin_instance ht
  have := finite_dimensional_adjoin_transcendental_localization_adjoin_transcendental hK ht
  have := coord_ratios_algebraic hK ht
  have : Algebra.IsSeparable k⟮t⟯ K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Module.IsTorsionFree (localization_at_X k) K := .trans_faithfulSMul (localization_at_X k) k⟮t⟯ K
  have : Module.Free (localization_at_X k) (integralClosure (localization_at_X k) K) :=
    IsIntegralClosure.module_free (localization_at_X k) k⟮t⟯ K _
  have : Module.Finite (localization_at_X k) (integralClosure (localization_at_X k) K) :=
    IsIntegralClosure.finite (localization_at_X k) k⟮t⟯ K _
  have : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure (localization_at_X k) K)
      (nonZeroDivisors (localization_at_X k))) K :=
    IsIntegralClosure.isLocalization (localization_at_X k) k⟮t⟯ K _
  let b := (Module.Free.chooseBasis (localization_at_X k) (integralClosure (localization_at_X k) K)).reindex
    (Fintype.equivFin _)
  let witt_frobenius_correction_poly := b.localizationLocalization k⟮t⟯ (nonZeroDivisors (localization_at_X k)) K
  have h_derivative_bound_3 : ⇑witt_frobenius_correction_poly = fun l => (b l : K) := funext fun l => b.localizationLocalization_apply _ _ _ l
  have hinj : Function.Injective (algebraMap (localization_at_X k) K) :=
    (algebraMap k⟮t⟯ K).injective.comp (localization_lift_injective ht)
  refine ⟨_, fun l => (b l : K), h_derivative_bound_3 ▸ witt_frobenius_correction_poly.linearIndependent, h_derivative_bound_3 ▸ witt_frobenius_correction_poly.span_eq, fun x => ?_⟩
  have hmem : x ∈ elements_in_all_valuation_rings_not_containing_t k K t ↔ x ∈ integralClosure (localization_at_X k) K := by
    rw [mem_iff_valuation_subrings hK ht, integral_iff_mem_all_valuation_subrings, mem_integralClosure_iff]
    exact isIntegral_iff_algebraMap_injective hinj x
  rw [hmem]
  constructor
  · intro hx
    choose a c hc0 total_coeff_degree heq using fun l => exists_r_mu_bound ht (b.repr ⟨x, hx⟩ l)
    refine ⟨a, c, hc0, total_coeff_degree, ?_⟩
    refine (congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)).symm.trans ?_
    push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, ← heq l]
    rfl
  · rintro ⟨a, c, hc0, total_coeff_degree, rfl⟩
    refine sum_mem fun l _ => ?_
    obtain ⟨r, hr⟩ := localization_lift_surjective_from_ratfunc ht (hc0 l) (total_coeff_degree l)
    rw [← hr]
    exact mul_mem (Subalgebra.algebraMap_mem _ r) (b l).2

end bounded_height_framework.valuation_transcendence_main
