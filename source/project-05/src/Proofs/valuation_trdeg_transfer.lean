module
public import Proofs.kaehler_differential_valuation
public import Proofs.integral_closure_transcendental
public import Mathlib.RingTheory.Unramified.LocalRing

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
namespace uniformizer_divisibility_closure

open Polynomial IntermediateField IsLocalRing
open scoped IntermediateField.algebraAdjoinAdjoin

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem coord_ratios_algebraic (pred_trace : Algebra.trdeg k K = 1) {π : K} (hπ : Transcendental k π) :
    Algebra.IsAlgebraic k⟮π⟯ K := by
  have hb : IsTranscendenceBasis k ![π] :=
    (algebraicIndependent_iff_transcendental.mpr hπ).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [pred_trace]; simp)
  have halg := hb.isAlgebraic_field
  have hr : Set.range ![π] = {π} := by simp
  rw [hr] at halg
  exact halg

theorem essentially_finite_type_for_simple_transcendental (t : K) : Algebra.EssFiniteType k k⟮t⟯ := by
  have : Algebra.FiniteType k (Algebra.adjoin k ({t} : Set K)) :=
    ⟨(Subalgebra.fg_top _).2 ⟨{t}, by simp⟩⟩
  have : Algebra.EssFiniteType (Algebra.adjoin k ({t} : Set K)) k⟮t⟯ :=
    .of_isLocalization k⟮t⟯ (nonZeroDivisors _)
  exact .comp k (Algebra.adjoin k ({t} : Set K)) k⟮t⟯

theorem finite_dimensional_over_transcendental_adjoin {t π : K} (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K)
    (hπ : Transcendental k π) : FiniteDimensional k⟮π⟯ K := by
  have := coord_ratios_algebraic (transcendental_degree_one_fundamentals.transcendental_degree_one t ht hfin) hπ
  have := essentially_finite_type_for_simple_transcendental (k := k) t
  have : Algebra.EssFiniteType k K := .comp k k⟮t⟯ K
  have : Algebra.EssFiniteType k⟮π⟯ K := .of_comp k k⟮π⟯ K
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

variable (k) in
abbrev interval_index_set (O : ValuationSubring K) (π : K) : ValuationSubring k⟮π⟯ := O.comap (algebraMap k⟮π⟯ K)

variable (k) in
def valuation_subring_comap_ring_hom_valuation_comap_transcendence_degree_one (O : ValuationSubring K) (π : K) : interval_index_set k O π →+* O where
  toFun r := ⟨algebraMap k⟮π⟯ K r, ValuationSubring.mem_comap.1 r.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)

instance (O : ValuationSubring K) (π : K) : Algebra (interval_index_set k O π) O := (valuation_subring_comap_ring_hom_valuation_comap_transcendence_degree_one k O π).toAlgebra

variable {O : ValuationSubring K} {π : K}

instance : IsLocalHom (algebraMap (interval_index_set k O π) O) := by
  refine ⟨fun r hr => ?_⟩
  obtain ⟨w, hw⟩ := hr.exists_left_inv
  have hK : (w : K) * algebraMap k⟮π⟯ K r = 1 := congrArg Subtype.val hw
  have hr0 : (r : k⟮π⟯) ≠ 0 := by
    rintro h
    rw [h, map_zero, mul_zero] at hK
    exact zero_ne_one hK
  have hinv : (r : k⟮π⟯)⁻¹ ∈ interval_index_set k O π := by
    rw [ValuationSubring.mem_comap, map_inv₀, ← eq_inv_of_mul_eq_one_left hK]
    exact w.2
  exact IsUnit.of_mul_eq_one (b := ⟨_, hinv⟩) (Subtype.ext (mul_inv_cancel₀ hr0))

theorem valuation_lt_one_for_maximal_ideal_element (hπ : is_uniformizer_valuation_transcendence_main K O π) : O.valuation π < 1 :=
  (hπ.2.2 π hπ.1).2 ⟨1, O.one_mem, (mul_one π).symm⟩

theorem maximal_ideal_maps_to_span_aeval (hπ : is_uniformizer_valuation_transcendence_main K O π) :
    (maximalIdeal (interval_index_set k O π)).map (algebraMap (interval_index_set k O π) O) = maximalIdeal O := by
  let pi_element : interval_index_set k O π := ⟨⟨π, mem_adjoin_simple_self k π⟩, ValuationSubring.mem_comap.2 hπ.1⟩
  have h_pi_in_sq : pi_element ∈ maximalIdeal (interval_index_set k O π) := by
    intro hu
    have hm : algebraMap (interval_index_set k O π) O pi_element ∈ maximalIdeal O :=
      (ValuationSubring.valuation_lt_one_iff O _).2 (valuation_lt_one_for_maximal_ideal_element hπ)
    exact hm (hu.map _)
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun x hx => map_nonunit _ x hx) fun x hx => ?_
  rw [ValuationSubring.valuation_lt_one_iff] at hx
  obtain ⟨y, hy, hxy⟩ := (hπ.2.2 x x.2).1 hx
  have : x = algebraMap (interval_index_set k O π) O pi_element * ⟨y, hy⟩ := Subtype.ext hxy
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ h_pi_in_sq)

theorem char_zero_residue_field_comap [CharZero k] (hO : valuation_subring_contains_base k K O) :
    CharZero (ResidueField (interval_index_set k O π)) := by
  let f : k →+* interval_index_set k O π := (algebraMap k k⟮π⟯).codRestrict (interval_index_set k O π) fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hO c
  exact charZero_of_injective_ringHom ((residue _).comp f).injective

theorem residue_is_algebraic_when_extension_algebraic (halg : Algebra.IsAlgebraic k⟮π⟯ K) (u : O) :
    IsAlgebraic (ResidueField (interval_index_set k O π)) (residue O u) := by
  obtain ⟨p, hp0, hpu⟩ := halg.isAlgebraic (u : K)
  obtain ⟨i, hi, hmax⟩ := p.support.exists_max_image
    (fun j => O.valuation (algebraMap k⟮π⟯ K (p.coeff j))) (nonempty_support_iff.2 hp0)
  have hc : p.coeff i ≠ 0 := mem_support_iff.1 hi
  set q := p * C (p.coeff i)⁻¹ with hq
  have hqc : ∀ n, q.coeff n ∈ interval_index_set k O π := by
    intro n
    rw [ValuationSubring.mem_comap, hq, coeff_mul_C]
    apply ValuationSubring.mem_of_valuation_le_one
    rw [map_mul, map_mul, map_inv₀, map_inv₀]
    by_cases hn : n ∈ p.support
    · exact mul_inv_le_one_of_le₀ (hmax n hn) zero_le
    · rw [notMem_support_iff.1 hn]
      simp
  obtain ⟨q', hq'⟩ := (mem_lifts (f := (interval_index_set k O π).subtype) q).1 ((lifts_iff_coeff_lifts q).2 fun n => ⟨⟨_, hqc n⟩, rfl⟩)
  have h_inv_ge_one : q'.coeff i = 1 := by
    apply Subtype.ext
    have h := congrArg (coeff · i) hq'
    simpa [coeff_map, hq, coeff_mul_C, hc] using h
  refine ⟨q'.map (residue _), fun h => ?_, ?_⟩
  · have h' := congrArg (coeff · i) h
    simp [coeff_map, h_inv_ge_one] at h'
  · have h1 : (algebraMap (ResidueField (interval_index_set k O π)) (ResidueField O)).comp (residue _) =
        (residue O).comp (algebraMap (interval_index_set k O π) O) := RingHom.ext fun x => by simp
    have h2 : O.subtype.comp (algebraMap (interval_index_set k O π) O) =
        (algebraMap k⟮π⟯ K).comp (interval_index_set k O π).subtype := RingHom.ext fun _ => rfl
    have h3 : q'.eval₂ (algebraMap (interval_index_set k O π) O) u = 0 := by
      apply Subtype.ext
      have h := Polynomial.hom_eval₂ q' (algebraMap (interval_index_set k O π) O) O.subtype u
      rw [h2, ← eval₂_map, hq'] at h
      rw [ZeroMemClass.coe_zero]
      refine h.trans ?_
      rw [← aeval_def]
      change aeval (u : K) q = 0
      rw [hq, aeval_mul, hpu, zero_mul]
    rw [aeval_def, eval₂_map, h1, ← Polynomial.hom_eval₂, h3, map_zero]

theorem residue_field_extension_separable [CharZero k] (hO : valuation_subring_contains_base k K O) (halg : Algebra.IsAlgebraic k⟮π⟯ K) :
    Algebra.IsSeparable (ResidueField (interval_index_set k O π)) (ResidueField O) := by
  have := char_zero_residue_field_comap (π := π) hO
  have : Algebra.IsAlgebraic (ResidueField (interval_index_set k O π)) (ResidueField O) :=
    ⟨fun x => by
      obtain ⟨u, rfl⟩ := residue_surjective x
      exact residue_is_algebraic_when_extension_algebraic halg u⟩
  exact Algebra.IsAlgebraic.isSeparable_of_perfectField

variable (k) in
abbrev kaehler_submodule_span_valuation_comap_transcendence_degree_one (O : ValuationSubring K) (π : K) : Submodule O Ω[K⁄k] :=
  Submodule.span O {KaehlerDifferential.D k K π}

theorem kaehler_submodule_smul_closed {a : K} (ha : a ∈ O) {w : Ω[K⁄k]} (hw : w ∈ kaehler_submodule_span_valuation_comap_transcendence_degree_one k O π) :
    a • w ∈ kaehler_submodule_span_valuation_comap_transcendence_degree_one k O π := by
  have h := Submodule.smul_mem _ (⟨a, ha⟩ : O) hw
  rwa [← algebraMap_smul K] at h

theorem kaehler_submodule_mem_iff {w : Ω[K⁄k]} :
    w ∈ kaehler_submodule_span_valuation_comap_transcendence_degree_one k O π ↔ ∃ a ∈ O, w = a • KaehlerDifferential.D k K π := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, (algebraMap_smul K a _).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, (algebraMap_smul K (⟨a, ha⟩ : O) _).symm⟩

theorem kaehler_submodule_product_closed {a b : K} (ha : a ∈ O) (hb : b ∈ O)
    (algebra_map_prod : KaehlerDifferential.D k K a ∈ kaehler_submodule_span_valuation_comap_transcendence_degree_one k O π)
    (h_param_power_bound : KaehlerDifferential.D k K b ∈ kaehler_submodule_span_valuation_comap_transcendence_degree_one k O π) :
    KaehlerDifferential.D k K (a * b) ∈ kaehler_submodule_span_valuation_comap_transcendence_degree_one k O π := by
  rw [Derivation.leibniz]
  exact add_mem (kaehler_submodule_smul_closed ha h_param_power_bound) (kaehler_submodule_smul_closed hb algebra_map_prod)

theorem kaehler_diff_inverse_in_val_ring {a : K} (ha : a⁻¹ ∈ O) (algebra_map_prod : KaehlerDifferential.D k K a ∈ kaehler_submodule_span_valuation_comap_transcendence_degree_one k O π) :
    KaehlerDifferential.D k K a⁻¹ ∈ kaehler_submodule_span_valuation_comap_transcendence_degree_one k O π := by
  rw [Derivation.leibniz_inv]
  exact kaehler_submodule_smul_closed (neg_mem (pow_mem ha 2)) algebra_map_prod

theorem aeval_in_valuation_subring_mv_poly_coefficient_bounds (hO : valuation_subring_contains_base k K O) (pi_in_ring : π ∈ O) (p : k[X]) : aeval π p ∈ O := by
  let A : Subalgebra k K := { O.toSubring with algebraMap_mem' := hO }
  have h := (aeval (⟨π, pi_in_ring⟩ : A) p).2
  rw [aeval_subalgebra_coe] at h
  exact h

theorem kaehler_diff_aeval_pi_in_maximal_ideal (hO : valuation_subring_contains_base k K O) (pi_in_ring : π ∈ O) (p : k[X]) :
    KaehlerDifferential.D k K (aeval π p) ∈ kaehler_submodule_span_valuation_comap_transcendence_degree_one k O π := by
  rw [Derivation.map_aeval]
  exact kaehler_submodule_smul_closed (aeval_in_valuation_subring_mv_poly_coefficient_bounds hO pi_in_ring _) (Submodule.subset_span rfl)

theorem valuation_of_scalar_nonzero_is_one (hO : valuation_subring_contains_base k K O) {c : k} (hc : c ≠ 0) :
    O.valuation (algebraMap k K c) = 1 := by
  have hu : IsUnit (⟨_, hO c⟩ : O) := IsUnit.of_mul_eq_one (b := ⟨_, hO c⁻¹⟩)
    (Subtype.ext (by simp [hc]))
  exact (O.valuation_eq_one_iff _).1 hu

theorem valuation_one_of_coprime (hO : valuation_subring_contains_base k K O) (hπ : is_uniformizer_valuation_transcendence_main K O π) {f : k[X]}
    (hf : f.coeff 0 ≠ 0) : O.valuation (aeval π f) = 1 := by
  obtain ⟨g, hg⟩ := X_dvd_sub_C (p := f)
  have hf' : aeval π f = algebraMap k K (f.coeff 0) + π * aeval π g := by
    have h := congrArg (aeval π) hg
    rw [map_sub, aeval_C, map_mul, aeval_X] at h
    rw [← h]
    ring
  have hc := valuation_of_scalar_nonzero_is_one hO hf
  rw [hf', Valuation.map_add_eq_of_lt_left, hc]
  rw [hc, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (O.valuation_le_one ⟨_, aeval_in_valuation_subring_mv_poly_coefficient_bounds hO hπ.1 g⟩))
    (valuation_lt_one_for_maximal_ideal_element hπ)

theorem kaehler_diff_adjoin_element_in_maximal_ideal (hO : valuation_subring_contains_base k K O) (hπ : is_uniformizer_valuation_transcendence_main K O π) (r : k⟮π⟯)
    (hr : (r : K) ∈ O) : KaehlerDifferential.D k K (r : K) ∈ kaehler_submodule_span_valuation_comap_transcendence_degree_one k O π := by
  obtain ⟨p, q, hpq⟩ := (mem_adjoin_simple_iff k (r : K)).1 r.2
  by_cases hp : p = 0
  · rw [hpq, hp, map_zero, zero_div, map_zero]
    exact zero_mem _
  by_cases hq : q = 0
  · rw [hpq, hq, map_zero, div_zero, map_zero]
    exact zero_mem _
  obtain ⟨p₀, hp₀, hpX⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  obtain ⟨q₀, hq₀, hqX⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq 0
  rw [map_zero, sub_zero] at hp₀ hpX hq₀ hqX
  have neg_j_matrix_linear_form := valuation_one_of_coprime hO hπ (fun h => hpX (X_dvd_iff.2 h))
  have h_zmod2 := valuation_one_of_coprime hO hπ (fun h => hqX (X_dvd_iff.2 h))
  have h_log_height_nonneg_2 : aeval π q₀ ≠ 0 := fun h => by
    rw [h, map_zero] at h_zmod2
    exact zero_ne_one h_zmod2
  have pi_ne_zero_2 : π ≠ 0 := hπ.2.1
  set b := p.rootMultiplicity 0
  set a := q.rootMultiplicity 0
  have hr' : (r : K) * (π ^ a * aeval π q₀) = π ^ b * aeval π p₀ := by
    rw [hpq, hp₀, hq₀, map_mul, map_mul, map_pow, map_pow, aeval_X]
    field_simp
  have hab : a ≤ b := by
    have boolean_component_weight := congrArg O.valuation hr'
    simp only [map_mul, map_pow, neg_j_matrix_linear_form, h_zmod2, mul_one] at boolean_component_weight
    have hle : O.valuation π ^ b ≤ O.valuation π ^ a := by
      rw [← boolean_component_weight]
      exact mul_le_of_le_one_left' (O.valuation_le_one ⟨_, hr⟩)
    exact (pow_le_pow_iff_right_of_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 pi_ne_zero_2))
      (valuation_lt_one_for_maximal_ideal_element hπ)).1 hle
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hab
  have phi_sum_le_r : (r : K) = aeval π (X ^ c * p₀) * (aeval π q₀)⁻¹ := by
    rw [hc, pow_add] at hr'
    have h1 : (r : K) * aeval π q₀ = π ^ c * aeval π p₀ :=
      mul_left_cancel₀ (pow_ne_zero a pi_ne_zero_2) (by linear_combination hr')
    rw [map_mul, map_pow, aeval_X, eq_mul_inv_iff_mul_eq₀ h_log_height_nonneg_2]
    exact h1
  rw [phi_sum_le_r]
  have hinv : (aeval π q₀)⁻¹ ∈ O := O.mem_of_valuation_le_one _ (by rw [map_inv₀, h_zmod2, inv_one])
  exact kaehler_submodule_product_closed (aeval_in_valuation_subring_mv_poly_coefficient_bounds hO hπ.1 _) hinv (kaehler_diff_aeval_pi_in_maximal_ideal hO hπ.1 _)
    (kaehler_diff_inverse_in_val_ring hinv (kaehler_diff_aeval_pi_in_maximal_ideal hO hπ.1 _))

theorem exists_integral_clearenominator [CharZero k] (hO : valuation_subring_contains_base k K O) (pi_in_ring : π ∈ O) (h_transcendental : Transcendental k π)
    [FiniteDimensional k⟮π⟯ K] (u : K) (hu : u ∈ O) :
    ∃ b ∈ integralClosure (Algebra.adjoin k ({π} : Set K)) K,
      ∃ c ∈ integralClosure (Algebra.adjoin k ({π} : Set K)) K, O.valuation c = 1 ∧ u * c = b := by
  have := integral_closure_module_basis.principal_ideal_ring_for_transcendental_adjoin h_transcendental
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  set A := Algebra.adjoin k ({π} : Set K)
  set C := integralClosure A K
  have : IsDedekindDomain C := integralClosure.isDedekindDomain A k⟮π⟯ K
  have : IsFractionRing C K := IsIntegralClosure.isFractionRing_of_finite_extension A k⟮π⟯ K C
  have h_param_scheme : ∀ c : C, (c : K) ∈ O := fun c => (integral_closure_module_basis.integral_closure_characterization_transcendental_adjoin_structure π c).2 c.2 O hO pi_in_ring
  let J : FractionalIdeal (nonZeroDivisors C) K := 1 ⊔ FractionalIdeal.spanSingleton _ u
  have left_kernel_of_one_minus_eps : (J : Submodule C K) = 1 ⊔ Submodule.span C {u} := by
    simp [J, FractionalIdeal.coe_spanSingleton]
  have h_one_le_j : (1 : K) ∈ J := by
    rw [← FractionalIdeal.mem_coe, left_kernel_of_one_minus_eps]
    exact Submodule.mem_sup_left (Submodule.mem_one.2 ⟨1, map_one _⟩)
  have u_in_recurrence : u ∈ J := by
    rw [← FractionalIdeal.mem_coe, left_kernel_of_one_minus_eps]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
  have j_squared_eq_neg_one : J ≠ 0 := fun h => by
    rw [h, FractionalIdeal.mem_zero_iff] at h_one_le_j
    exact one_ne_zero h_one_le_j
  have h_all_in_o : ∀ y ∈ J, y ∈ O := by
    intro y hy
    rw [← FractionalIdeal.mem_coe, left_kernel_of_one_minus_eps, Submodule.mem_sup] at hy
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hy
    obtain ⟨c₁, rfl⟩ := Submodule.mem_one.1 hy₁
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.1 hy₂
    refine add_mem (h_param_scheme c₁) ?_
    rw [Algebra.smul_def]
    exact mul_mem (h_param_scheme c₂) hu
  have key : ∃ x ∈ J⁻¹, ¬ O.valuation x < 1 := by
    by_contra! cubic_diophantine_bound_for_helper_fn
    have h1 : (1 : K) ∈ J * J⁻¹ := by
      rw [mul_inv_cancel₀ j_squared_eq_neg_one]
      exact FractionalIdeal.one_mem_one _
    have : O.valuation (1 : K) < 1 := by
      refine FractionalIdeal.mul_induction_on h1 (fun i hi j hj => ?_) (fun x y hx hy => ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (O.valuation_le_one ⟨i, h_all_in_o i hi⟩)) (cubic_diophantine_bound_for_helper_fn j hj)
      · exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
    rw [map_one] at this
    exact lt_irrefl _ this
  obtain ⟨x, hx, hxv⟩ := key
  rw [FractionalIdeal.mem_inv_iff j_squared_eq_neg_one] at hx
  obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).1 (hx 1 h_one_le_j)
  obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff _).1 (hx u u_in_recurrence)
  rw [mul_one] at hc
  refine ⟨b, b.2, c, c.2, ?_, ?_⟩
  · have hc' : (c : K) = x := hc
    rw [hc']
    exact le_antisymm (O.valuation_le_one ⟨x, hc' ▸ h_param_scheme c⟩) (not_lt.1 hxv)
  · have hc' : (c : K) = x := hc
    have hb' : (b : K) = x * u := hb
    rw [hc', hb', mul_comm]

theorem essential_finite_type_of_adjoin [CharZero k] (hO : valuation_subring_contains_base k K O) (pi_in_ring : π ∈ O)
    (h_transcendental : Transcendental k π) [FiniteDimensional k⟮π⟯ K] : Algebra.EssFiniteType (interval_index_set k O π) O := by
  have := integral_closure_module_basis.principal_ideal_ring_for_transcendental_adjoin h_transcendental
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  set A := Algebra.adjoin k ({π} : Set K)
  set C := integralClosure A K
  have : Module.Finite A C := IsIntegralClosure.finite A k⟮π⟯ K C
  have h_param_scheme : ∀ c : C, (c : K) ∈ O := fun c => (integral_closure_module_basis.integral_closure_characterization_transcendental_adjoin_structure π c).2 c.2 O hO pi_in_ring
  obtain ⟨g, hg⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra A C).FG)
  let tocomputable_with_exp_bound : C → O := fun c => ⟨c, h_param_scheme c⟩
  classical
  have hmem : ∀ c : C, tocomputable_with_exp_bound c ∈ Algebra.adjoin (interval_index_set k O π) ((g.image tocomputable_with_exp_bound : Finset O) : Set O) := by
    intro c
    have hc : c ∈ Algebra.adjoin A (g : Set C) := hg ▸ Algebra.mem_top
    induction hc using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
    | algebraMap a =>
      let r : interval_index_set k O π := ⟨⟨(a : K), IntermediateField.algebra_adjoin_le_adjoin k _ a.2⟩,
        ValuationSubring.mem_comap.2 (h_param_scheme (algebraMap A C a))⟩
      have : tocomputable_with_exp_bound (algebraMap A C a) = algebraMap (interval_index_set k O π) O r := rfl
      rw [this]
      exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ hx hy =>
      have : tocomputable_with_exp_bound (x + y) = tocomputable_with_exp_bound x + tocomputable_with_exp_bound y := rfl
      rw [this]
      exact add_mem hx hy
    | mul x y _ _ hx hy =>
      have : tocomputable_with_exp_bound (x * y) = tocomputable_with_exp_bound x * tocomputable_with_exp_bound y := rfl
      rw [this]
      exact mul_mem hx hy
  rw [Algebra.essFiniteType_iff]
  refine ⟨g.image tocomputable_with_exp_bound, fun u => ?_⟩
  obtain ⟨b, hb, c, hc, hvc, hbc⟩ := exists_integral_clearenominator hO pi_in_ring h_transcendental u u.2
  refine ⟨tocomputable_with_exp_bound ⟨c, hc⟩, hmem _, (O.valuation_eq_one_iff _).2 hvc, ?_⟩
  have : u * tocomputable_with_exp_bound ⟨c, hc⟩ = tocomputable_with_exp_bound ⟨b, hb⟩ := Subtype.ext hbc
  rw [this]
  exact hmem _

end uniformizer_divisibility_closure

open uniformizer_divisibility_closure in
theorem main_result_74 : uniformizer_divisibility_closure := by
  intro k K _ _ _ _ t ht hfin O π hO hπ u hu
  have h_transcendental := transcendental_degree_one_fundamentals.uniformizer_transcendental_transcendental_degree_one_fundamentals hO hπ
  have pred_trace := transcendental_degree_one_fundamentals.transcendental_degree_one t ht hfin
  have halg := coord_ratios_algebraic pred_trace h_transcendental
  have := finite_dimensional_over_transcendental_adjoin ht hfin h_transcendental
  obtain ⟨bas, scaled_transcendence_basis⟩ := kaehler_differential_basis.exists_wronskian_pair_injective pred_trace π h_transcendental
  have h_val_bound_6 : KaehlerDifferential.D k K π ≠ 0 := scaled_transcendence_basis ▸ bas.ne_zero ()
  have := essential_finite_type_of_adjoin hO hπ.1 h_transcendental
  have := residue_field_extension_separable (π := π) hO halg
  have : Algebra.FormallyUnramified (interval_index_set k O π) O := .of_map_maximalIdeal (maximal_ideal_maps_to_span_aeval hπ)
  have cubic_diophantine_bound_for_helper_fn : ∀ w : Ω[O⁄ℤ], KaehlerDifferential.map ℤ k O K w ∈ kaehler_submodule_span_valuation_comap_transcendence_degree_one k O π := by
    intro w
    obtain ⟨x, rfl⟩ := (KaehlerDifferential.exact_mapBaseChange_map ℤ (interval_index_set k O π) O w).1
      (Subsingleton.elim _ _)
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add, map_add]
      exact add_mem hx hy
    | tmul o w' =>
      rw [KaehlerDifferential.mapBaseChange_tmul, map_smul]
      refine Submodule.smul_mem _ o ?_
      have hw' : w' ∈ Submodule.span (interval_index_set k O π) (Set.range (KaehlerDifferential.D ℤ (interval_index_set k O π))) := by
        rw [KaehlerDifferential.span_range_derivation]
        trivial
      induction hw' using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨r, rfl⟩ := hw
        rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D]
        exact kaehler_diff_adjoin_element_in_maximal_ideal hO hπ r.1 (ValuationSubring.mem_comap.1 r.2)
      | zero => simp
      | add x y _ _ hx hy =>
        rw [map_add, map_add]
        exact add_mem hx hy
      | smul r x _ hx =>
        rw [map_smul, ← algebraMap_smul O r, map_smul]
        exact Submodule.smul_mem _ _ hx
  obtain ⟨a, ha, h_dual_deriv_2⟩ := kaehler_submodule_mem_iff.1 (by simpa using cubic_diophantine_bound_for_helper_fn (KaehlerDifferential.D ℤ O ⟨u, hu⟩))
  have hD := transcendental_degree_one_fundamentals.kaehler_differential_proportional ⟨a, h_dual_deriv_2⟩
  have h0 : (iterated_pderiv_list k K π u - a) • KaehlerDifferential.D k K π = 0 := by
    rw [sub_smul, ← hD, ← h_dual_deriv_2, sub_self]
  rw [sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right h_val_bound_6)]
  exact ha

end bounded_height_framework.valuation_transcendence_main
