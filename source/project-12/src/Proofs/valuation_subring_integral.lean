module
public import Proofs.valuation_trace_equivalence
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Localization.AsSubring

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
namespace trace_valuation_equivalence
open Polynomial IntermediateField

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (t : K) (P : k[X])

abbrev adjoin_simple_algebra_map : Algebra k[X] k⟮t⟯ := (aeval (AdjoinSimple.gen k t)).toRingHom.toAlgebra

attribute [local instance] adjoin_simple_algebra_map

theorem algebra_map_eq_aeval_valuation_subring_integral_closure_4 (a : k[X]) : ((algebraMap k[X] k⟮t⟯ a : k⟮t⟯) : K) = aeval t a :=
  AdjoinSimple.coe_aeval_gen_apply k t a

theorem aeval_t_in_adjoin_t (O : ValuationSubring K) (hk : valuation_subring_contains_base k K O) (hO : t ∈ O) (a : k[X]) :
    aeval t a ∈ O := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact mul_mem (hk c) (pow_mem hO n)

theorem valuation_one_on_units (hP : Irreducible P) (O : ValuationSubring K) (hO : t_is_integral_with_small_aeval k K t P O)
    (b : k[X]) (hb : ¬ P ∣ b) : O.valuation (aeval t b) = 1 := by
  obtain ⟨u, v, huv⟩ := (hP.coprime_iff_not_dvd).mpr hb
  have h1 : aeval t v * aeval t b = 1 - aeval t u * aeval t P := by
    rw [← map_mul, ← map_mul, eq_sub_iff_add_eq, ← map_add, add_comm, huv, map_one]
  have hlt : O.valuation (aeval t u * aeval t P) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left'
      ((O.valuation_le_one_iff _).mpr (aeval_t_in_adjoin_t k t O hO.1 hO.2.1 u))) hO.2.2
  have h2 : O.valuation (aeval t v * aeval t b) = 1 := by
    rw [h1, Valuation.map_one_sub_of_lt _ hlt]
  have boolean_component_weight := (O.valuation_le_one_iff _).mpr (aeval_t_in_adjoin_t k t O hO.1 hO.2.1 v)
  have hb' := (O.valuation_le_one_iff _).mpr (aeval_t_in_adjoin_t k t O hO.1 hO.2.1 b)
  rw [map_mul] at h2
  exact le_antisymm hb' (h2 ▸ mul_le_of_le_one_left' boolean_component_weight)

theorem integral_element_in_valuation_subring_integral_element_valuation_subring (R : Type*) [CommRing R] [Algebra R K] (O : ValuationSubring K)
    (hR : ∀ r, algebraMap R K r ∈ O) {x : K} (hx : IsIntegral R x) : x ∈ O := by
  have : IsFractionRing O.toSubring K := inferInstanceAs (IsFractionRing O K)
  have : IsIntegrallyClosedIn O.toSubring K :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mp inferInstance
  exact (Subring.integralClosure_le_iff (T := O.toSubring)).mpr hR hx


variable [ht : Fact (Transcendental k t)] [hP : Fact (Irreducible P)]

theorem kX_is_fraction_ring_of_adjoin : IsFractionRing k[X] k⟮t⟯ := by
  have : FaithfulSMul k[X] k⟮t⟯ := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro a b h
    have := congrArg (fun x : k⟮t⟯ => (x : K)) h
    simp only [algebra_map_eq_aeval_valuation_subring_integral_closure_4] at this
    exact (transcendental_iff_injective.mp ht.out) this
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := k) (α := t) (z : K)).mp z.2
  exact ⟨r, s, Subtype.ext (by simpa [algebra_map_eq_aeval_valuation_subring_integral_closure_4] using hrs)⟩

attribute [local instance] kX_is_fraction_ring_of_adjoin

include hP in
theorem span_P_is_prime : (Ideal.span {P}).IsPrime :=
  (Ideal.span_singleton_prime hP.out.ne_zero).mpr hP.out.prime

attribute [local instance] span_P_is_prime

theorem prime_compl_subset_nonzero_divisors : (Ideal.span {P}).primeCompl ≤ nonZeroDivisors k[X] := fun _ hx =>
  mem_nonZeroDivisors_of_ne_zero (by rintro rfl; exact hx (Ideal.zero_mem _))

abbrev localization_at_P_subalgebra : Subalgebra k[X] k⟮t⟯ :=
  Localization.subalgebra.ofField k⟮t⟯ (Ideal.span {P}).primeCompl (prime_compl_subset_nonzero_divisors k P)

instance : IsLocalization.AtPrime (localization_at_P_subalgebra k t P) (Ideal.span {P}) :=
  Localization.subalgebra.isLocalization_ofField _ _ _

instance : IsFractionRing (localization_at_P_subalgebra k t P) k⟮t⟯ :=
  Localization.subalgebra.isFractionRing_ofField _ _ _

instance : IsDiscreteValuationRing (localization_at_P_subalgebra k t P) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain k[X] (P := Ideal.span {P})
    (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hP.out.ne_zero) _

theorem localization_mk_coeq (c : k[X]) (s : (Ideal.span {P}).primeCompl) :
    (((IsLocalization.mk' (localization_at_P_subalgebra k t P) c s : localization_at_P_subalgebra k t P) : k⟮t⟯) : K) =
      aeval t c / aeval t (s : k[X]) := by
  have h := IsLocalization.mk'_spec (localization_at_P_subalgebra k t P) c s
  have h' := congrArg (fun x : localization_at_P_subalgebra k t P => ((x : k⟮t⟯) : K)) h
  simp only [Subalgebra.coe_mul, IntermediateField.coe_mul, Subalgebra.coe_algebraMap] at h'
  have hs : aeval t (s : k[X]) ≠ 0 := by
    intro h0
    exact s.2 (by rw [(transcendental_iff.mp ht.out) _ h0]; exact Ideal.zero_mem _)
  rw [eq_div_iff hs]
  simpa [algebra_map_eq_aeval_valuation_subring_integral_closure_4] using h'

theorem mem_localization_iff_quotient (x : K) :
    (∃ a : localization_at_P_subalgebra k t P, ((a : k⟮t⟯) : K) = x) ↔
      ∃ a b : k[X], ¬ P ∣ b ∧ x = aeval t a / aeval t b := by
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Ideal.span {P}).primeCompl a
    refine ⟨c, s, fun h => s.2 (Ideal.mem_span_singleton.mpr h), localization_mk_coeq k t P c s⟩
  · rintro ⟨a, b, hb, rfl⟩
    have hb' : b ∈ (Ideal.span {P}).primeCompl := fun h => hb (Ideal.mem_span_singleton.mp h)
    exact ⟨IsLocalization.mk' _ a ⟨b, hb'⟩, localization_mk_coeq k t P a _⟩


theorem algebra_map_localization_to_K (a : localization_at_P_subalgebra k t P) :
    algebraMap (localization_at_P_subalgebra k t P) K a = ((a : k⟮t⟯) : K) := rfl

theorem elem_of_integral_closure_in_valuation_subring (O : ValuationSubring K) (hO : t_is_integral_with_small_aeval k K t P O) (a : localization_at_P_subalgebra k t P) :
    ((a : k⟮t⟯) : K) ∈ O := by
  obtain ⟨c, b, hb, hx⟩ := (mem_localization_iff_quotient k t P _).mp ⟨a, rfl⟩
  rw [hx, div_eq_mul_inv]
  refine mul_mem (aeval_t_in_adjoin_t k t O hO.1 hO.2.1 c) ((O.valuation_le_one_iff _).mp ?_)
  rw [map_inv₀, valuation_one_on_units k t P hP.out O hO b hb, inv_one]

theorem valuation_subring_of_integral_closure_containment (V : ValuationSubring K) (hA : ∀ a : localization_at_P_subalgebra k t P, ((a : k⟮t⟯) : K) ∈ V)
    (hlt : V.valuation (aeval t P) < 1) : t_is_integral_with_small_aeval k K t P V := by
  have coefficients_realizable_as_mvpolynomials : ∀ a : k[X], aeval t a ∈ V := fun a => by
    simpa [algebra_map_eq_aeval_valuation_subring_integral_closure_4] using hA (algebraMap k[X] _ a)
  exact ⟨fun c => by simpa using coefficients_realizable_as_mvpolynomials (C c), by simpa using coefficients_realizable_as_mvpolynomials X, hlt⟩


variable [FiniteDimensional k⟮t⟯ K]

theorem mem_integral_closure_iff_is_integral_valuation_subring_integral_closure_4 (x : K) : x ∈ integral_closure_set_valuation_transcendence_main k K t P ↔ IsIntegral (localization_at_P_subalgebra k t P) x := by
  refine ⟨fun hx => ?_, fun hint O hO => integral_element_in_valuation_subring_integral_element_valuation_subring _ O (elem_of_integral_closure_in_valuation_subring k t P O hO) hint⟩
  by_contra hint
  have hxB : x ∉ (integralClosure (localization_at_P_subalgebra k t P) K).toSubring := hint
  obtain ⟨V, h_prod_eq_one, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxB
  have hA : ∀ a : localization_at_P_subalgebra k t P, ((a : k⟮t⟯) : K) ∈ V := fun a =>
    h_prod_eq_one ((integralClosure (localization_at_P_subalgebra k t P) K).algebraMap_mem a)
  have coefficients_realizable_as_mvpolynomials : ∀ a : k[X], aeval t a ∈ V := fun a => by
    simpa [algebra_map_eq_aeval_valuation_subring_integral_closure_4] using hA (algebraMap k[X] _ a)
  have hk : valuation_subring_contains_base k K V := fun c => by simpa using coefficients_realizable_as_mvpolynomials (C c)
  have htV : t ∈ V := by simpa using coefficients_realizable_as_mvpolynomials X
  refine hxV (hx V ⟨hk, htV, ?_⟩)
  by_contra hlt
  have h1 : V.valuation (aeval t P) = 1 :=
    le_antisymm ((V.valuation_le_one_iff _).mpr (coefficients_realizable_as_mvpolynomials P)) (not_lt.mp hlt)
  refine hxV (integral_element_in_valuation_subring_integral_element_valuation_subring k⟮t⟯ V (fun e => ?_) (IsIntegral.of_finite k⟮t⟯ x))
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := k) (α := t) (e : K)).mp e.2
  change (e : K) ∈ V
  rw [hrs]
  by_cases hs : s = 0
  · simp [hs]
  obtain ⟨n, b, hb, rfl⟩ := WfDvdMonoid.max_power_factor hs hP.out
  obtain ⟨a, ha⟩ := (mem_localization_iff_quotient k t P (aeval t r / aeval t b)).mpr ⟨r, b, hb, rfl⟩
  rw [map_mul, map_pow, mul_comm, ← div_div, div_eq_mul_inv (aeval t r / aeval t b), ← ha]
  refine mul_mem (hA a) ((V.valuation_le_one_iff _).mp ?_)
  rw [map_inv₀, map_pow, h1, one_pow, inv_one]

variable [CharZero k]

instance : Algebra.IsSeparable k⟮t⟯ K := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  infer_instance

instance : IsDedekindDomain (integralClosure (localization_at_P_subalgebra k t P) K) :=
  integralClosure.isDedekindDomain (localization_at_P_subalgebra k t P) k⟮t⟯ K

instance : IsFractionRing (integralClosure (localization_at_P_subalgebra k t P) K) K :=
  integralClosure.isFractionRing_of_finite_extension k⟮t⟯ K

instance : Module.Finite (localization_at_P_subalgebra k t P) (integralClosure (localization_at_P_subalgebra k t P) K) :=
  IsIntegralClosure.finite (localization_at_P_subalgebra k t P) k⟮t⟯ K _



instance : Module.IsTorsionFree (localization_at_P_subalgebra k t P) (integralClosure (localization_at_P_subalgebra k t P) K) := by
  refine Module.isTorsionFree_iff_algebraMap_injective.mpr fun a b h => ?_
  have h' := congrArg (fun x : integralClosure (localization_at_P_subalgebra k t P) K => (x : K)) h
  exact Subtype.ext (Subtype.ext h')

end trace_valuation_equivalence

section Dedekind
namespace trace_valuation_equivalence
open UniqueFactorizationMonoid
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [DecidableEq (Ideal R)]

theorem prime_power_dvd_iff_count_le {Q I : Ideal R} [hQ : Q.IsPrime] (h_log_height_nonneg_2 : Q ≠ ⊥) (hI : I ≠ ⊥) (n : ℕ) :
    Q ^ n ∣ I ↔ n ≤ Multiset.count Q (normalizedFactors I) := by
  have hirr : Irreducible Q := (Ideal.prime_of_isPrime h_log_height_nonneg_2 hQ).irreducible
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hirr hI, normalize_eq,
    Nat.cast_le]

theorem ideal_eq_of_normalized_factors_eq {I J : Ideal R} (hI : I ≠ ⊥) (left_kernel_of_one_minus_eps : J ≠ ⊥)
    (h : ∀ Q : Ideal R, Q.IsPrime → Q ≠ ⊥ →
      Multiset.count Q (normalizedFactors I) = Multiset.count Q (normalizedFactors J)) : I = J := by
  have hf : normalizedFactors I = normalizedFactors J := by
    ext Q
    by_cases hQ : Q ∈ normalizedFactors I ∨ Q ∈ normalizedFactors J
    · have hp : Prime Q := by
        rcases hQ with hQ | hQ <;> exact prime_of_normalized_factor Q hQ
      exact h Q (Ideal.isPrime_of_prime hp) (by simpa using hp.ne_zero)
    · push Not at hQ
      rw [Multiset.count_eq_zero.mpr hQ.1, Multiset.count_eq_zero.mpr hQ.2]
  exact associated_iff_eq.mp ((prod_normalizedFactors hI).symm.trans
    (hf ▸ prod_normalizedFactors left_kernel_of_one_minus_eps))

omit [DecidableEq (Ideal R)] in
theorem prime_square_not_dvd_radical {Q I : Ideal R} [hQ : Q.IsPrime] (h_log_height_nonneg_2 : Q ≠ ⊥) (hI : I ≠ ⊥) :
    ¬ Q ^ 2 ∣ I.radical := by
  rintro ⟨C, hC⟩
  have hR : I.radical ≠ ⊥ := fun h => hI (le_bot_iff.mp (h ▸ Ideal.le_radical))
  have valuation_compat_2 : C ≠ ⊥ := by rintro rfl; exact hR (by rw [hC, Ideal.mul_bot])
  have hle : Q * C ≤ I.radical := by
    intro x hx
    have hx2 : x ^ 2 ∈ I.radical := by
      have := Ideal.pow_mem_pow hx 2
      rw [mul_pow] at this
      rw [hC]
      exact Ideal.mul_mono_right (Ideal.pow_le_self two_ne_zero) this
    have hx' : x ∈ I.radical.radical := ⟨2, hx2⟩
    rwa [Ideal.radical_idem] at hx'
  rw [hC, ← Ideal.dvd_iff_le, pow_two, mul_assoc] at hle
  have h_coeff_zero_eq : Q * C ≠ 0 := mul_ne_zero (by simpa using h_log_height_nonneg_2) (by simpa using valuation_compat_2)
  have h1 : Q * (Q * C) ∣ 1 * (Q * C) := by rwa [one_mul]
  exact hQ.ne_top (Ideal.isUnit_iff.mp (isUnit_of_dvd_one ((mul_dvd_mul_iff_right h_coeff_zero_eq).mp h1)))

end trace_valuation_equivalence
end Dedekind


namespace trace_valuation_equivalence
open Polynomial IntermediateField UniqueFactorizationMonoid IsLocalRing nonZeroDivisors

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (t : K) (P : k[X])
  [Fact (Transcendental k t)] [Fact (Irreducible P)]

attribute [local instance] adjoin_simple_algebra_map kX_is_fraction_ring_of_adjoin span_P_is_prime

abbrev aeval_image_in_integral_closure : integralClosure (localization_at_P_subalgebra k t P) K :=
  algebraMap (localization_at_P_subalgebra k t P) _ (algebraMap k[X] (localization_at_P_subalgebra k t P) P)

theorem aeval_image_coe_eq_aeval : (aeval_image_in_integral_closure k t P : K) = aeval t P := by
  change algebraMap (localization_at_P_subalgebra k t P) K (algebraMap k[X] _ P) = _
  rw [algebra_map_localization_to_K, Subalgebra.coe_algebraMap, algebra_map_eq_aeval_valuation_subring_integral_closure_4]

theorem aeval_image_ne_zero : aeval_image_in_integral_closure k t P ≠ 0 := by
  intro h
  have h' := congrArg (fun x : integralClosure (localization_at_P_subalgebra k t P) K => (x : K)) h
  simp only [aeval_image_coe_eq_aeval, ZeroMemClass.coe_zero] at h'
  exact (Fact.out : Irreducible P).ne_zero ((transcendental_iff.mp Fact.out) _ h')

theorem maximal_ideal_maps_to_span_aeval :
    (maximalIdeal (localization_at_P_subalgebra k t P)).map (algebraMap (localization_at_P_subalgebra k t P) (integralClosure (localization_at_P_subalgebra k t P) K)) =
      Ideal.span {aeval_image_in_integral_closure k t P} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {P}) (localization_at_P_subalgebra k t P), Ideal.map_span,
    Set.image_singleton, Ideal.map_span, Set.image_singleton]

theorem maximal_ideal_le_prime_in_integral_closure (Q : Ideal (integralClosure (localization_at_P_subalgebra k t P) K)) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    (maximalIdeal (localization_at_P_subalgebra k t P)).map (algebraMap (localization_at_P_subalgebra k t P) _) ≤ Q := by
  rw [Ideal.map_le_iff_le_comap]
  have kernel_nonzero_3 : Q.comap (algebraMap (localization_at_P_subalgebra k t P) (integralClosure (localization_at_P_subalgebra k t P) K)) ≠ ⊥ :=
    Ideal.IsIntegral.under_ne_bot (localization_at_P_subalgebra k t P) hQ
  have : (Q.comap (algebraMap (localization_at_P_subalgebra k t P) (integralClosure (localization_at_P_subalgebra k t P) K))).IsMaximal :=
    Ideal.IsPrime.isMaximal inferInstance kernel_nonzero_3
  exact (IsLocalRing.eq_maximalIdeal this).ge

variable [FiniteDimensional k⟮t⟯ K] [CharZero k]

abbrev q_algebra_structure : Algebra ℚ (localization_at_P_subalgebra k t P) :=
  ((algebraMap k[X] (localization_at_P_subalgebra k t P)).comp (C.comp (algebraMap ℚ k))).toAlgebra

theorem different_ideal_nontrivial :
    differentIdeal (localization_at_P_subalgebra k t P) (integralClosure (localization_at_P_subalgebra k t P) K) ≠ ⊥ := by
  rw [Ne, ← FractionalIdeal.coeIdeal_inj (K := K),
    coeIdeal_differentIdeal (localization_at_P_subalgebra k t P) k⟮t⟯ K, FractionalIdeal.coeIdeal_bot]
  simp

theorem different_times_radical_eq_maximal (hT : ramification_not_divide_discriminant) :
    differentIdeal (localization_at_P_subalgebra k t P) (integralClosure (localization_at_P_subalgebra k t P) K) *
      ((maximalIdeal (localization_at_P_subalgebra k t P)).map (algebraMap (localization_at_P_subalgebra k t P) _)).radical =
      (maximalIdeal (localization_at_P_subalgebra k t P)).map (algebraMap (localization_at_P_subalgebra k t P) _) := by
  classical
  let _ := q_algebra_structure k t P
  set I := (maximalIdeal (localization_at_P_subalgebra k t P)).map
    (algebraMap (localization_at_P_subalgebra k t P) (integralClosure (localization_at_P_subalgebra k t P) K)) with eq_i_def
  set D := differentIdeal (localization_at_P_subalgebra k t P) (integralClosure (localization_at_P_subalgebra k t P) K)
  have hp : maximalIdeal (localization_at_P_subalgebra k t P) ≠ ⊥ := IsDiscreteValuationRing.not_a_field _
  have hI : I ≠ ⊥ := by
    rw [eq_i_def, maximal_ideal_maps_to_span_aeval, Ne, Ideal.span_singleton_eq_bot]
    exact aeval_image_ne_zero k t P
  have hD : D ≠ ⊥ := different_ideal_nontrivial k t P
  have hR : I.radical ≠ ⊥ := fun h => hI (le_bot_iff.mp (h ▸ Ideal.le_radical))
  have coproduct_pair_prop : D * I.radical ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot]
    tauto
  refine ideal_eq_of_normalized_factors_eq coproduct_pair_prop hI fun Q hQ h_log_height_nonneg_2 => ?_
  rw [normalizedFactors_mul hD hR, Multiset.count_add]
  have weighted_sum_def : I ≤ Q := maximal_ideal_le_prime_in_integral_closure k t P Q h_log_height_nonneg_2
  set e := Multiset.count Q (normalizedFactors I)
  have he1 : 1 ≤ e := (prime_power_dvd_iff_count_le h_log_height_nonneg_2 hI 1).mp (by rw [pow_one]; exact Ideal.dvd_iff_le.mpr weighted_sum_def)
  have hdvd : Q ^ e ∣ I := (prime_power_dvd_iff_count_le h_log_height_nonneg_2 hI e).mpr le_rfl
  have product_rule_arg : ¬ Q ^ (e + 1) ∣ I := fun h => by
    have := (prime_power_dvd_iff_count_le h_log_height_nonneg_2 hI _).mp h
    omega
  have hD1 : e - 1 ≤ Multiset.count Q (normalizedFactors D) :=
    (prime_power_dvd_iff_count_le h_log_height_nonneg_2 hD _).mp (pow_sub_one_dvd_differentIdeal_aux (localization_at_P_subalgebra k t P) k⟮t⟯ K Q
      (by omega) hp hdvd)
  have local_cont_diff_congruence_2 : Multiset.count Q (normalizedFactors D) < e := by
    by_contra h
    exact hT _ _ _ Q e hp (by omega) hdvd product_rule_arg ((prime_power_dvd_iff_count_le h_log_height_nonneg_2 hD e).mpr (by omega))
  have hR1 : 1 ≤ Multiset.count Q (normalizedFactors I.radical) :=
    (prime_power_dvd_iff_count_le h_log_height_nonneg_2 hR 1).mp (by rw [pow_one, Ideal.dvd_iff_le]; exact hQ.radical_le_iff.mpr weighted_sum_def)
  have valuation_compat : Multiset.count Q (normalizedFactors I.radical) < 2 := by
    by_contra h
    exact prime_square_not_dvd_radical h_log_height_nonneg_2 hI ((prime_power_dvd_iff_count_le h_log_height_nonneg_2 hR 2).mpr (by omega))
  omega


omit [CharZero k] in
theorem radical_membership_iff_valuation (y : K) :
    (∃ r ∈ ((maximalIdeal (localization_at_P_subalgebra k t P)).map
        (algebraMap (localization_at_P_subalgebra k t P) (integralClosure (localization_at_P_subalgebra k t P) K))).radical, (r : K) = y) ↔
      ∀ O : ValuationSubring K, t_is_integral_with_small_aeval k K t P O → y ∈ O ∧ O.valuation y < 1 := by
  rw [maximal_ideal_maps_to_span_aeval]
  constructor
  · rintro ⟨r, ⟨n, hn⟩, rfl⟩ O hO
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hn
    have h_inv_two_real_le_one : (r : K) ∈ O := (mem_integral_closure_iff_is_integral_valuation_subring_integral_closure_4 k t P _).mpr r.2 O hO
    have c_choice : (c : K) ∈ O := (mem_integral_closure_iff_is_integral_valuation_subring_integral_closure_4 k t P _).mpr c.2 O hO
    refine ⟨h_inv_two_real_le_one, lt_of_not_ge fun independent_on_Z => ?_⟩
    have h1 : O.valuation r = 1 := le_antisymm ((O.valuation_le_one_iff _).mpr h_inv_two_real_le_one) independent_on_Z
    have h2 := congrArg (fun x : integralClosure (localization_at_P_subalgebra k t P) K => O.valuation (x : K)) hc
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, aeval_image_coe_eq_aeval, map_mul, map_pow, h1,
      one_pow] at h2
    have h3 : O.valuation (c : K) * O.valuation (aeval t P) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr c_choice)) hO.2.2
    exact h3.ne h2
  · intro h
    have h_choose_2 : IsIntegral (localization_at_P_subalgebra k t P) y := (mem_integral_closure_iff_is_integral_valuation_subring_integral_closure_4 k t P y).mp fun O hO => (h O hO).1
    refine ⟨⟨y, h_choose_2⟩, ?_, rfl⟩
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro Q ⟨hIQ, hQ⟩
    by_contra ih_witness
    let term_index_type := (integralClosure (localization_at_P_subalgebra k t P) K).toSubring
    let Q' : Ideal term_index_type := Q
    have : Q'.IsPrime := hQ
    obtain ⟨V, hV⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.ofPrime term_index_type Q')
    obtain ⟨hsub, hloc⟩ := LocalSubring.le_def.mp hV
    have h_prod_eq_one : ∀ x ∈ integralClosure (localization_at_P_subalgebra k t P) K, x ∈ V := fun x hx =>
      hsub (LocalSubring.le_ofPrime term_index_type Q' (show x ∈ term_index_type from hx))
    have hPQ : aeval_image_in_integral_closure k t P ∈ Q := hIQ (Ideal.mem_span_singleton_self _)
    have hmax := (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (LocalSubring.ofPrime term_index_type Q').toSubring Q' (aeval_image_in_integral_closure k t P : term_index_type)).mpr hPQ
    have v_dvd_p : V.valuation (aeval t P) < 1 := by
      rw [← aeval_image_coe_eq_aeval]
      refine (V.valuation_lt_one_iff ⟨_, h_prod_eq_one _ (aeval_image_in_integral_closure k t P).2⟩).mp fun hu => ?_
      exact hmax (hloc.map_nonunit _ hu)
    have hO := valuation_subring_of_integral_closure_containment k t P V (fun a => h_prod_eq_one _ ((integralClosure _ K).algebraMap_mem a)) v_dvd_p
    have hunit := IsLocalization.map_units (LocalSubring.ofPrime term_index_type Q').toSubring
      (⟨(⟨y, h_choose_2⟩ : term_index_type), ih_witness⟩ : Q'.primeCompl)
    have deriv_u_eq_one : IsUnit (⟨y, h_prod_eq_one _ h_choose_2⟩ : V) := hunit.map (Subring.inclusion hsub)
    exact ((V.valuation_eq_one_iff _).mp deriv_u_eq_one).not_lt (h V hO).2


theorem dual_fractional_ideal_membership (hT : ramification_not_divide_discriminant) (s : K) :
    s ∈ FractionalIdeal.dual (localization_at_P_subalgebra k t P) k⟮t⟯
        (1 : FractionalIdeal (integralClosure (localization_at_P_subalgebra k t P) K)⁰ K) ↔
      ∃ r ∈ ((maximalIdeal (localization_at_P_subalgebra k t P)).map
        (algebraMap (localization_at_P_subalgebra k t P) (integralClosure (localization_at_P_subalgebra k t P) K))).radical,
          (r : K) = s * aeval t P := by
  set R := ((maximalIdeal (localization_at_P_subalgebra k t P)).map
    (algebraMap (localization_at_P_subalgebra k t P) (integralClosure (localization_at_P_subalgebra k t P) K))).radical
  set D := differentIdeal (localization_at_P_subalgebra k t P) (integralClosure (localization_at_P_subalgebra k t P) K)
  have hP0 : aeval t P ≠ 0 := by rw [← aeval_image_coe_eq_aeval]; exact_mod_cast aeval_image_ne_zero k t P
  have h_matrix_identity_2 : FractionalIdeal.dual (localization_at_P_subalgebra k t P) k⟮t⟯
      (1 : FractionalIdeal (integralClosure (localization_at_P_subalgebra k t P) K)⁰ K) = (D : FractionalIdeal _ K)⁻¹ := by
    rw [coeIdeal_differentIdeal (localization_at_P_subalgebra k t P) k⟮t⟯ K, inv_inv]
  have hmul : (D : FractionalIdeal (integralClosure (localization_at_P_subalgebra k t P) K)⁰ K) * (R : FractionalIdeal _ K) =
      FractionalIdeal.spanSingleton _ (aeval t P) := by
    rw [← FractionalIdeal.coeIdeal_mul, different_times_radical_eq_maximal k t P hT, maximal_ideal_maps_to_span_aeval,
      FractionalIdeal.coeIdeal_span_singleton, ← aeval_image_coe_eq_aeval]
    rfl
  have hinv : (D : FractionalIdeal (integralClosure (localization_at_P_subalgebra k t P) K)⁰ K)⁻¹ =
      FractionalIdeal.spanSingleton _ (aeval t P)⁻¹ * (R : FractionalIdeal _ K) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [mul_left_comm, hmul, FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ hP0,
      FractionalIdeal.spanSingleton_one]
  rw [h_matrix_identity_2, hinv, FractionalIdeal.mem_singleton_mul]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hz
    exact ⟨r, hr, by rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hP0, one_mul]; rfl⟩
  · rintro ⟨r, hr, hrs⟩
    refine ⟨r, (FractionalIdeal.mem_coeIdeal _).mpr ⟨r, hr, rfl⟩, ?_⟩
    change s = (aeval t P)⁻¹ * (r : K)
    rw [hrs, mul_comm s, ← mul_assoc, inv_mul_cancel₀ hP0, one_mul]

end trace_valuation_equivalence

open Polynomial IntermediateField nonZeroDivisors trace_valuation_equivalence in
theorem main_result_valuation_transcendence_main_2 : trace_valuation_equivalence := by
  intro hT hU k K _ _ _ _ t P ht hfd hP s
  have : Fact (Transcendental k t) := ⟨ht⟩
  have : Fact (Irreducible P) := ⟨hP⟩
  let _ := adjoin_simple_algebra_map k t
  have hL : (∀ x ∈ integral_closure_set_valuation_transcendence_main k K t P, ∃ a b : k[X], ¬ P ∣ b ∧
      (Algebra.trace k⟮t⟯ K (s * x) : K) = aeval t a / aeval t b) ↔
      s ∈ FractionalIdeal.dual (localization_at_P_subalgebra k t P) k⟮t⟯
        (1 : FractionalIdeal (integralClosure (localization_at_P_subalgebra k t P) K)⁰ K) := by
    rw [FractionalIdeal.mem_dual one_ne_zero]
    constructor
    · intro h a ha
      obtain ⟨b, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ha
      obtain ⟨c, hc⟩ := (mem_localization_iff_quotient k t P _).mpr
        (h b ((mem_integral_closure_iff_is_integral_valuation_subring_integral_closure_4 k t P _).mpr b.2))
      exact ⟨c, Subtype.ext hc⟩
    · intro h x hx
      obtain ⟨c, hc⟩ := h (algebraMap (integralClosure (localization_at_P_subalgebra k t P) K) K
        ⟨x, (mem_integral_closure_iff_is_integral_valuation_subring_integral_closure_4 k t P x).mp hx⟩) ((FractionalIdeal.mem_one_iff _).mpr ⟨_, rfl⟩)
      exact (mem_localization_iff_quotient k t P _).mp ⟨c, congrArg (fun e : k⟮t⟯ => (e : K)) hc⟩
  rw [hL, dual_fractional_ideal_membership k t P hT s, radical_membership_iff_valuation k t P]
  refine forall₂_congr fun O hO => ⟨fun ⟨hy, hlt⟩ π hπ => ?_, fun h => ?_⟩
  · obtain ⟨z, hz, hyz⟩ := (hπ.2.2 _ hy).mp hlt
    rwa [hyz, mul_div_cancel_left₀ _ hπ.2.1]
  · have hP0 : aeval t P ≠ 0 := fun h0 => hP.ne_zero ((transcendental_iff.mp ht) _ h0)
    have hout : (aeval t P)⁻¹ ∉ O := fun opaque_X_property_from_group_data => by
      have h1 := mul_le_of_le_one_left' (b := O.valuation (aeval t P)⁻¹)
        (a := O.valuation (aeval t P)) ((O.valuation_le_one_iff _).mpr opaque_X_property_from_group_data)
      rw [← map_mul, inv_mul_cancel₀ hP0, map_one] at h1
      exact (lt_of_le_of_lt h1 hO.2.2).false
    obtain ⟨π, hπ⟩ := hU k K t ht hfd O hO.1 ⟨_, hout⟩
    have h1 := h π hπ
    have hy : s * aeval t P = π * (s * aeval t P / π) := (mul_div_cancel₀ _ hπ.2.1).symm
    have h_key_input : s * aeval t P ∈ O := hy ▸ mul_mem hπ.1 h1
    exact ⟨h_key_input, (hπ.2.2 _ h_key_input).mpr ⟨_, h1, hy⟩⟩

end bounded_height_framework.valuation_transcendence_main
