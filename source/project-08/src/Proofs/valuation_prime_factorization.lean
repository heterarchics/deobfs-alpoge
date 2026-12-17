module
public import Proofs.elliptic_torsion_valuation

@[expose] public section

noncomputable section

namespace bounded_height_framework.elliptic_curve_height_bounds_2.diophantine_approximation_main_7

open IsDedekindDomain NumberField

namespace valuation_prime_factorization

variable {F : Type} [Field F] [NumberField F]

theorem valuation_eq_count_of_prime_factorization (v : HeightOneSpectrum (𝓞 F)) {r : 𝓞 F} (hr : r ≠ 0) :
    valuation_height_bounds_4.local_deficiency v (algebraMap (𝓞 F) F r) =
      (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r})).factors := by
  unfold valuation_height_bounds_4.local_deficiency
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_if_neg v hr,
    WithZero.log_exp, neg_neg]

theorem valuation_lt_one_implies_lies_over (v : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime)
    (boolean_component_weight : v.valuation F (p : F) < 1) : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  have hmem : ((p : ℤ) : 𝓞 F) ∈ v.asIdeal := by
    have h := (HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) v (p : 𝓞 F)).1
      (by simpa using boolean_component_weight)
    simpa using h
  exact (Ideal.liesOver_span_iff v.isPrime.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr hmem

end valuation_prime_factorization

open valuation_prime_factorization in
theorem valuation_equals_ramification_index_instance : valuation_prime_factorization := by
  intro F _ _ v p hp boolean_component_weight
  have h_lies_over_2 := valuation_lt_one_implies_lies_over v hp boolean_component_weight
  have hp0 : (p : 𝓞 F) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h_deformation : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero
  have is_unit_preserved_under_ring_map : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 F)) = Ideal.span {(p : 𝓞 F)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  have uniformizer_prop : (p : F) = algebraMap (𝓞 F) F (p : 𝓞 F) := by simp
  rw [uniformizer_prop, valuation_eq_count_of_prime_factorization v hp0, ← Ideal.ramificationIdx'_eq_ramificationIdx _ _ h_deformation,
    Ideal.IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count (by rw [is_unit_preserved_under_ring_map]; simpa [Ideal.span_singleton_eq_bot] using hp0) v.isPrime v.ne_bot,
    is_unit_preserved_under_ring_map, Ideal.count_associates_factors_eq ?_ v.isPrime v.ne_bot]
  · simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hp0

end bounded_height_framework.elliptic_curve_height_bounds_2.diophantine_approximation_main_7
