import Proofs.coprime_log_height

namespace bounded_height_framework_2.E.weak_weight_structure
open NumberField IsDedekindDomain

def valuation_nonunit_set (a c : ℕ) : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {v | v.valuation ℚ ((a : ℚ) / c) ≠ 1 ∨ v.valuation ℚ ((a : ℚ) / c - 1) ≠ 1}

theorem abs_norm_in_prime_factors_primitive_recursive_computability (hV : prime_ideal_valuation_characterization_primitive_recursive_computability_2) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c)
    (v : HeightOneSpectrum (𝓞 ℚ)) (ratio_le_sum_cross : v ∈ valuation_nonunit_set a c) :
    Ideal.absNorm v.asIdeal ∈ (a * b * c).primeFactors := by
  obtain ⟨hp, complex_sign_to_zmod2⟩ := hV v
  have hc : 0 < c := by omega
  have key : ∀ n : ℕ, 0 < n → v.valuation ℚ (((n : ℤ) : ℚ)) ≠ 1 → Ideal.absNorm v.asIdeal ∣ n := by
    intro n hn h
    have h' := (complex_sign_to_zmod2 (n : ℤ) (by exact_mod_cast hn.ne')).1 h
    exact_mod_cast h'
  have e1 : ((a : ℚ) / c) = ((a : ℤ) : ℚ) / ((c : ℤ) : ℚ) := by
    rw [Int.cast_natCast, Int.cast_natCast]
  have e2 : ((a : ℚ) / c - 1) = -(((b : ℤ) : ℚ) / ((c : ℤ) : ℚ)) := by
    have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
    have hcab : (c : ℚ) = a + b := by exact_mod_cast habc.symm
    rw [Int.cast_natCast, Int.cast_natCast, div_sub_one hc', hcab]
    ring
  have hdvd : Ideal.absNorm v.asIdeal ∣ a ∨ Ideal.absNorm v.asIdeal ∣ b ∨ Ideal.absNorm v.asIdeal ∣ c := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    have va : v.valuation ℚ (((a : ℤ) : ℚ)) = 1 := by
      by_contra h
      exact h1 (key a ha h)
    have vb : v.valuation ℚ (((b : ℤ) : ℚ)) = 1 := by
      by_contra h
      exact h2 (key b hb h)
    have element_family_pullback_morphism : v.valuation ℚ (((c : ℤ) : ℚ)) = 1 := by
      by_contra h
      exact h3 (key c hc h)
    rcases ratio_le_sum_cross with ratio_le_sum_cross | ratio_le_sum_cross
    · apply ratio_le_sum_cross
      rw [e1, map_div₀, va, element_family_pullback_morphism, div_one]
    · apply ratio_le_sum_cross
      rw [e2, Valuation.map_neg, map_div₀, vb, element_family_pullback_morphism, div_one]
  rw [Nat.mem_primeFactors]
  refine ⟨hp, ?_, by positivity⟩
  rcases hdvd with h | h | h
  · exact (h.mul_right b).mul_right c
  · exact (h.mul_left a).mul_right c
  · exact h.mul_left (a * b)

theorem conditional_coprime_log_inequality : conditional_coprime_log_inequality_prop := by
  intro hV hN a b c ha hb h_coeff_6 habc
  unfold diophantine_approximation_height_bounds.normalized_varying_places_height
  rw [Module.finrank_self, Nat.cast_one, div_one]
  change ∑ᶠ v ∈ valuation_nonunit_set a c, Real.log ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ≤ _
  have hsub : (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' valuation_nonunit_set a c ⊆
      (((a * b * c).primeFactors : Finset ℕ) : Set ℕ) := by
    rintro _ ⟨v, ratio_le_sum_cross, rfl⟩
    exact abs_norm_in_prime_factors_primitive_recursive_computability hV ha hb habc v ratio_le_sum_cross
  have hinj : Set.InjOn (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) (valuation_nonunit_set a c) :=
    hN.injOn
  have hfin : ((fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' valuation_nonunit_set a c).Finite :=
    (Finset.finite_toSet _).subset hsub
  calc ∑ᶠ v ∈ valuation_nonunit_set a c, Real.log ((Ideal.absNorm v.asIdeal : ℕ) : ℝ)
      = ∑ᶠ p ∈ (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' valuation_nonunit_set a c,
          Real.log (p : ℝ) :=
        (finsum_mem_image (f := fun p : ℕ => Real.log (p : ℝ)) hinj).symm
    _ = ∑ p ∈ hfin.toFinset, Real.log (p : ℝ) := finsum_mem_eq_finite_toFinset_sum _ hfin
    _ ≤ ∑ p ∈ (a * b * c).primeFactors, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (hfin.toFinset_subset.mpr hsub)
          (fun p _ _ => Real.log_natCast_nonneg p)
    _ = Real.log (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (a * b * c) : ℝ) := by
        rw [diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds, Nat.cast_prod, Real.log_prod]
        intro p hp
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

end bounded_height_framework_2.E.weak_weight_structure
