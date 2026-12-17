module
public import Proofs.different_ramification_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField Module UniqueFactorizationMonoid

private lemma ideal_power_dvd_iff_count_normalized_factors {R : Type*} [CommRing R]
    [IsDedekindDomain R] {P I : Ideal R} (hP : Irreducible P) (hI : I ≠ ⊥) (k : ℕ) :
    P ^ k ∣ I ↔ k ≤ (normalizedFactors I).count P := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hP hI,
    normalize_eq, Nat.cast_le]

private lemma ideal_div_map_of_div {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    {I J : Ideal R} (h : I ∣ J) : I.map f ∣ J.map f := by
  obtain ⟨K, rfl⟩ := h
  exact ⟨K.map f, Ideal.map_mul _ _ _⟩

theorem log_different_bound_from_divisibility_gaussian_theta_transformations_2 : log_different_bound_from_divisibility_gaussian_theta_transformations_3 := by
  intro hloc F L _ _ _ _ _ _ S hS
  set f := algebraMap (𝓞 F) (𝓞 L)
  set n : ℕ := finrank F L
  set X : Ideal (𝓞 L) := Ideal.span {((n : ℕ) : 𝓞 L)} * (∏ w ∈ S, w).map f with h_ratio_quantity_eq
  by_cases hX : X = ⊥
  · rw [hX, ← Ideal.zero_eq_bot]
    exact dvd_zero _
  have h_ne_bot : differentIdeal (𝓞 F) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  rw [dvd_iff_normalizedFactors_le_normalizedFactors h_ne_bot hX, Multiset.le_iff_count]
  intro P
  by_cases p_mem_prime : P ∈ normalizedFactors (differentIdeal (𝓞 F) (𝓞 L))
  swap
  · rw [Multiset.count_eq_zero_of_notMem p_mem_prime]
    exact Nat.zero_le _
  have hPprime : Prime P := prime_of_normalized_factor P p_mem_prime
  have hPirr : Irreducible P := hPprime.irreducible
  have h_ideal_neq : P ≠ ⊥ := ne_zero_of_mem_normalizedFactors p_mem_prime
  have : P.IsPrime := Ideal.isPrime_of_prime hPprime
  have div_discr : P ∣ differentIdeal (𝓞 F) (𝓞 L) := dvd_of_mem_normalizedFactors p_mem_prime
  set w := P.under (𝓞 F)
  have hw : w ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot h_ideal_neq
  have w_in_s : w ∈ S := by
    by_contra w_in_s
    exact dvd_differentIdeal_iff.mp div_discr (hS w inferInstance hw w_in_s P inferInstance inferInstance)
  have hinj : Function.Injective f := FaithfulSMul.algebraMap_injective _ _
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I.map f ≠ ⊥ :=
    fun I hI ↦ (Ideal.map_eq_bot_iff_of_injective hinj).not.mpr hI
  have quadratic_form_real_part_nonnegativity : ((n : ℕ) : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  set N : Ideal (𝓞 F) := Ideal.span {((n : ℕ) : 𝓞 F)}
  have hN : N ≠ ⊥ := (Ideal.span_singleton_eq_bot).not.mpr quadratic_form_real_part_nonnegativity
  have h_irreducible_5 : Irreducible w := (Ideal.prime_of_isPrime hw inferInstance).irreducible
  set c := (normalizedFactors N).count w
  have hc : w ^ c ∣ N := (ideal_power_dvd_iff_count_normalized_factors h_irreducible_5 hN c).mpr le_rfl
  have hc1 : ¬ w ^ (c + 1) ∣ N := by
    rw [ideal_power_dvd_iff_count_normalized_factors h_irreducible_5 hN]
    omega
  have hnj : ((n : ℕ) : 𝓞 F) ∉ w ^ (c + 1) := fun h ↦
    hc1 (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h))
  set Y := (w ^ (c + 1)).map f
  have hY : Y ≠ ⊥ := map_commutes_homogeneous_component_linear_forms_and_integrality_conditions _ (pow_ne_zero _ hw)
  set m := (normalizedFactors Y).count P
  have hm1 : P ^ m ∣ Y := (ideal_power_dvd_iff_count_normalized_factors hPirr hY m).mpr le_rfl
  have exponential_inverse_for_level_two : ¬ P ^ (m + 1) ∣ Y := by
    rw [ideal_power_dvd_iff_count_normalized_factors hPirr hY]
    omega
  have hnd := hloc F L P h_ideal_neq (c + 1) m hnj hm1 exponential_inverse_for_level_two
  rw [ideal_power_dvd_iff_count_normalized_factors hPirr h_ne_bot] at hnd
  have h_deformation : Ideal.span {((n : ℕ) : 𝓞 L)} = N.map f := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hYX : Y ∣ X := by
    have hsplit : Y = (w ^ c).map f * w.map f := by
      simp only [Y, pow_succ, Ideal.map_mul]
    rw [hsplit, h_ratio_quantity_eq, h_deformation]
    exact mul_dvd_mul (ideal_div_map_of_div f hc)
      (ideal_div_map_of_div f (Finset.dvd_prod_of_mem _ w_in_s))
  have h_dvd_count := (ideal_power_dvd_iff_count_normalized_factors hPirr hX m).mp (hm1.trans hYX)
  omega

end bounded_height_framework_2.gaussian_theta_transformations
