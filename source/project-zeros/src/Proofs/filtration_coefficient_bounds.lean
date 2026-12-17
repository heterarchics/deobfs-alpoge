module

public import Proofs.discriminant_weighted_sum_bounds

@[expose] public section

namespace spectral_character_approximation.filtration_coefficient_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field.field_galois_approximation spectral_character_approximation.prime_sum_bounded_measurable

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

omit [IsGalois ℚ L] [Field F] [Fintype F] [DecidableEq F] in
theorem bounded_by_num {ι : Type} [Fintype ι] [DecidableEq ι] (D : combinatorial_data_prime_sum_bounded_measurable F) {ideal_witness K0 : ℕ} {η β₀ : ℝ}
    (h_theta_param_2 : discriminant_support_conditions D ideal_witness K0 η β₀) (num : ι → ℕ) (approximation_step_frobenius_approximation_convergence : ι → (L ≃ₐ[ℚ] L)) (n : extended_index_type_prime_sum_bounded_measurable D num)
    (τ : L ≃ₐ[ℚ] L) (j : ℕ) : coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness n τ j ≤ num n.1 := by
  obtain ⟨k, a, r, t | t⟩ := n
  · by_cases hτ : τ = approximation_step_frobenius_approximation_convergence k
    · simp only [coefficient_function, hτ, ↓reduceIte]
      exact h_theta_param_2.g_le_b _ _ _
    · simp only [coefficient_function, hτ, ↓reduceIte]
      exact Nat.zero_le _
  · simp only [coefficient_function]
    exact h_theta_param_2.dg_le_n _ _ _ _

omit [IsGalois ℚ L] [Field F] [Fintype F] [DecidableEq F] in
theorem vanishes_above_threshold_filtration_coefficient_bounds {ι : Type} [Fintype ι] [DecidableEq ι] (D : combinatorial_data_prime_sum_bounded_measurable F) {ideal_witness K0 : ℕ} {η β₀ : ℝ}
    (h_theta_param_2 : discriminant_support_conditions D ideal_witness K0 η β₀) (num : ι → ℕ) (approximation_step_frobenius_approximation_convergence : ι → (L ≃ₐ[ℚ] L)) (n : extended_index_type_prime_sum_bounded_measurable D num)
    (τ : L ≃ₐ[ℚ] L) {j : ℕ} (hj : ideal_witness ≤ j) : coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness n τ j = 0 := by
  obtain ⟨k, a, r, t | t⟩ := n
  · by_cases hτ : τ = approximation_step_frobenius_approximation_convergence k
    · simp only [coefficient_function, hτ, ↓reduceIte, reversed_projection]
      by_contra kernel_nonzero_2
      have := (h_theta_param_2.g_supp _ _ _ kernel_nonzero_2).1
      omega
    · simp only [coefficient_function, hτ, ↓reduceIte]
  · simp only [coefficient_function, reversed_projection]
    by_contra kernel_nonzero_2
    have := (h_theta_param_2.k_range_bound _ _ _ _ kernel_nonzero_2).1
    omega

omit [IsGalois ℚ L] in
theorem nonneg_filtration_coefficient_bounds {ι : Type} [Fintype ι] [DecidableEq ι] (D : combinatorial_data_prime_sum_bounded_measurable F) (ideal_witness : ℕ) (η : ℝ)
    (approximation_step_frobenius_approximation_convergence : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) (τ : L ≃ₐ[ℚ] L) (u : ℝ) :
    0 ≤ define_auxiliary_function L D ideal_witness η approximation_step_frobenius_approximation_convergence num start τ u := by
  unfold define_auxiliary_function group_indexed_step_sum
  apply Finset.sum_nonneg
  intro i _
  unfold stepped_function_value
  split_ifs
  · simp only [averaged_partial_seq]
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro y _
    generalize D.ρ (num i) y = o
    cases o <;> simp [option_to_seq, real_valued_g]
  · exact le_rfl

end spectral_character_approximation.filtration_coefficient_bounds
