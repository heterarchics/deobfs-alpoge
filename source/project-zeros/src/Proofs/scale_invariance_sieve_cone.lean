module

public import Proofs.slice_truncation_counting

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem scale_invariance_sieve_cone_convolution_main_constructions_2 (P : grid_function_type) {h : ℝ} (hh : 0 < h) (η : ℝ) (j : ℕ) (μ : ℝ) :
    grid_function_type.iterative_join P h η j μ = grid_function_type.iterative_join P 1 η j (μ / h) := by
  unfold grid_function_type.iterative_join
  rw [div_one]
  by_cases hμ : 0 < μ
  · simp only [hμ, div_pos hμ hh, ↓reduceIte]
  · have hμ' : ¬ 0 < μ / h := fun h' => hμ (by
      have := mul_pos h' hh
      rwa [div_mul_cancel₀ _ hh.ne'] at this)
    simp only [hμ, hμ', ↓reduceIte]

theorem scale_invariance_sieve_cone_convolution_main_constructions_3 {N k M : ℕ} (f : Fin N → ℤ → ℕ) {h : ℝ} (hh : 0 < h) (η : ℝ) (r : ℕ)
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    combined_weight_element_with_hbar (n := k) f h η r h β i j μ = combined_weight_element_with_hbar (n := k) f 1 η r 1 β i j (μ / h) := by
  have e : 2 * (μ / h) / (3 * 1) = 2 * μ / (3 * h) := by
    field_simp
  simp only [combined_weight_element_with_hbar, weight_function_adjusted, weight_function_for_triple, weight_function_sum_over_finite, Finset.sum_apply, scale_invariance_sieve_cone_convolution_main_constructions_2 _ hh, e]

theorem scale_invariance_sieve_cone_convolution_main_constructions_4 (t : ℕ → ℝ → ℝ≥0) {h : ℝ} (hh : 0 < h) (η : ℝ) (m : ℕ) :
    count_active_slices (fun j μ => t j (μ / h)) h η m = count_active_slices t 1 η m := by
  classical
  funext k'
  unfold count_active_slices
  congr 1
  apply Finset.filter_congr
  intro j _
  constructor
  · intro H ν h1 h2
    have := H (h * ν) (by rw [one_mul] at h1; exact mul_lt_mul_of_pos_left h1 hh)
      (by rw [one_mul] at h2; exact mul_le_mul_of_nonneg_left h2 hh.le)
    dsimp only at this
    rwa [mul_div_cancel_left₀ _ hh.ne'] at this
  · intro H μ h1 h2
    apply H
    · rw [one_mul, lt_div_iff₀ hh, mul_comm]; exact h1
    · rw [one_mul, div_le_iff₀ hh, mul_comm]; exact h2

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
