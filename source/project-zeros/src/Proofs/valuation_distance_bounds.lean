module

public import Proofs.floor_shift_function

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.distance_approximation_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem valuation_bound_by_degree_distance_approximation_bounds (hM : M.top_val = 1) {z : M.F} {pair_relation_def : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z pair_relation_def) :
    norm_from_origin (z.translate_step pair_relation_def) ≤ ((2 * pair_relation_def : ℕ) : ℝ) := by
  obtain ⟨hc, htop, hbot⟩ := hz
  have hR : (0 : ℝ) ≤ ((2 * pair_relation_def : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : (z.translate_step pair_relation_def).step (-((2 * pair_relation_def : ℕ) : ℝ)) = ⊤ := by
    rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate]
    refine top_le_iff.mp (htop ▸ z.anti ?_)
    push_cast
    linarith [(Nat.cast_nonneg pair_relation_def : (0 : ℝ) ≤ pair_relation_def)]
  have h2 : ∀ a > ((2 * pair_relation_def : ℕ) : ℝ), (z.translate_step pair_relation_def).step a = ⊥ := by
    intro a ha
    rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, hc]
    refine le_bot_iff.mp (hbot ▸ z.anti ?_)
    have : ((pair_relation_def : ℤ) : ℝ) + 1 < a - pair_relation_def + 1 := by push_cast at ha ⊢; linarith
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : (pair_relation_def : ℤ) + 1 ≤ ⌈a - (pair_relation_def : ℝ)⌉ := by
      rw [Int.le_ceil_iff]; push_cast at this ⊢; linarith
    exact_mod_cast nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have hsq := step_function_structure_entropy_decomposition_determinant.step_bounded_by_radius h1 h2
  rw [finite_strict_complete_distance.val_eq_M_val, hM, mul_one] at hsq
  have hn : 0 ≤ norm_from_origin (z.translate_step pair_relation_def) := dist_nonneg
  nlinarith

theorem nonneg_distance_approximation_bounds {pair_relation_def b : ℕ} (B : ℕ → integral_element_structure M) : 0 ≤ weighted_sum_of_multiples pair_relation_def b B := by
  unfold weighted_sum_of_multiples
  refine Finset.sum_nonneg fun i hi => ?_
  have hrk : 0 ≤ (B i).rank_in_subset := by
    rw [← (B i).norm_of_eq_step_size (p := ((1 : K), (0 : K))) (by simp)]
    exact finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hw : 0 ≤ 2 * ((k * b : ℕ) : ℝ) * b - (b : ℝ) ^ 2 := by
    push_cast
    nlinarith [sq_nonneg (b : ℝ)]
  exact mul_nonneg hrk hw

end spectral_character_approximation.arithmetic_geometry_heights.distance_approximation_bounds
