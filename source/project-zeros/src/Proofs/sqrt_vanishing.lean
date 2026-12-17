module

public import Proofs.height_volume_scaling

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.sqrt_expression_vanishing

open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations normed_smul_metric_space

theorem sqrt_expression_vanishes {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (hM : M.top_val = 1) {k' : ℕ} (D' : matrix_step_filtration_foundations.matrix_step_function_data_structure M k')
    (hk' : 2 ≤ k') {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hoff : D'.twisted_all_steps_in_complement (matrix_to_pair g)) :
    √(norm_from_origin (((k' : NNReal))⁻¹ • D'.mk_step_function_data.support_pair (matrix_to_pair g)) ^ 2 + D'.mk_step_function_data.cofinite_limit_distance D'.mk_step_function_data / (k' : ℝ) ^ 2 -
        2 * D'.mk_step_function_data.lipschitz_extension g (((k' : NNReal))⁻¹ • D'.mk_step_function_data.support_pair (matrix_to_pair g)) / (k' : ℝ)) = 0 := by
  have transition_matrix_existence : (0 : ℝ) < k' := by exact_mod_cast (show 0 < k' by omega)
  have hp : matrix_to_pair g ≠ 0 := by
    intro h
    apply hg
    simp only [matrix_to_pair, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2]
    ring
  have h1 := matrix_step_filtration_foundations.dual_norm_bound D' hk' hg hoff (k' : NNReal) (by simp) (by positivity) D'.mk_step_function_data
  have h3 : D'.mk_step_function_data.cofinite_limit_distance D'.mk_step_function_data = norm_from_origin (D'.mk_step_function_data.support_pair (matrix_to_pair g)) ^ 2 := step_function_structure_matrix_step_filtration_foundations.self_discriminant_is_square D'.mk_step_function_data hp
  have h2 : norm_from_origin (((k' : NNReal))⁻¹ • D'.mk_step_function_data.support_pair (matrix_to_pair g)) =
      (k' : ℝ)⁻¹ * norm_from_origin (D'.mk_step_function_data.support_pair (matrix_to_pair g)) := by
    rw [norm_smul_nnreal]
    simp
  rw [Real.sqrt_eq_zero']
  rw [h2]
  rw [h3] at h1 ⊢
  simp only [NNReal.coe_natCast] at h1
  set N := norm_from_origin (D'.mk_step_function_data.support_pair (matrix_to_pair g))
  set C := D'.mk_step_function_data.lipschitz_extension g (((k' : NNReal))⁻¹ • D'.mk_step_function_data.support_pair (matrix_to_pair g))
  have h4 : N ^ 2 / (k' : ℝ) ^ 2 ≤ C / k' := by
    rw [show N ^ 2 / (k' : ℝ) ^ 2 = N ^ 2 / k' / k' by ring]
    exact div_le_div_of_nonneg_right h1 transition_matrix_existence.le
  have h5 : ((k' : ℝ)⁻¹ * N) ^ 2 = N ^ 2 / (k' : ℝ) ^ 2 := by
    field_simp
  rw [h5]
  have : 2 * C / k' = 2 * (C / k') := by ring
  rw [this]
  linarith

end spectral_character_approximation.arithmetic_geometry_heights.sqrt_expression_vanishing
