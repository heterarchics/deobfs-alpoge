import Proofs.fiber_degree_bound_chain

open scoped NNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant normed_smul_metric_space

namespace metric_shift_distance_bounds

variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

theorem dist_bound_via_c_shift {h z V : X} {c : ℝ≥0} {κ : ℝ} (h_diff_5 : (c + 2) * p_adic_norm_formula z ^ 2 - κ ≤ fin_sum_inclusion h z)
    (h_not_in_ideal_2 : dist h V ≤ c * p_adic_norm_formula z) (hzV : fin_sum_inclusion z V = 2 * p_adic_norm_formula z ^ 2 - κ) : dist h (c • z ⊞₂ V) ≤ 0 := by
  have hy := additive_pairing h (c • z) V
  rw [inner_smul_right_normed_cone_structure] at hy
  have hn := norm_sq_expansion (c • z) V
  rw [norm_smul_nnreal, inner_smul_left_nnreal] at hn
  have hsq : dist h V ^ 2 ≤ (c * p_adic_norm_formula z) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg h_not_in_ideal_2 2
  rw [dist_sq_expansion_normed_cone_structure] at hsq
  have hd := dist_sq_expansion_normed_cone_structure h (c • z ⊞₂ V)
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h (c • z ⊞₂ V) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := c • z ⊞₂ V)]

theorem dist_V_to_2z_eq_sqrt {z V : X} {κ : ℝ} (h_exp_v_ge_one : fin_sum_inclusion V V + 4 * p_adic_norm_formula z ^ 2 - 4 * fin_sum_inclusion z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := dist_sq_expansion_normed_cone_structure V ((2 : ℝ≥0) • z)
  rw [norm_smul_nnreal, inner_smul_right_normed_cone_structure, ← norm_sq_eq_sq_norm, hermitian_trace_form_symmetric V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← h_exp_v_ge_one]
  ring_nf

theorem triangle_shift_inequality (z V : X) (c : ℝ≥0) : dist (c • z ⊞₂ V) ((c + 2) • z) ≤ dist V ((2 : ℝ≥0) • z) := by
  rw [← op_smul_add c 2 z]
  simpa using shift_preserves_distance_orthogonal_shift_algebra (c • z) V (c • z) ((2 : ℝ≥0) • z)

end metric_shift_distance_bounds

theorem metric_space_distance_bound_conclusion : metric_shift_distance_bounds := by
  intro p _ _ W h z V c κ h_diff_5 h_not_in_ideal_2 hzV h_exp_v_ge_one
  calc dist h ((c + 2) • z) ≤ dist h (c • z ⊞₂ V) + dist (c • z ⊞₂ V) ((c + 2) • z) := dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) :=
        add_le_add (metric_shift_distance_bounds.dist_bound_via_c_shift h_diff_5 h_not_in_ideal_2 hzV) (metric_shift_distance_bounds.triangle_shift_inequality z V c)
    _ = √(2 * κ) := by rw [zero_add, metric_shift_distance_bounds.dist_V_to_2z_eq_sqrt h_exp_v_ge_one]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
