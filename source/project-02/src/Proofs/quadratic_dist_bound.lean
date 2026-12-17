import Proofs.fiber_degree_bound_chain

open scoped NNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant normed_smul_metric_space

namespace metric_shift_distance_bounds

variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

theorem dist_bound_via_c_shift {h z V : X} {c : ℝ≥0} {κ : ℝ} (h_diff_3 : (c + 2) * norm_from_origin z ^ 2 - κ ≤ inner_product_form h z)
    (h_not_in_ideal_2 : dist h V ≤ c * norm_from_origin z) (hzV : inner_product_form z V = 2 * norm_from_origin z ^ 2 - κ) : dist h (c • z ⊞₂ V) ≤ 0 := by
  have hy := inner_add_le_right h (c • z) V
  rw [bregman_smul_right] at hy
  have hn := norm_add_sq_x (c • z) V
  rw [norm_smul_normed_cone_structure, bregman_smul_left] at hn
  have hsq : dist h V ^ 2 ≤ (c * norm_from_origin z) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg h_not_in_ideal_2 2
  rw [dist_sq_formula_geodesic_square_embedding] at hsq
  have hd := dist_sq_formula_geodesic_square_embedding h (c • z ⊞₂ V)
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h (c • z ⊞₂ V) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := c • z ⊞₂ V)]

theorem dist_V_to_2z_eq_sqrt {z V : X} {κ : ℝ} (h_exp_v_ge_one : inner_product_form V V + 4 * norm_from_origin z ^ 2 - 4 * inner_product_form z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := dist_sq_formula_geodesic_square_embedding V ((2 : ℝ≥0) • z)
  rw [norm_smul_normed_cone_structure, bregman_smul_right, ← dist_self_eq_norm_sq, dist_symm_normed_cone_structure V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← h_exp_v_ge_one]
  ring_nf

theorem triangle_shift_inequality (z V : X) (c : ℝ≥0) : dist (c • z ⊞₂ V) ((c + 2) • z) ≤ dist V ((2 : ℝ≥0) • z) := by
  rw [← midpoint_smul_add c 2 z]
  simpa using shift_isometry (c • z) V (c • z) ((2 : ℝ≥0) • z)

end metric_shift_distance_bounds

theorem metric_space_distance_bound_conclusion : metric_shift_distance_bounds := by
  intro p _ _ W h z V c κ h_diff_3 h_not_in_ideal_2 hzV h_exp_v_ge_one
  calc dist h ((c + 2) • z) ≤ dist h (c • z ⊞₂ V) + dist (c • z ⊞₂ V) ((c + 2) • z) := dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) :=
        add_le_add (metric_shift_distance_bounds.dist_bound_via_c_shift h_diff_3 h_not_in_ideal_2 hzV) (metric_shift_distance_bounds.triangle_shift_inequality z V c)
    _ = √(2 * κ) := by rw [zero_add, metric_shift_distance_bounds.dist_V_to_2z_eq_sqrt h_exp_v_ge_one]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
