module

public import Proofs.ergodic_average_convergence
public import Proofs.scaled_element_support

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem h_metric_bound.metric_inequality_bound {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (p p' y y' : X) :
    inner_product_form y y' - √(dist p p' ^ 2 + norm_from_origin y ^ 2 - 2 * (inner_product_form p' y - inner_product_form p y)) * norm_from_origin y' ≤ inner_product_form p' y' - inner_product_form p y' := by
  have of_target : dist (p ⊞₂ y) p' ≤ √(dist p p' ^ 2 + norm_from_origin y ^ 2 - 2 * (inner_product_form p' y - inner_product_form p y)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := inner_add_le_right p' p y
    rw [dist_sq_formula_geodesic_square_embedding, dist_sq_formula_geodesic_square_embedding, norm_add_sq_x, dist_symm_normed_cone_structure _ p', dist_symm_normed_cone_structure p p']
    linarith
  have h₁ := (bregman_one_sided_lipschitz y' _ _).trans (mul_le_mul_of_nonneg_left of_target (norm_nonneg_normed_cone_structure_2 y'))
  have h₂ := inner_add_le_right y' p y
  rw [dist_symm_normed_cone_structure y y', dist_symm_normed_cone_structure p' y', dist_symm_normed_cone_structure p y']
  linarith

namespace step_function_structure_matrix_step_filtration_foundations
variable (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

def lipschitz_from_holder (z z' : M.F) (q : ℕ) : ℝ := inner_product_form (truncate_sequence_matrix_step_filtration_foundations z' q) (c.truncation_submodule g hg q) - inner_product_form (truncate_sequence_matrix_step_filtration_foundations z q) (c.truncation_submodule g hg q)

theorem quotient_converges_to_limit_difference (z z' : M.F) :
    Tendsto (fun q : ℕ => c.lipschitz_from_holder hg z z' q / q) atTop (𝓝 (c.lipschitz_extension g z' - c.lipschitz_extension g z)) := by
  simpa only [lipschitz_from_holder, ← sub_div, sub_sub_sub_cancel_right] using (c.ergodic_avg_limit_c hg z').sub (c.ergodic_avg_limit_c hg z)
end step_function_structure_matrix_step_filtration_foundations

theorem h_metric_bound.quotient_limit_monotonicity {u v : ℕ → ℝ} {a b : ℝ} (hu : Tendsto (fun q : ℕ => u q / q) atTop (𝓝 a))
    (boolean_component_weight : Tendsto (fun q : ℕ => v q / q) atTop (𝓝 b)) (h : ∀ q, u q ≤ v q) : a ≤ b :=
  le_of_tendsto_of_tendsto' hu boolean_component_weight fun q => div_le_div_of_nonneg_right (h q) q.cast_nonneg

theorem h_metric_bound.linear_quotient_convergence (a : ℝ) : Tendsto (fun q : ℕ => q * a / q) atTop (𝓝 a) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  rw [mul_div_cancel_left₀ _ (by positivity)]

theorem h_metric_bound.sqrt_product_identity_matrix_step_filtration_foundations_2 (q : ℕ) (a b : ℝ) : √q * a * (√q * b) = q * (a * b) := by
  rw [mul_mul_mul_comm, Real.mul_self_sqrt q.cast_nonneg]

end matrix_step_filtration_foundations
end entropy_decomposition_determinant
