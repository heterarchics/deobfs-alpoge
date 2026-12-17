module
public import Proofs.truncation_ergodic_convergence
public import Proofs.step_filtration_foundations

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem h_metric_bound.kate_metric_space_squared_distance_inequality {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (p p' y y' : X) :
    inner_product_form y y' - √(dist p p' ^ 2 + norm_from_origin y ^ 2 - 2 * (inner_product_form p' y - inner_product_form p y)) * norm_from_origin y' ≤ inner_product_form p' y' - inner_product_form p y' := by
  have tail_span : dist (p ⊞₂ y) p' ^ 2 ≤ dist p p' ^ 2 + norm_from_origin y ^ 2 - 2 * (inner_product_form p' y - inner_product_form p y) := by
    rw [dist_sq_expansion_normed_cone_structure, norm_sq_expansion, dist_sq_expansion_normed_cone_structure p p', inner_symm_normed_cone_structure (p ⊞₂ y) p', inner_symm_normed_cone_structure p p']; linarith [additive_pairing p' p y]
  have hm := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le tail_span) (norm_nonneg_normed_cone_structure_3 y')
  linarith [additive_pairing y' p y, inner_lipschitz_in_second_arg y' (p ⊞₂ y) p', inner_symm_normed_cone_structure y y', inner_symm_normed_cone_structure p y', inner_symm_normed_cone_structure p' y']

namespace step_function_structure_matrix_step_filtration_foundations
variable (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

def lipschitz_function_exists (z z' : M.F) (q : ℕ) : ℝ := inner_product_form (truncate_sequence_matrix_step_filtration_foundations z' q) (c.truncation_submodule g hg q) - inner_product_form (truncate_sequence_matrix_step_filtration_foundations z q) (c.truncation_submodule g hg q)

theorem quotient_converges_to_birkhoff_series_difference (z z' : M.F) :
    Tendsto (fun q : ℕ => c.lipschitz_function_exists hg z z' q / q) atTop (𝓝 (c.lipschitz_extension g z' - c.lipschitz_extension g z)) := by
  refine ((c.evaluation_tendsto hg z').sub (c.evaluation_tendsto hg z)).congr fun q => by
    rw [lipschitz_function_exists, ← sub_div]; ring_nf
end step_function_structure_matrix_step_filtration_foundations

theorem h_metric_bound.quotient_limit_monotone {u v : ℕ → ℝ} {a b : ℝ} (hu : Tendsto (fun q : ℕ => u q / q) atTop (𝓝 a))
    (boolean_component_weight : Tendsto (fun q : ℕ => v q / q) atTop (𝓝 b)) (h : ∀ q, u q ≤ v q) : a ≤ b :=
  le_of_tendsto_of_tendsto' hu boolean_component_weight fun q => div_le_div_of_nonneg_right (h q) (Nat.cast_nonneg q)

theorem h_metric_bound.linear_quotient_tendsto (a : ℝ) : Tendsto (fun q : ℕ => q * a / q) atTop (𝓝 a) :=
  tendsto_const_nhds.congr' <| (eventually_ne_atTop 0).mono fun _ hq =>
    (mul_div_cancel_left₀ a (Nat.cast_ne_zero.2 hq)).symm

theorem h_metric_bound.sqrt_product_identity_matrix_step_filtration_foundations_3 (q : ℕ) (a b : ℝ) : √q * a * (√q * b) = q * (a * b) := by
  rw [show √q * a * (√q * b) = (√q * √q) * (a * b) by ring, Real.mul_self_sqrt (Nat.cast_nonneg _)]

end matrix_step_filtration_foundations
end entropy_decomposition_determinant
