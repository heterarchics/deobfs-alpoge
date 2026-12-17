module

public import Proofs.metric_space_integral_dist
public import Proofs.geodesic_convexity_inequality

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities
variable {L : Type*} [valued_complete_lattice L]

theorem product_gamma_integrable (x y : step_function_structure_entropy_decomposition_determinant L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (joint_step_measure x y) :=
  (fst_memLp_two_product_measure x y).integrable_mul (snd_memLp_two_product_measure x y)

theorem inner_self_as_integral_sq (x : step_function_structure_entropy_decomposition_determinant L) : cross_integral x x = ∫ a, a ^ 2 ∂x.measure_m_equals_opaque_constant := by
  rw [cross_integral, joint_measure_diagonal, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem inner_self_first (x y : step_function_structure_entropy_decomposition_determinant L) : cross_integral x x = ∫ p, p.1 ^ 2 ∂joint_step_measure x y := by
  rw [inner_self_as_integral_sq, ← joint_measure_fst_marginal_eq x y, integral_map (by fun_prop) (by fun_prop)]

theorem inner_self_second (x y : step_function_structure_entropy_decomposition_determinant L) : cross_integral y y = ∫ p, p.2 ^ 2 ∂joint_step_measure x y := by
  rw [inner_self_as_integral_sq, ← product_measure_snd_eq_second x y, integral_map (by fun_prop) (by fun_prop)]

theorem inner_bilinear_expansion_inner_product_integral_identities (x y : step_function_structure_entropy_decomposition_determinant L) (α β γ : ℝ) :
    ∫ p, (α * p.1 ^ 2 + β * p.2 ^ 2 + γ * (p.1 * p.2)) ∂joint_step_measure x y =
      α * cross_integral x x + β * cross_integral y y + γ * cross_integral x y := by
  have h1 := ((fst_memLp_two_product_measure x y).integrable_sq).const_mul α
  have h2 := ((snd_memLp_two_product_measure x y).integrable_sq).const_mul β
  rw [integral_add (h1.fun_add h2) ((product_gamma_integrable x y).const_mul γ), integral_add h1 h2]
  simp only [integral_const_mul, ← inner_self_first x y, ← inner_self_second x y]
  rfl

private theorem integral_step_distance_formula {x y : step_function_structure_entropy_decomposition_determinant L} {f : ℝ × ℝ → ℝ} (α β γ : ℝ)
    (h : ∀ p : ℝ × ℝ, f p = α * p.1 ^ 2 + β * p.2 ^ 2 + γ * (p.1 * p.2)) :
    ∫ p, f p ∂joint_step_measure x y = α * cross_integral x x + β * cross_integral y y + γ * cross_integral x y := by
  simp_rw [h, inner_bilinear_expansion_inner_product_integral_identities]

theorem dist_sq_expansion_inner_product_integral_identities_3 (x y : step_function_structure_entropy_decomposition_determinant L) : dist x y ^ 2 = cross_integral x x + cross_integral y y - 2 * cross_integral x y := by
  rw [integral_distance_squared_formula, integral_step_distance_formula 1 1 (-2) fun _ => by ring]
  ring

theorem inner_smul_smul_inner_product_integral_identities (s t : ℝ≥0) (x y : step_function_structure_entropy_decomposition_determinant L) : cross_integral (scaling s x) (scaling t y) = s * t * cross_integral x y := by
  rw [cross_integral, scaled_product_measure, integral_map (by fun_prop) (by fun_prop),
    integral_step_distance_formula 0 0 (s * t) fun _ => by ring]
  ring

theorem scale_one (x : step_function_structure_entropy_decomposition_determinant L) : scaling 1 x = x :=
  step_eq_on_dense_implies_eq dense_univ fun a _ => by simp [scaling_step_value one_ne_zero]

theorem smul_zero_const (x : step_function_structure_entropy_decomposition_determinant L) : scaling 0 x = const 0 :=
  step_eq_on_dense_implies_eq dense_univ fun a _ => by simp [scale_step_eq_div]

theorem inner_smul_right_inner_product_integral_identities (t : ℝ≥0) (x y : step_function_structure_entropy_decomposition_determinant L) : cross_integral x (scaling t y) = t * cross_integral x y := by
  simpa [scale_one] using inner_smul_smul_inner_product_integral_identities 1 t x y

theorem inner_zero_right_inner_product_integral_identities (x : step_function_structure_entropy_decomposition_determinant L) : cross_integral x (const 0) = 0 := by
  simpa [smul_zero_const] using inner_smul_right_inner_product_integral_identities 0 x x

theorem dist_to_zero_sq_equals_inner_product (x : step_function_structure_entropy_decomposition_determinant L) : dist x (const 0) ^ 2 = cross_integral x x := by
  simp [dist_sq_expansion_inner_product_integral_identities_3, inner_zero_right_inner_product_integral_identities]

theorem inner_add_add_sq (x y : step_function_structure_entropy_decomposition_determinant L) :
    cross_integral (height_sum_le_bounded_arithmetic_instances_3 x y) (height_sum_le_bounded_arithmetic_instances_3 x y) = cross_integral x x + cross_integral y y + 2 * cross_integral x y := by
  rw [inner_self_as_integral_sq, eq_map_sum, integral_map (by fun_prop) (by fun_prop),
    integral_step_distance_formula 1 1 2 fun _ => by ring]
  ring

theorem inner_add_right_inner_product_integral_identities (x y : step_function_structure_entropy_decomposition_determinant L) : cross_integral x (height_sum_le_bounded_arithmetic_instances_3 x y) = cross_integral x x + cross_integral x y := by
  rw [cross_integral, measure_map_sum_coordinates, integral_map (by fun_prop) (by fun_prop),
    integral_step_distance_formula 1 0 1 fun _ => by ring]
  ring

theorem L_is_katet_metric_space : katet_metric_space (step_function_structure_entropy_decomposition_determinant L) := by
  have : CompleteSpace (step_function_structure_entropy_decomposition_determinant L) := is_adic_complete_span_p
  refine katet_metric_space.dense_midpoint_implies_complete finite_step_dense fun x hx y hy =>
    ⟨scaling (1 / 2) (height_sum_le_bounded_arithmetic_instances_3 x y), fun z _ => ?_⟩
  have := subadditivity_of_distance z hx hy
  simp only [dist_sq_expansion_inner_product_integral_identities_3]
  rw [inner_smul_smul_inner_product_integral_identities, inner_smul_right_inner_product_integral_identities, inner_add_add_sq]
  push_cast
  linarith

theorem smul_mul_smul_2 (s t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : scaling (s * t) x = scaling s (scaling t x) := by
  refine step_eq_on_dense_implies_eq dense_univ fun a _ => ?_
  rcases eq_or_ne s 0 with rfl | hs
  · simp [scale_step_eq_div]
  have := not_le.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs))
  by_cases ht : t = 0 <;> simp [scale_step_eq_div, hs, ht, this, const_step_eq_ite, div_div, div_nonpos_iff]

theorem dist_smul_smul_orthogonal_pair_lattice_steps (t : ℝ≥0) (x y : step_function_structure_entropy_decomposition_determinant L) : dist (scaling t x) (scaling t y) = t * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow,
    dist_sq_expansion_inner_product_integral_identities_3, dist_sq_expansion_inner_product_integral_identities_3, inner_smul_smul_inner_product_integral_identities, inner_smul_smul_inner_product_integral_identities, inner_smul_smul_inner_product_integral_identities]
  ring

theorem dist_smul_same_point (s t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) :
    dist (scaling s x) (scaling t x) = |(s:ℝ) - t| * dist x (const 0) := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow,
    sq_abs, dist_to_zero_sq_equals_inner_product, dist_sq_expansion_inner_product_integral_identities_3, inner_smul_smul_inner_product_integral_identities, inner_smul_smul_inner_product_integral_identities, inner_smul_smul_inner_product_integral_identities]
  ring

theorem midpoint_dist_half (x y : step_function_structure_entropy_decomposition_determinant L) : dist x (scaling (1 / 2) (height_sum_le_bounded_arithmetic_instances_3 x y)) = 1 / 2 * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow,
    dist_sq_expansion_inner_product_integral_identities_3, dist_sq_expansion_inner_product_integral_identities_3, inner_smul_smul_inner_product_integral_identities, inner_smul_right_inner_product_integral_identities, inner_add_add_sq, inner_add_right_inner_product_integral_identities]
  push_cast
  ring

end step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities
end entropy_decomposition_determinant
