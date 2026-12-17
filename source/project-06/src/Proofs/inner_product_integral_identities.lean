module

public import Proofs.metric_space_step_function
public import Proofs.geodesic_convexity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities
variable {L : Type*} [valued_complete_lattice L]

theorem linear_gaussian_integrable (x y : step_function_structure_entropy_decomposition_determinant L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (joint_step_measure x y) :=
  (fst_memLp2_coupling x y).integrable_mul (snd_memLp2_coupling x y)

theorem inner_self_as_integral_sq (x : step_function_structure_entropy_decomposition_determinant L) : cross_integral x x = ∫ a, a ^ 2 ∂x.C_measure_equals := by
  rw [cross_integral, pair_diagonal, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem inner_self_x_as_integral_first_sq (x y : step_function_structure_entropy_decomposition_determinant L) : cross_integral x x = ∫ p, p.1 ^ 2 ∂joint_step_measure x y := by
  rw [inner_self_as_integral_sq, ← coupling_fst_map_eq x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem inner_self_y_as_integral_second_sq (x y : step_function_structure_entropy_decomposition_determinant L) : cross_integral y y = ∫ p, p.2 ^ 2 ∂joint_step_measure x y := by
  rw [inner_self_as_integral_sq, ← coupling_snd_map_eq x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem quadratic_form_integral_decomposition (x y : step_function_structure_entropy_decomposition_determinant L) (α β γ : ℝ) :
    ∫ p, (α * p.1 ^ 2 + β * p.2 ^ 2 + γ * (p.1 * p.2)) ∂joint_step_measure x y = α * cross_integral x x + β * cross_integral y y + γ * cross_integral x y := by
  have h₁ := (fst_memLp2_coupling x y).integrable_sq.const_mul α
  have h₂ := (snd_memLp2_coupling x y).integrable_sq.const_mul β
  have h₃ : Integrable (fun p : ℝ × ℝ => α * p.1 ^ 2 + β * p.2 ^ 2) (joint_step_measure x y) := h₁.add h₂
  rw [integral_add h₃ ((linear_gaussian_integrable x y).const_mul γ), integral_add h₁ h₂, integral_const_mul,
    integral_const_mul, integral_const_mul, ← inner_self_x_as_integral_first_sq, ← inner_self_y_as_integral_second_sq, ← cross_integral]

theorem dist_sq_expansion_inner_product_integral_identities_2 (x y : step_function_structure_entropy_decomposition_determinant L) : dist x y ^ 2 = cross_integral x x + cross_integral y y - 2 * cross_integral x y := by
  calc dist x y ^ 2 = ∫ p, (1 * p.1 ^ 2 + 1 * p.2 ^ 2 + -2 * (p.1 * p.2)) ∂joint_step_measure x y := by
        rw [rep_distance_squared]; congr 1; ext p; ring
    _ = cross_integral x x + cross_integral y y - 2 * cross_integral x y := by rw [quadratic_form_integral_decomposition]; ring

theorem inner_smul_bilinear (s t : ℝ≥0) (x y : step_function_structure_entropy_decomposition_determinant L) : cross_integral (loc_scale s x) (loc_scale t y) = s * t * cross_integral x y := by
  rw [cross_integral, scaled_product_measure, integral_map (by fun_prop) (by fun_prop), cross_integral, ← integral_const_mul]
  congr 1; ext p; ring

theorem scalar_one_action_id (x : step_function_structure_entropy_decomposition_determinant L) : loc_scale 1 x = x := by ext a; simp [scale_step_eq_div]

theorem scalar_zero_is_constant_zero (x : step_function_structure_entropy_decomposition_determinant L) : loc_scale 0 x = const 0 := by ext a; simp [scale_step_eq_div]

theorem inner_smul_right_inner_product_integral_identities (t : ℝ≥0) (x y : step_function_structure_entropy_decomposition_determinant L) : cross_integral x (loc_scale t y) = t * cross_integral x y := by
  simpa [scalar_one_action_id] using inner_smul_bilinear 1 t x y

theorem inner_zero_right_inner_product_integral_identities (x : step_function_structure_entropy_decomposition_determinant L) : cross_integral x (const 0) = 0 := by
  simpa [scalar_zero_is_constant_zero] using inner_smul_right_inner_product_integral_identities 0 x x

theorem dist_zero_sq_eq_inner_self (x : step_function_structure_entropy_decomposition_determinant L) : dist x (const 0) ^ 2 = cross_integral x x := by
  rw [dist_sq_expansion_inner_product_integral_identities_2, inner_zero_right_inner_product_integral_identities, inner_zero_right_inner_product_integral_identities]; ring

theorem inner_product_add_add_expansion (x y : step_function_structure_entropy_decomposition_determinant L) : cross_integral (eval_finset_sum_valuation_height_bounds_5 x y) (eval_finset_sum_valuation_height_bounds_5 x y) = cross_integral x x + cross_integral y y + 2 * cross_integral x y := by
  calc cross_integral (eval_finset_sum_valuation_height_bounds_5 x y) (eval_finset_sum_valuation_height_bounds_5 x y) = ∫ p, (1 * p.1 ^ 2 + 1 * p.2 ^ 2 + 2 * (p.1 * p.2)) ∂joint_step_measure x y := by
        rw [inner_self_as_integral_sq, eq_map_sum, integral_map (by fun_prop) (by fun_prop)]; congr 1; ext p; ring
    _ = cross_integral x x + cross_integral y y + 2 * cross_integral x y := by rw [quadratic_form_integral_decomposition]; ring

theorem inner_product_add_right_simplify (x y : step_function_structure_entropy_decomposition_determinant L) : cross_integral x (eval_finset_sum_valuation_height_bounds_5 x y) = cross_integral x x + cross_integral x y := by
  calc cross_integral x (eval_finset_sum_valuation_height_bounds_5 x y) = ∫ p, (1 * p.1 ^ 2 + 0 * p.2 ^ 2 + 1 * (p.1 * p.2)) ∂joint_step_measure x y := by
        rw [cross_integral, map_sum_coordinates, integral_map (by fun_prop) (by fun_prop)]; congr 1; ext p; ring
    _ = cross_integral x x + cross_integral x y := by rw [quadratic_form_integral_decomposition]; ring

theorem quasi_convex_implies_geodesic : katet_metric_space (step_function_structure_entropy_decomposition_determinant L) := by
  have := is_adic_complete_span_p (L := L)
  refine katet_metric_space.dense_approximation_implies_geodesic dense_finite_step_range fun x hx y hy => ⟨loc_scale (1 / 2) (eval_finset_sum_valuation_height_bounds_5 x y), fun z _ => ?_⟩
  have weighted_sum_subadd := subadditivity_of_weighted_sum z hx hy
  rw [dist_sq_expansion_inner_product_integral_identities_2, dist_sq_expansion_inner_product_integral_identities_2, dist_sq_expansion_inner_product_integral_identities_2, dist_sq_expansion_inner_product_integral_identities_2, inner_smul_bilinear, inner_smul_right_inner_product_integral_identities, inner_product_add_add_expansion]
  push_cast
  linarith

theorem mul_distributes (s t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : loc_scale (s * t) x = loc_scale s (loc_scale t x) := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [zero_mul, scalar_zero_is_constant_zero, scalar_zero_is_constant_zero]
  ext a
  rcases eq_or_ne t 0 with rfl | ht
  · have pos : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
    rw [mul_zero, scalar_zero_is_constant_zero, scale_step_nonzero_eq_div hs, const_step_eq_ite, const_step_eq_ite]
    simp only [div_le_iff₀ pos, zero_mul]
  · rw [scale_step_nonzero_eq_div (mul_ne_zero hs ht), scale_step_nonzero_eq_div hs, scale_step_nonzero_eq_div ht, NNReal.coe_mul, div_div]

theorem dist_smul_smul_inner_product_integral_identities_2 (t : ℝ≥0) (x y : step_function_structure_entropy_decomposition_determinant L) : dist (loc_scale t x) (loc_scale t y) = t * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, dist_sq_expansion_inner_product_integral_identities_2, dist_sq_expansion_inner_product_integral_identities_2, inner_smul_bilinear, inner_smul_bilinear, inner_smul_bilinear]
  ring

theorem dist_smul_smul_same_point (s t : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) :
    dist (loc_scale s x) (loc_scale t x) = |(s:ℝ) - t| * dist x (const 0) := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, sq_abs, dist_zero_sq_eq_inner_self, dist_sq_expansion_inner_product_integral_identities_2, inner_smul_bilinear,
    inner_smul_bilinear, inner_smul_bilinear]
  ring

theorem dist_midpoint (x y : step_function_structure_entropy_decomposition_determinant L) : dist x (loc_scale (1 / 2) (eval_finset_sum_valuation_height_bounds_5 x y)) = 1 / 2 * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, dist_sq_expansion_inner_product_integral_identities_2, dist_sq_expansion_inner_product_integral_identities_2, inner_smul_bilinear, inner_smul_right_inner_product_integral_identities,
    inner_product_add_add_expansion, inner_product_add_right_simplify]
  push_cast
  ring

end step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities
end entropy_decomposition_determinant
