import Proofs.diophantine_approximation_estimates

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant normed_smul_metric_space

namespace midpoint_distance_bounds

variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

theorem midpoint_distance_squared_identity (x y : X) :
    4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 = 2 * norm_from_origin x ^ 2 - norm_from_origin y ^ 2 + 2 * dist y x ^ 2 := by
  have hc : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [dist_sq_formula_geodesic_square_embedding, norm_smul_normed_cone_structure, bregman_smul_left, hc, inner_product_form]
  ring

theorem midpoint_distance_upper_bound_midpoint_distance_bounds (x y : X) (e c : ℝ) (hd : dist y x ≤ e) (hc : 0 < c) (hx : c / 2 + e ≤ norm_from_origin x) :
    dist ((1 / 2 : ℝ≥0) • y) x ≤ norm_from_origin x - norm_from_origin y / 2 + e ^ 2 / c := by
  have h4 := midpoint_distance_squared_identity x y
  have hr : norm_from_origin y ≤ norm_from_origin x + dist y x := by
    have := dist_triangle y x 0
    unfold norm_from_origin
    linarith
  have moller_character_formula : 0 ≤ dist y x := dist_nonneg
  have hD0 : 0 ≤ dist ((1 / 2 : ℝ≥0) • y) x := dist_nonneg
  have hq : e ^ 2 / c * c = e ^ 2 := div_mul_cancel₀ _ hc.ne'
  have zero_character_bounded_denominator : 0 ≤ e ^ 2 / c := div_nonneg (sq_nonneg e) hc.le
  have hA : c / 2 ≤ 2 * norm_from_origin x - norm_from_origin y := by linarith
  have iterated_deriv_eq : dist y x ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ moller_character_formula hd 2
  have hsq : 4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 ≤ 4 * (norm_from_origin x - norm_from_origin y / 2 + e ^ 2 / c) ^ 2 := by
    have key : 2 * e ^ 2 ≤ 4 * ((2 * norm_from_origin x - norm_from_origin y) * (e ^ 2 / c)) := by
      nlinarith [mul_le_mul_of_nonneg_right hA zero_character_bounded_denominator]
    nlinarith [sq_nonneg (norm_from_origin x - norm_from_origin y), sq_nonneg (e ^ 2 / c)]
  nlinarith

end midpoint_distance_bounds

theorem midpoint_norm_inequality_main_result_estimates_3 : midpoint_distance_bounds := fun x y e c hd hc hx => by
  have := midpoint_distance_bounds.midpoint_distance_upper_bound_midpoint_distance_bounds x y e c hd hc hx
  linarith

end bounded_height_framework.E.main_result_estimates
