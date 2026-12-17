import Proofs.iterate_bound_estimates
import Proofs.counting_function_cone
import Proofs.tower_complexity_bounds

namespace bounded_height_framework.recursive_bound_theorems.approximation_condition_weighted_triple_approximation

open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.gaussian_theta_transformations bounded_height_framework.gaussian_theta_transformations.additive_pair_structure bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift matrix_quadratic_forms

variable {H : ℕ → ℕ} {b n x y z u v w p q r s t : ℕ} (h : good_function_structure_probabilistic_independence_bounds H)
include h

theorem iterated_bound_plus_12 (hx : x ≤ H^[n] b) :
    multivariable_power_series_bounds.complexity_bound_B x ≤ H^[n + 12] b := by
  unfold multivariable_power_series_bounds.complexity_bound_B
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le
    | apply h.two_pow_q_le_C

theorem iterated_bound_plus_18 (hx : x ≤ H^[n] b) :
    multivariable_power_series_bounds.iterated_complexity_bound x ≤ H^[n + 18] b := by
  unfold multivariable_power_series_bounds.iterated_complexity_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply iterated_bound_plus_12 h
    | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.two_pow_q_le_C

theorem iterated_bound_plus_74 (hx : x ≤ H^[n] b) :
    multivariable_power_series_bounds.auxiliary_degree_bound_multivariable_power_series_bounds x ≤ H^[n + 74] b := by
  unfold multivariable_power_series_bounds.auxiliary_degree_bound_multivariable_power_series_bounds
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply iterated_bound_plus_12 h
    | apply iterated_bound_plus_18 h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le | apply h.two_pow_q_le_C

theorem iterated_bound_plus_97 (hx : x ≤ H^[n] b) :
    multivariable_power_series_bounds.auxiliary_height_coefficient x ≤ H^[n + 97] b := by
  unfold multivariable_power_series_bounds.auxiliary_height_coefficient
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply iterated_bound_plus_18 h | apply iterated_bound_plus_74 h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings
    | apply h.dual_scalar_mul_le

theorem four_var_iterated_bound_plus_12 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    multivariable_power_series_bounds.exponential_bound_multivariable_power_series_bounds x y z u ≤ H^[n + 12] b := by
  unfold multivariable_power_series_bounds.exponential_bound_multivariable_power_series_bounds
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le
    | apply h.two_pow_q_le_C

theorem iterated_bound_plus_6 (hx : x ≤ H^[n] b) :
    triangular_number_plus_one x ≤ H^[n + 6] b := by
  unfold triangular_number_plus_one
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le
    | apply div_le_of_le

theorem two_var_iterated_bound_plus_86 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    tower_bound_b x y ≤ H^[n + 86] b := by
  unfold tower_bound_b
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply iterated_bound_plus_6 h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings
    | apply h.dual_scalar_mul_le | apply h.two_pow_q_le_C | apply h.factorial_le_iterate_succ_iterate_growth_coefficient

theorem bounded_by_square (hx : x ≤ H^[n] b) :
    dimension_formula_g x ≤ H^[n + 9] b := by
  unfold dimension_formula_g
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le
    | apply div_le_of_le

theorem ternary_operation_one_iterated_bound (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    iterated_bound_composition x y z ≤ H^[n + 210] b := by
  unfold iterated_bound_composition
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply iterated_bound_plus_97 h
    | apply four_var_iterated_bound_plus_12 h | apply two_var_iterated_bound_plus_86 h | apply bounded_by_square h | apply h.dual_scalar_mul_le | apply h.two_pow_q_le_C

theorem unary_operation_two_iterated_bound (hx : x ≤ H^[n] b) :
    def_factorial_power_bound x ≤ H^[n + 8] b := by
  unfold def_factorial_power_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le
    | apply h.two_pow_q_le_C | apply h.factorial_le_iterate_succ_iterate_growth_coefficient

theorem unary_op3_iterate_bound (hx : x ≤ H^[n] b) :
    complexity_bound_a x ≤ H^[n + 44] b := by
  unfold complexity_bound_a
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply unary_operation_two_iterated_bound h
    | apply iterated_bound_plus_6 h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le | apply h.two_pow_q_le_C | apply h.factorial_le_iterate_succ_iterate_growth_coefficient

theorem binary_op1_iterate_bound (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    complexity_bound_b x y ≤ H^[n + 63] b := by
  unfold complexity_bound_b
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply unary_op3_iterate_bound h
    | apply iterated_bound_plus_6 h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le | apply h.two_pow_q_le_C | apply h.factorial_le_iterate_succ_iterate_growth_coefficient

theorem unary_op4_iterate_bound (hx : x ≤ H^[n] b) :
    triangular_number_gaussian_theta_transformations x ≤ H^[n + 5] b := by
  unfold triangular_number_gaussian_theta_transformations
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le
    | apply div_le_of_le

theorem unary_op5_iterate_bound (hx : x ≤ H^[n] b) :
    factorial_bound_gaussian_theta_transformations x ≤ H^[n + 26] b := by
  unfold factorial_bound_gaussian_theta_transformations
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply unary_op4_iterate_bound h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings
    | apply h.dual_scalar_mul_le | apply h.two_pow_q_le_C | apply h.factorial_le_iterate_succ_iterate_growth_coefficient

theorem binary_op2_iterate_bound (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    discriminant_bound_gaussian_theta_transformations_3 x y ≤ H^[n + 43] b := by
  unfold discriminant_bound_gaussian_theta_transformations_3
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply unary_op5_iterate_bound h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings
    | apply h.dual_scalar_mul_le | apply h.two_pow_q_le_C

theorem unary_op6_iterate_bound (hx : x ≤ H^[n] b) :
    bound_expression x ≤ H^[n + 16] b := by
  unfold bound_expression
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le
    | apply h.two_pow_q_le_C

theorem unary_op7_iterate_bound (hx : x ≤ H^[n] b) :
    dual_property_6 x ≤ H^[n + 63] b := by
  unfold dual_property_6
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply binary_op2_iterate_bound h
    | apply unary_op6_iterate_bound h | apply h.dual_scalar_mul_le

theorem unary_op8_iterate_bound (hx : x ≤ H^[n] b) :
    modulus_formula x ≤ H^[n + 68] b := by
  unfold modulus_formula
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply unary_op7_iterate_bound h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings
    | apply h.dual_scalar_mul_le

theorem unary_op9_iterated_bound_202 (hx : x ≤ H^[n] b) :
    counting_function_def x ≤ H^[n + 202] b := by
  unfold counting_function_def
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply unary_op8_iterate_bound h
    | apply unary_op7_iterate_bound h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le

theorem binary_op3_iterated_bound_49 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    explicit_height_constant_gaussian_theta_transformations x y ≤ H^[n + 49] b := by
  unfold explicit_height_constant_gaussian_theta_transformations
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply unary_op6_iterate_bound h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings
    | apply h.dual_scalar_mul_le | apply h.two_pow_q_le_C

theorem binary_op4_iterated_bound_16 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    factorial_power_bound_frame_existence_vanishing_bounds_2 x y ≤ H^[n + 16] b := by
  unfold factorial_power_bound_frame_existence_vanishing_bounds_2
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.dual_scalar_mul_le | apply h.two_pow_q_le_C
    | apply h.factorial_le_iterate_succ_iterate_growth_coefficient

theorem unary_op10_iterated_bound_5 (hx : x ≤ H^[n] b) :
    triangular_number_frame_existence_vanishing_bounds x ≤ H^[n + 5] b := by
  unfold triangular_number_frame_existence_vanishing_bounds
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le
    | apply div_le_of_le

theorem quinary_op1_iterated_bound_33 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) (boolean_component_weight : v ≤ H^[n] b) :
    exponential_base x y z u v ≤ H^[n + 33] b := by
  unfold exponential_base
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply binary_op4_iterated_bound_16 h | apply unary_op10_iterated_bound_5 h
    | apply h.dual_scalar_mul_le | apply h.two_pow_q_le_C

theorem five_var_iterated_bound_38 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (boolean_component_weight : v ≤ H^[n] b) :
    exponent_count_frame_existence_vanishing_bounds x y z u v ≤ H^[n + 38] b := by
  unfold exponent_count_frame_existence_vanishing_bounds
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply quinary_op1_iterated_bound_33 h | apply h.dual_scalar_mul_le
    | apply norm_sub_le_of_le_padic_norm_bounds_and_embeddings

theorem seven_var_iterated_bound_152 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (boolean_component_weight : v ≤ H^[n] b) (hw : w ≤ H^[n] b) (hp : p ≤ H^[n] b) :
    tower_bound_frame_existence_vanishing_bounds x y z u v w p ≤ H^[n + 152] b := by
  unfold tower_bound_frame_existence_vanishing_bounds
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply unary_op10_iterated_bound_5 h
    | apply five_var_iterated_bound_38 h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le | apply h.two_pow_q_le_C

theorem seven_var_iterated_bound_226 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (boolean_component_weight : v ≤ H^[n] b) (hw : w ≤ H^[n] b) (hp : p ≤ H^[n] b) :
    aux_product_bound x y z u v w p ≤ H^[n + 226] b := by
  unfold aux_product_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply quinary_op1_iterated_bound_33 h
    | apply seven_var_iterated_bound_152 h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le | apply h.two_pow_q_le_C | apply norm_sub_le_of_le_padic_norm_bounds_and_embeddings

theorem seven_var_iterated_bound_326 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) (boolean_component_weight : v ≤ H^[n] b)
    (hw : w ≤ H^[n] b) (hp : p ≤ H^[n] b) :
    aux_sum_bound x y z u v w p ≤ H^[n + 326] b := by
  unfold aux_sum_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply five_var_iterated_bound_38 h
    | apply unary_op10_iterated_bound_5 h | apply seven_var_iterated_bound_226 h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le | apply h.two_pow_q_le_C

theorem one_var_iterated_bound_12 (hx : x ≤ H^[n] b) :
    exponent_factor_b x ≤ H^[n + 12] b := by
  unfold exponent_factor_b
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply unary_op10_iterated_bound_5 h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings
    | apply h.dual_scalar_mul_le

theorem one_var_iterated_bound_41 (hx : x ≤ H^[n] b) :
    factorial_power_bound_b x ≤ H^[n + 41] b := by
  unfold factorial_power_bound_b
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply unary_op10_iterated_bound_5 h | apply one_var_iterated_bound_12 h
    | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le | apply h.two_pow_q_le_C | apply h.factorial_le_iterate_succ_iterate_growth_coefficient

theorem one_var_iterated_bound_31 (hx : x ≤ H^[n] b) :
    exponent_factor_c x ≤ H^[n + 31] b := by
  unfold exponent_factor_c
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply unary_op10_iterated_bound_5 h | apply one_var_iterated_bound_12 h
    | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le

theorem one_var_iterated_bound_16 (hx : x ≤ H^[n] b) :
    factorial_power_bound_frame_existence_vanishing_bounds_3 x ≤ H^[n + 16] b := by
  unfold factorial_power_bound_frame_existence_vanishing_bounds_3
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply unary_op10_iterated_bound_5 h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings
    | apply h.dual_scalar_mul_le | apply h.two_pow_q_le_C | apply h.factorial_le_iterate_succ_iterate_growth_coefficient

theorem one_var_iterated_bound_12_alt (hx : x ≤ H^[n] b) :
    exponent_factor_a x ≤ H^[n + 12] b := by
  unfold exponent_factor_a
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply unary_op10_iterated_bound_5 h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings
    | apply h.dual_scalar_mul_le

theorem slope_two_var_iterated_bound_1656 {slope : ℕ → ℕ → ℕ} (eventually_near_zero_2 : binary_fun_bounded_by_iterate H b 55 slope) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    iterate_Q slope x y ≤ H^[n + 1656] b := by
  unfold iterate_Q
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply eventually_near_zero_2 | apply seven_var_iterated_bound_326 h
    | apply one_var_iterated_bound_12 h | apply one_var_iterated_bound_41 h | apply one_var_iterated_bound_31 h | apply unary_op10_iterated_bound_5 h | apply one_var_iterated_bound_16 h
    | apply one_var_iterated_bound_12_alt h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le | apply h.two_pow_q_le_C | apply max_le

theorem slope_one_var_iterated_bound_4992 {slope : ℕ → ℕ → ℕ} (eventually_near_zero_2 : binary_fun_bounded_by_iterate H b 52 slope) (hx : x ≤ H^[n] b) :
    double_sum_bound_frame_existence_vanishing_bounds slope x ≤ H^[n + 4992] b := by
  unfold double_sum_bound_frame_existence_vanishing_bounds
  refine norm_finset_sum_le_padic_norm_bounds_and_embeddings h 3322 ?_ fun _ _ => norm_finset_sum_le_padic_norm_bounds_and_embeddings h 1661 ?_ fun _ _ => ?_
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply eventually_near_zero_2
    | apply slope_two_var_iterated_bound_1656 h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings

end bounded_height_framework.recursive_bound_theorems.approximation_condition_weighted_triple_approximation
