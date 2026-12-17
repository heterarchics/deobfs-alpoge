import Proofs.iterate_growth_bounds_5

namespace bounded_height_framework_2.recursive_bound_theorems.approximation_condition_weighted_triple_approximation

open bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.gaussian_theta_transformations

variable {H : ℕ → ℕ} {b n x y z u v w p q r s t : ℕ} (h : good_basis_data H)
include h

theorem iterate_bound_extended (hx : x ≤ H^[n] b) :
    bound_exponent_main x ≤ H^[n + 16] b := by
  unfold bound_exponent_main
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono
    | apply h.two_pow_q_le_C

theorem iterate_bound_extended_six (hx : x ≤ H^[n] b) :
    bound_twice_triangular x ≤ H^[n + 6] b := by
  unfold bound_twice_triangular
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono

theorem bound_fn11_iterate_shift (hx : x ≤ H^[n] b) :
    expr_b x ≤ H^[n + 11] b := by
  unfold expr_b
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply iterate_bound_extended_six h
    | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings

theorem bound_fn8_iterate_shift (hx : x ≤ H^[n] b) :
    bound_shifted_quadratic x ≤ H^[n + 8] b := by
  unfold bound_shifted_quadratic
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono

theorem bound_fn6_iterate_shift (hx : x ≤ H^[n] b) :
    expr_c x ≤ H^[n + 6] b := by
  unfold expr_c
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono

theorem bound_fn9_iterate_shift (hx : x ≤ H^[n] b) :
    expr_d x ≤ H^[n + 9] b := by
  unfold expr_d
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono
    | apply h.two_pow_q_le_C

theorem unary_fn_bound_n_plus_8 (hx : x ≤ H^[n] b) :
    bound_quadratic_exponent x ≤ H^[n + 8] b := by
  unfold bound_quadratic_exponent
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono
    | apply h.two_pow_q_le_C

theorem unary_fn_bound_n_plus_14 (hx : x ≤ H^[n] b) :
    bound_cubic_exponent x ≤ H^[n + 14] b := by
  unfold bound_cubic_exponent
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply unary_fn_bound_n_plus_8 h
    | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono | apply h.two_pow_q_le_C

theorem unary_fn_bound_n_plus_25 (hx : x ≤ H^[n] b) :
    bound_double_quadratic x ≤ H^[n + 25] b := by
  unfold bound_double_quadratic
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply unary_fn_bound_n_plus_14 h
    | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono | apply h.two_pow_q_le_C

theorem twelve_ary_fn_bound_n_plus_59 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) (ratio_le_sum_cross : v ≤ H^[n] b)
    (hw : w ≤ H^[n] b) (hp : p ≤ H^[n] b) (hq : q ≤ H^[n] b) (hr : r ≤ H^[n] b) (hs : s ≤ H^[n] b)
    (ht : t ≤ H^[n] b) :
    diophantine_complexity_bound.complexity_bound_nat x y z u v w p q r s t ≤ H^[n + 59] b := by
  unfold diophantine_complexity_bound.complexity_bound_nat
  dsimp only
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono

theorem growth_bound_square {FP : ℕ → ℕ} (abs_fp_eq_fp : iterate_bound_prop_iterated_operation_bounds H b 14 FP) {frobenius_lift_theta_axioms_bundle : ℕ → ℕ} (h_witness_97 : iterate_bound_prop_iterated_operation_bounds H b 11 frobenius_lift_theta_axioms_bundle) {algebraic_zeros_property : ℕ → ℕ}
    (h_kernel_bound_5 : iterate_bound_prop_iterated_operation_bounds H b 9 algebraic_zeros_property) {mobius_transformations_list : ℕ → ℕ} (h_norm_bound_6 : iterate_bound_prop_iterated_operation_bounds H b 12 mobius_transformations_list) {solution_constraints : ℕ → ℕ} (h_finite_dim_4 : iterate_bound_prop_iterated_operation_bounds H b 28 solution_constraints)
    (hx : x ≤ H^[n] b) :
    diophantine_complexity_bound.bound FP frobenius_lift_theta_axioms_bundle algebraic_zeros_property mobius_transformations_list solution_constraints x ≤ H^[n + 146] b := by
  unfold diophantine_complexity_bound.bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply abs_fp_eq_fp | apply h_witness_97 | apply h_kernel_bound_5
    | apply h_norm_bound_6 | apply h_finite_dim_4 | apply twelve_ary_fn_bound_n_plus_59 h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono | apply h.two_pow_q_le_C

theorem unary_fn_bound_n_plus_6 (hx : x ≤ H^[n] b) :
    expr_e x ≤ H^[n + 6] b := by
  unfold expr_e
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono

theorem unary_fn_bound_n_plus_14_alt (hx : x ≤ H^[n] b) :
    expr_f x ≤ H^[n + 14] b := by
  unfold expr_f
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono

theorem bound_two_param_fn48_iterate {F : ℕ → ℕ} (hF : iterate_bound_prop_iterated_operation_bounds H b 9 F) {F' : ℕ → ℕ} (hF' : iterate_bound_prop_iterated_operation_bounds H b 17 F')
    (hx : x ≤ H^[n] b) :
    expr_l_with_opaque_bh F F' x ≤ H^[n + 48] b := by
  unfold expr_l_with_opaque_bh
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply hF | apply hF' | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings
    | apply h.valuation_mul_mono

theorem unary_fn_bound_n_plus_6_alt2 (hx : x ≤ H^[n] b) :
    expr_m_power x ≤ H^[n + 6] b := by
  unfold expr_m_power
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono
    | apply h.two_pow_q_le_C

theorem unary_fn_bound_n_plus_13 (hx : x ≤ H^[n] b) :
    expr_n x ≤ H^[n + 13] b := by
  unfold expr_n
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply unary_fn_bound_n_plus_6_alt2 h
    | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono

theorem binary_fn15_iterate_bound (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    expr_o x y ≤ H^[n + 15] b := by
  unfold expr_o
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono

theorem binary_fn33_iterate_bound (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    expr_p_composite_bound x y ≤ H^[n + 33] b := by
  unfold expr_p_composite_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply unary_fn_bound_n_plus_13 h | apply binary_fn15_iterate_bound h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings

theorem binary_op_two_bound_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    bound_expr_c_N x y ≤ H^[n + 41] b := by
  unfold bound_expr_c_N
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply binary_fn33_iterate_bound h
    | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono

theorem unary_op_one_bound_iterate (hx : x ≤ H^[n] b) :
    bound_factorial_power_gaussian_theta_transformations x ≤ H^[n + 7] b := by
  unfold bound_factorial_power_gaussian_theta_transformations
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.valuation_mul_mono | apply h.two_pow_q_le_C
    | apply h.factorial_le_iterate_succ_iterate_growth_coefficient | apply norm_sub_le_of_le_padic_norm_bounds_and_embeddings | apply div_le_of_le

theorem binary_op_three_bound_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    linear_N_r x y ≤ H^[n + 6] b := by
  unfold linear_N_r
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono

theorem ternary_op_thirteen_bound_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    quadratic_N_p_r x y z ≤ H^[n + 13] b := by
  unfold quadratic_N_p_r
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply binary_op_three_bound_iterate h
    | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono

theorem ternary_op_nineteen_bound_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    shifted_quadratic_N_p_r x y z ≤ H^[n + 19] b := by
  unfold shifted_quadratic_N_p_r
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply ternary_op_thirteen_bound_iterate h
    | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono

theorem ternary_op_thirty_bound_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    expr_power_linear_with_shifted_quadratic x y z ≤ H^[n + 30] b := by
  unfold expr_power_linear_with_shifted_quadratic
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply ternary_op_nineteen_bound_iterate h
    | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono | apply h.two_pow_q_le_C

theorem ternary_op_forty_three_bound_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    scaled_composite_N_p_r x y z ≤ H^[n + 43] b := by
  unfold scaled_composite_N_p_r
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply ternary_op_thirty_bound_iterate h
    | apply binary_op_three_bound_iterate h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono

theorem quaternary_op_eighty_seven_bound_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    scaled_sum_N_p_b_r x y z u ≤ H^[n + 87] b := by
  unfold scaled_sum_N_p_b_r
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply ternary_op_forty_three_bound_iterate h
    | apply ternary_op_thirty_bound_iterate h | apply binary_op_three_bound_iterate h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono

theorem quinary_op_one_seventy_eight_bound_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (ratio_le_sum_cross : v ≤ H^[n] b) :
    full_bound_N_m_p_b_r x y z u v ≤ H^[n + 178] b := by
  unfold full_bound_N_m_p_b_r
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply binary_op_three_bound_iterate h
    | apply ternary_op_thirteen_bound_iterate h | apply ternary_op_nineteen_bound_iterate h | apply ternary_op_forty_three_bound_iterate h
    | apply quaternary_op_eighty_seven_bound_iterate h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono

theorem unary_op_twenty_four_bound_iterate (hx : x ≤ H^[n] b) :
    expr_a x ≤ H^[n + 24] b := by
  unfold expr_a
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply iterate_bound_extended_six h
    | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono | apply h.two_pow_q_le_C | apply h.factorial_le_iterate_succ_iterate_growth_coefficient | apply norm_sub_le_of_le_padic_norm_bounds_and_embeddings | apply div_le_of_le

theorem unary_op_seven_bound_iterate_alt (hx : x ≤ H^[n] b) :
    bound_triple_shifted_quadratic x ≤ H^[n + 7] b := by
  unfold bound_triple_shifted_quadratic
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono

theorem unary_op_nine_bound_iterate (hx : x ≤ H^[n] b) :
    degree_bound_function_gaussian_theta_transformations x ≤ H^[n + 9] b := by
  unfold degree_bound_function_gaussian_theta_transformations
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono
    | apply h.two_pow_q_le_C | apply h.factorial_le_iterate_succ_iterate_growth_coefficient

theorem unary_op_forty_one_bound_iterate (hx : x ≤ H^[n] b) :
    bounding_function_definition x ≤ H^[n + 41] b := by
  unfold bounding_function_definition
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply unary_op_nine_bound_iterate h
    | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono | apply h.two_pow_q_le_C

theorem function_composition_bound_iterate {F : ℕ → ℕ} (hF : iterate_bound_prop_iterated_operation_bounds H b 17 F) (hx : x ≤ H^[n] b) :
    f_bound_expr F x ≤ H^[n + 27] b := by
  unfold f_bound_expr
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply hF | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings
    | apply h.valuation_mul_mono

theorem pair_op_twenty_nine_bound_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    pair_polynomial_expr (x, y) ≤ H^[n + 29] b := by
  unfold pair_polynomial_expr
  dsimp only
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono

theorem function_composition_thirty_bound_iterate {FC : ℕ → ℕ} (h_total_deg_zero : iterate_bound_prop_iterated_operation_bounds H b 17 FC) (hx : x ≤ H^[n] b) :
    fc_bound_expr FC x ≤ H^[n + 30] b := by
  unfold fc_bound_expr
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h_total_deg_zero | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings
    | apply h.valuation_mul_mono

theorem cubic_c0_expr_iterate_bound (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    cubic_c0_expression x y ≤ H^[n + 15] b := by
  unfold cubic_c0_expression
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono

theorem unary_fn_bound_n_plus_284 {F : ℕ → ℕ} (hF : iterate_bound_prop_iterated_operation_bounds H b 281 F) (hx : x ≤ H^[n] b) :
    max_F_M F x ≤ H^[n + 284] b := by
  unfold max_F_M
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply hF | apply max_le

theorem ten_arg_composite_bound_n_plus_1677 {h_finite_cover_2 : ℕ → ℕ} (h_f_prop : iterate_bound_prop_iterated_operation_bounds H b 19 h_finite_cover_2) {F₁ : ℕ → ℕ} (hF₁ : iterate_bound_prop_iterated_operation_bounds H b 149 F₁)
    {F₂ : ℕ → ℕ} (hF₂ : iterate_bound_prop_iterated_operation_bounds H b 51 F₂) {F₃ : ℕ → ℕ} (h_iterated_bounds : iterate_bound_prop_iterated_operation_bounds H b 58 F₃) {c₀ : ℕ → ℕ}
    (hc₀ : iterate_bound_prop_iterated_operation_bounds H b 10 c₀) {F₄ : ℕ → ℕ} (iterated_bounds : iterate_bound_prop_iterated_operation_bounds H b 278 F₄) {bound_fn_2 : ℕ → ℕ} (h_iterated_bound_3 : iterate_bound_prop_iterated_operation_bounds H b 30 bound_fn_2)
    {iterated_max_bound_fn : ℕ → ℕ} (iterate_bound : iterate_bound_prop_iterated_operation_bounds H b 46 iterated_max_bound_fn) {w_binary_func : ℕ → ℕ → ℕ} (h_binary_bound : binary_fun_bounded_by_iterate H b 33 w_binary_func) {iterated_max_fn : ℕ → ℕ → ℕ}
    (h_bounded_2 : binary_fun_bounded_by_iterate H b 18 iterated_max_fn) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    iterated_max_bound h_finite_cover_2 F₁ F₂ F₃ c₀ F₄ bound_fn_2 iterated_max_bound_fn w_binary_func iterated_max_fn x y z ≤ H^[n + 1677] b := by
  unfold iterated_max_bound
  dsimp only
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h_f_prop
    | apply hF₁ | apply hF₂ | apply h_iterated_bounds | apply hc₀ | apply iterated_bounds | apply h_iterated_bound_3 | apply iterate_bound | apply h_binary_bound | apply h_bounded_2
    | apply unary_fn_bound_n_plus_284 h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono | apply max_le

theorem four_arg_aux_bound_iterate_bound (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    aux_bound_nested x y z u ≤ H^[n + 1680] b := by
  unfold aux_bound_nested
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | apply ten_arg_composite_bound_n_plus_1677 h
    | apply iterate_bound_extended h | apply growth_bound_square h | apply bound_fn11_iterate_shift h
    | apply bound_fn8_iterate_shift h | apply bound_fn6_iterate_shift h
    | apply bound_fn9_iterate_shift h | apply unary_fn_bound_n_plus_25 h
    | apply bound_two_param_fn48_iterate h | apply unary_fn_bound_n_plus_6 h
    | apply unary_fn_bound_n_plus_14_alt h | apply binary_op_two_bound_iterate h | apply unary_op_one_bound_iterate h
    | apply quinary_op_one_seventy_eight_bound_iterate h | apply unary_op_twenty_four_bound_iterate h | apply unary_op_seven_bound_iterate_alt h
    | apply unary_op_forty_one_bound_iterate h | apply function_composition_bound_iterate h | apply pair_op_twenty_nine_bound_iterate h
    | apply function_composition_thirty_bound_iterate h | apply cubic_c0_expr_iterate_bound h

theorem eight_arg_composite_bound_n_plus_3107 {J₀ : ℕ → ℕ → ℕ} (hJ₀ : binary_fun_bounded_by_iterate H b 1182 J₀) {F : ℕ → ℕ → ℕ → ℕ} (hF : ternary_fun_bounded_by_iterate H b 143 F)
    {a' : ℕ → ℕ → ℕ} (ha' : binary_fun_bounded_by_iterate H b 39 a') {p₀ : ℕ → ℕ → ℕ} (hp₀ : binary_fun_bounded_by_iterate H b 3 p₀) {a₁ : ℕ → ℕ}
    (ha₁ : iterate_bound_prop_iterated_operation_bounds H b 5 a₁) {is_zariski_closed_up_to_degree : ℕ → ℕ → ℕ → ℕ → ℕ} (h_c_le_t : quaternary_fun_bounded_by_iterate H b 1683 is_zariski_closed_up_to_degree) {simultaneous_diagonalization_data : ℕ → ℕ}
    (hFc : iterate_bound_prop_iterated_operation_bounds H b 19 simultaneous_diagonalization_data) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    nested_complexity_expression J₀ F a' p₀ a₁ is_zariski_closed_up_to_degree simultaneous_diagonalization_data x y z ≤ H^[n + 3107] b := by
  unfold nested_complexity_expression
  dsimp only
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply hJ₀ | apply hF | apply ha'
    | apply hp₀ | apply ha₁ | apply h_c_le_t | apply hFc | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono

theorem five_fn_composite_bound_n_plus_3110 {B : ℕ → ℕ} (hB : iterate_bound_prop_iterated_operation_bounds H b 4 B) {G : ℕ → ℕ} (hG : iterate_bound_prop_iterated_operation_bounds H b 4 G) {G₁ : ℕ → ℕ}
    (hG₁ : iterate_bound_prop_iterated_operation_bounds H b 4 G₁) {G₂ : ℕ → ℕ} (hG₂ : iterate_bound_prop_iterated_operation_bounds H b 4 G₂) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b)
    (hz : z ≤ H^[n] b) :
    aux_bound_full B G G₁ G₂ x y z ≤ H^[n + 3110] b := by
  unfold aux_bound_full
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply hB
    | apply hG | apply hG₁ | apply hG₂ | apply eight_arg_composite_bound_n_plus_3107 h | apply four_arg_bound_1179 h
    | apply three_arg_bound_140 h | apply two_arg_bound_36 h | apply four_arg_aux_bound_iterate_bound h
    | apply iterate_bound_extended h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono

theorem four_arg_composite_bound_n_plus_3154 {G : ℕ → ℕ} (hG : iterate_bound_prop_iterated_operation_bounds H b 7 G) {F : ℕ → ℕ} (hF : iterate_bound_prop_iterated_operation_bounds H b 8 F) {C : ℕ → ℕ → ℕ → ℕ}
    (hC : ternary_fun_bounded_by_iterate H b 3113 C) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    scaled_cone_bound G F C x y z u ≤ H^[n + 3154] b := by
  unfold scaled_cone_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply hG | apply hF | apply hC
    | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono

theorem simplified_formula_iterate_bound (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    bound_simplified_formula x y ≤ H^[n + 7] b := by
  unfold bound_simplified_formula
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono
    | apply norm_sub_le_of_le_padic_norm_bounds_and_embeddings

theorem g_n_formula_iterate_bound (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    bound_g_n_formula x y ≤ H^[n + 9] b := by
  unfold bound_g_n_formula
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono
    | apply norm_sub_le_of_le_padic_norm_bounds_and_embeddings

theorem five_arg_composite_bound_n_plus_3400 {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hC₁ : quaternary_fun_bounded_by_iterate H b 218 C₁) {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ}
    (h_cover_bound : quaternary_fun_bounded_by_iterate H b 3160 C₈) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    composite_bound_C1C8 C₁ C₈ x y z u ≤ H^[n + 3400] b := by
  unfold composite_bound_C1C8
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply hC₁ | apply h_cover_bound
    | apply simplified_formula_iterate_bound h | apply g_n_formula_iterate_bound h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono

theorem five_arg_composite_bound_n_plus_6803 {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hC₁ : quaternary_fun_bounded_by_iterate H b 215 C₁) {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ}
    (h_cover_bound : quaternary_fun_bounded_by_iterate H b 3157 C₈) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    adjusted_error_constant C₁ C₈ x y z u ≤ H^[n + 6803] b := by
  unfold adjusted_error_constant
  split_ifs
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply hC₁
    | apply h_cover_bound | apply five_arg_composite_bound_n_plus_3400 h

theorem three_fn_composite_bound_n_plus_299 {M₁ : ℕ → ℕ → ℕ} (hM₁ : binary_fun_bounded_by_iterate H b 71 M₁) {M₂ : ℕ → ℕ} (hM₂ : iterate_bound_prop_iterated_operation_bounds H b 6 M₂)
    {m0_exists : ℕ → ℕ} (h_iterate_bound_4 : iterate_bound_prop_iterated_operation_bounds H b 208 m0_exists) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    product_bound_M1M2 M₁ M₂ m0_exists x y ≤ H^[n + 299] b := by
  unfold product_bound_M1M2
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply hM₁ | apply hM₂ | apply h_iterate_bound_4 | apply g_n_formula_iterate_bound h | apply h.valuation_mul_mono

theorem three_fn_composite_bound_n_plus_601 {M₁ : ℕ → ℕ → ℕ} (hM₁ : binary_fun_bounded_by_iterate H b 68 M₁) {M₂ : ℕ → ℕ} (hM₂ : iterate_bound_prop_iterated_operation_bounds H b 3 M₂) {m0_exists : ℕ → ℕ}
    (h_iterate_bound_4 : iterate_bound_prop_iterated_operation_bounds H b 205 m0_exists) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    case_split_bound_gaussian_theta_transformations M₁ M₂ m0_exists x y ≤ H^[n + 601] b := by
  unfold case_split_bound_gaussian_theta_transformations
  split_ifs
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply hM₁
    | apply hM₂ | apply h_iterate_bound_4 | apply three_fn_composite_bound_n_plus_299 h

end bounded_height_framework_2.recursive_bound_theorems.approximation_condition_weighted_triple_approximation
