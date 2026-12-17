module

public import Proofs.problem_instance_params
import Proofs.large_extension_construction
import Proofs.choice_cardinality_bounds
import Proofs.choice_parameter_bounds
import Proofs.cardinality_index_bounds

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding

private theorem Choice.curve_point_to_tuple {k : natural_params_struct} {scaled_product_le_c_m_sq_c_le_one : extended_params_struct} {P : large_params_struct} {g : guide_parameters} (h : Choice k scaled_product_le_c_m_sq_c_le_one P g) : sieve_parameter_conditions k scaled_product_le_c_m_sq_c_le_one P :=
  ⟨h.one_le_I1, h.three_le_two_pow_I1, h.one_le_Co_choice_cardinality_bounds_2, h.K_Co_le, h.n0_pow3_le_no, h.no_divides_two_pow, h.K_no_le_two_pow, h.K_Co_no_le_D1, h.one_le_gamma1, h.gamma1_le_two_pow_I1, h.six561_a_I1_lt_pow, h.two_pow_aI1_gamma1_le_two_pow_l, h.linear_sum_le_q1, h.a_plus_1000_le_q1, h.l_plus_one_le_q1, h.exp_l_times_expression_le_y, h.nine_times_y_times_exp_le_T_prime,
    h.exp_k_a_I1_times_sigma1_le_n1, h.c1_plus_exp_times_n1_times_poly_le, h.opaque_predicate_holds_for_scaled_count, h.double_linear_exponential_bound, h.parameter_y_at_least_one, h.norm_quotient_bound, h.D1_bounded_by_D, h.h_bounded_by, h.bounded_by_choice_cardinality_bounds, h.parameter_q_positive, h.height_2_decomposition, h.height_2_forces_zero, h.decompose_height4_element, h.counting_function_upper_bound_choice_cardinality_bounds, h.height_plus_one_le_two_pow_bit, h.bit_length_le_threshold, h.valuation_subring_integral, h.g23_has_valuation_one,
    h.product_le_exponential, h.card_le_two_pow_threshold, h.complex_expression_le_bound, h.bound_le_two_pow_threshold, h.choice_I2_lower_bound, h.choice_alpha_exponential_bound, h.choice_lower_bound, h.choice_K_times_bound_choice_cardinality_bounds_2, h.choice_n0_cubic_bound, h.choice_divides_power_of_two, h.choice_K_times_bound_choice_cardinality_bounds_3, h.choice_triple_product_bound_choice_cardinality_bounds_2, h.gamma_two_lower_bound, h.gamma_two_upper_bound, h.exponential_growth_bound_choice_cardinality_bounds, h.y_two_lower_bound, h.cardinality_bounded_by_y_two, h.alpha_y_two_exponential_bound,
    h.sigma_three_exponential_bound, h.composite_upper_bound, h.predicate_application, h.n_two_gamma_two_inequality, h.sixteen_a_exponential_bound, h.uniform_lambda_bound, h.lambda_bound, h.q_two_lambda_bound, h.sigma_two_sigma_three_bound, h.t_power_five_bound, h.x2_le_two_pow_T, h.W0_times_le_two_pow_T, h.c_plus_times_two_pow_T_le_c2, h.join_meet_val_diff, h.degree_bound_by_discriminant, h.card_plus_linear_le, h.two_le_W3_two_pow_2,
    h.complex_sum_le, h.C0_at_least_one, h.C0prime_lower_bound, h.n0_cubed_le_n, h.delta_le_v0_times_2T, h.choice_dimension_positive, h.n_le_T_choice_cardinality_bounds_2, h.C_h_le_C0_v0_2T, h.C_squared_le_C0, h.C0prime_lower_bound_refined, h.sum_times_n_le_D, h.threeT_pow_C2_le_2l, h.card_times_2l_le_v, h.exp_3T4_C2_le_v, h.C2_v0_le_v, h.C2_v_le_2T, h.triple_T_pow_c2_le,
    h.w0_plus_times_le_v, h.pow_exp_3T_over4_plus_C2_times_le_v, h.le_T_choice_cardinality_bounds, h.sq_le_z_pow_eprime, h.C3_le_z_choice_cardinality_bounds_2, h.log2T_plus2_pow_C3_le_lam_choice_cardinality_bounds_2, h.C3_times_n_plus_log2T_sq_le_kt, h.W3_pow_2_times_plus1_le_v, h.pow_exp_T_half_plus_2_plus_kt_times_T_pow_C3_le_v, h.C3_times_v0_le_v, h.z_sq_times_lam_times_v_le_2_pow_T, h.two_le_2, h.main_choice_construction⟩

set_option linter.unusedVariables false in
theorem existence_of_large_exponent (k : natural_params_struct) (h1 : 1 ≤ k.a) (h2 : 1 ≤ k.e) (h3 : 1 ≤ k.K) : ∃ e', 8 ≤ e' ∧ ∀ scaled_product_le_c_m_sq_c_le_one : extended_params_struct, scaled_product_le_c_m_sq_c_le_one.e' = e' →
    0 < scaled_product_le_c_m_sq_c_le_one.K → ∃ P, sieve_parameter_conditions k scaled_product_le_c_m_sq_c_le_one P := by
  obtain ⟨e', opaque_ten_hypothesis_implication_chain, H⟩ := existence_of_large_extension k h1 h3
  refine ⟨e', opaque_ten_hypothesis_implication_chain, fun scaled_product_le_c_m_sq_c_le_one he _ => ?_⟩
  obtain ⟨P, g, h⟩ := H scaled_product_le_c_m_sq_c_le_one he
  exact ⟨P, h.curve_point_to_tuple⟩

end entropy_decomposition_determinant.circuit_complexity_encoding
