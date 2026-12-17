module
public import Proofs.problem_instance_params
import Proofs.circuit_complexity_encoding
import Proofs.choice_cubic_bound
import Proofs.cardinality_param_bounds
import Proofs.cardinality_bounds_rank

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding

private theorem Choice.choice_implies_existence {k : natural_params_struct} {pair_four_eq_neg_2 : extended_params_struct} {P : large_params_struct} {g : guide_parameters} (h : Choice k pair_four_eq_neg_2 P g) : valid_params_probabilistic_independence_bounds k pair_four_eq_neg_2 P := by
  exact ⟨
    h.one_le_I_one, h.three_le_two_pow_I_one, h.one_le_Co_choice_cardinality_bounds_3, h.k_times_Co_le, h.n0_mul_pow_three_le_no, h.no_divides_two_pow_l_plus_one, h.K_mul_no_le_two_pow, h.K_Co_no_mul_le_D_one,
    h.one_le_gamma_one, h.gamma_one_le_two_pow_I_one, h.six561_plus_k_a_I_one_lt_two_pow, h.two_pow_k_a_I_one_mul_gamma_one_le_two_pow_l_plus_one, h.six561_plus_k_a_I_one_plus_le_q_one, h.k_a_plus_1000_le_q_one, h.l_plus_one_le_q_one, h.two_pow_l_plus_one_mul_expression_le_y,
    h.nine_mul_y_mul_two_pow_k_a_I_one_le_two_pow_T_prime, h.two_pow_k_a_I_one_mul_sigma_one_le_n_one, h.c_one_plus_product_term_plus_s_le, h.opaque_predicate_on_partition_parameters, h.two_mul_sum_le_two_pow_T_times_card_times_product, h.one_le_y_x, h.zero_lt_D_one, h.D_one_le_D,
    h.h_le_2, h.le_choice_cardinality_bounds, h.sum_le_sqrt_bound, h.choice_q_H_pi_bound, h.choice_H_pi_plus_terms_le_2T, h.choice_cp_log_q_bound, h.le_H_plus_one_times_pi, h.choice_H_plus_one_le_2_b,
    h.choice_b_le_T, h.T_ge_ten_pow_eight, h.choice_2_aI1_n1_le_k0_2T, h.choice_a_n1_bound, h.card_le_two_pow_T, h.choice_complex_product_le, h.le_two_pow_T, h.i_two_ge_one,
    h.alpha_plus_three_le_two_pow_i_two, h.index_type_d_lower_bound_one, h.k_times_index_type_d_bounded_by, h.choice_cubic_bound, h.divides_power_of_two, h.k_times_bounded_by_power_of_two, h.choice_triple_product_bound_choice_cardinality_bounds_3, h.gamma_two_lower_bound_one,
    h.gamma2_upper_bound_by_two_pow_I2, h.choice_complex_inequality, h.y2_lower_bound_by_one, h.card_combined_type_le_y2, h.choice_y2_power_bound, h.choice_sigma3_bound, h.choice_combined_upper_bound, h.choice_structural_property,
    h.choice_final_inequality, h.bound_on_scaled_n2, h.bound_sum_below_lambda, h.scaled_n2_term_below_lambda, h.q2_le_lambda_exponential_bound, h.sigma2_sigma3_bound, h.polynomial_T_bound_x2, h.x2_le_T_exponential_bound,
    h.W0_le_T, h.c_le_c2, h.D1_lt_d, h.two_pow_d_le_D, h.card_plus_linear_le_ceil_t_pow, h.linear_combination_bounded_by_exponential, h.complex_sum_bounded_by, h.c0_at_least_one,
    h.c0_prime_bound, h.n0_times_c0_cubed_bound, h.delta_le_v0_times_two_pow_T, h.n_is_positive_choice_cardinality_bounds, h.n_le_T_choice_cardinality_bounds_3, h.bound_256C_h_le_C0_v0_2T, h.bound_512C_sq_le_C0, h.bound_256C_sq_x_beta_le_C0prime,
    h.bound_C0_C0prime_beta_times_n_le_D, h.bound_3T_pow_C2_le_2_l1, h.bound_card_terms_times_2_l1_le_v, h.bound_2_3T4_C2_times_2_l1_le_v, h.bound_C2_v0_le_v, h.bound_C2_v_le_2_T, h.triple_T_pow_C2_le_sum_term, h.bound_W0_times_le_v,
    h.bound_2_3T4_C2_times_le_v, h.ceil_t_pow_le_T, h.sq_ceil_t_pow_le_z_pow_e_prime, h.C3_le_z_choice_cardinality_bounds_3, h.log2T_plus2_pow_C3_le_lam_choice_cardinality_bounds_3, h.C3_mul_n_plus_log2T_sq_le_kt, h.W3_pow2w_le_v, h.pow_T_half_mul_T_powC3_le_v,
    h.C3_mul_v0_le_v, h.z2_lam_v_le_2T, h.two_le_ceil_t_pow, h.choice_main_property_choice_cardinality_bounds_3⟩

set_option linter.unusedVariables false in
theorem existence_of_large_exponent_witness (k : natural_params_struct) (h1 : 1 ≤ k.a) (h2 : 1 ≤ k.e) (h3 : 1 ≤ k.K) : ∃ e', 8 ≤ e' ∧ ∀ pair_four_eq_neg_2 : extended_params_struct, pair_four_eq_neg_2.e' = e' →
    0 < pair_four_eq_neg_2.K → ∃ P, valid_params_probabilistic_independence_bounds k pair_four_eq_neg_2 P := by
  obtain ⟨e', coroot_commutes_with_other_e, hc⟩ := choice_exists_for_large_eprime k h1 h3
  refine ⟨e', coroot_commutes_with_other_e, fun pair_four_eq_neg_2 tk_plus_one_le _ => ?_⟩
  obtain ⟨P, g, hP⟩ := hc pair_four_eq_neg_2 tk_plus_one_le
  exact ⟨P, hP.choice_implies_existence⟩

end entropy_decomposition_determinant.circuit_complexity_encoding
