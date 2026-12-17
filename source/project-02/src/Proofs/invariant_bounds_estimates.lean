module

public import Proofs.matrix_step_choice_bounds

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.Choice
open cone_bound_implication_chain sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)

variable {k : natural_params_struct} {pair_four_eq_neg_2 : extended_params_struct} {P : solution_data_main_conjecture_and_valuation_frame} {g : guide_parameters} (h : Choice k pair_four_eq_neg_2 P g)
include h

theorem one_le_I1 : 1 ≤ P.I₁ := by eval_at_s_eq_eval_at_t_plus_offset h
theorem three_le_two_pow_I1 : 0 + 3 ≤ 2 ^ P.I₁ := by
  macro_name h
  closest_predecessor_le_index h
theorem one_le_Co_choice_cardinality_bounds_2 : 1 ≤ P.Co := h.power_2.Co.lo.to_nat_primrec
theorem K_Co_le : k.K * P.Co ≤ P.theta_span_condition_cyclotomic_field_height_bounds := by
  macro_name h
  closest_predecessor_le_index h
theorem n0_pow3_le_no : k.n₀ * (P.Co + P.theta_span_condition_cyclotomic_field_height_bounds) ^ 3 ≤ P.no := by
  macro_name h
  closest_predecessor_le_index h
theorem no_divides_two_pow : P.no ∣ 2 ^ (P.l + 1) := by
  rw [h.power_2.no]
  exact pow_dvd_pow _ (by eval_at_s_eq_eval_at_t_plus_offset h)
theorem K_no_le_two_pow : k.K * P.no ≤ 2 ^ (P.l + 1) := by
  macro_name h
  closest_predecessor_le_index h
theorem K_Co_no_le_D1 : k.K * (P.Co + P.theta_span_condition_cyclotomic_field_height_bounds) * P.no ≤ P.D₁ := by
  macro_name h
  closest_predecessor_le_index h
theorem one_le_gamma1 : 1 ≤ P.γ₁ := h.power_2.γ₁.lo.to_nat_primrec
theorem gamma1_le_two_pow_I1 : P.γ₁ ≤ 2 ^ P.I₁ := by
  macro_name h
  closest_predecessor_le_index h
theorem six561_a_I1_lt_pow : 6561 + k.a * P.I₁ < 2 ^ P.p_adic_field_data := by
  macro_name h
  closest_predecessor_le_index h
theorem two_pow_aI1_gamma1_le_two_pow_l : 2 ^ (k.a * P.I₁ + 1) * P.γ₁ ≤ 2 ^ (P.l + 1) := by
  macro_name h
  closest_predecessor_le_index h
theorem linear_sum_le_q1 : 6561 + k.a * P.I₁ + P.p_adic_field_data ≤ P.q₁ := by eval_at_s_eq_eval_at_t_plus_offset h
theorem a_plus_1000_le_q1 : 0 + k.a + 1000 ≤ P.q₁ := by
  have := h.sc.sz_and_ratio_bounds
  eval_at_s_eq_eval_at_t_plus_offset h
theorem l_plus_one_le_q1 : P.l + 1 ≤ P.q₁ := by eval_at_s_eq_eval_at_t_plus_offset h
theorem exp_l_times_expression_le_y : 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.semiconj_map) ≤ P.y := by
  macro_name h
  closest_predecessor_le_index h
theorem nine_times_y_times_exp_le_T_prime : (0 + 3) ^ 2 * P.y * 2 ^ (k.a * P.I₁) ≤ 2 ^ P.T' := by
  macro_name h
  closest_predecessor_le_index h
theorem exp_k_a_I1_times_sigma1_le_n1 : 2 ^ (k.a * P.I₁) * P.σ₁ ≤ P.n₁ := by
  macro_name h
  closest_predecessor_le_index h
theorem c1_plus_exp_times_n1_times_poly_le :
    P.c₁ + 1 * (2 ^ (k.a * P.I₁) * P.n₁) * (4 * (k.K * 2 ^ (P.l + 1) * neg_log (2 ^ (P.l + 1))) + 3) + P.s ≤ P.eq_pow_two_4 := by
  macro_name h
  closest_predecessor_le_index h
theorem opaque_predicate_holds_for_scaled_count : (make_partition_params k.K P.Co P.theta_span_condition_cyclotomic_field_height_bounds (P.l + 1)).tendsto_cubic_bound P.eq_pow_two_4 (1 * (2 ^ (k.a * P.I₁) * P.n₁)) P.σ₁ := by
  have : ge_pow_two (P.Co * 2 ^ (P.l + 1) / k.K) (2 * g.A₁ + 2 * g.ζ + (P.l + 1) - g.ν) :=
    (h.power_2.Co.lo.mul (.log_level_pow_two _)).property_closed_under_division h.choice_admissibility_holds.K h.K (by eval_at_s_eq_eval_at_t_plus_offset h)
  have : ge_pow_two (P.theta_span_condition_cyclotomic_field_height_bounds * 2 ^ (P.l + 1) / k.K) (4 * g.A₁ + 3 * g.ζ + (P.l + 1) - g.ν) :=
    (h.power_2.theta_span_condition_cyclotomic_field_height_bounds.lo.mul (.log_level_pow_two _)).property_closed_under_division h.choice_admissibility_holds.K h.K (by eval_at_s_eq_eval_at_t_plus_offset h)
  simp only [parameter_tuple_circuit_complexity_encoding.tendsto_cubic_bound, make_partition_params]
  macro_name h
  constructor <;> closest_predecessor_le_index h
theorem double_linear_exponential_bound : 2 * (k.a * (P.I₁ + 2) * P.n₁ + P.γ₁ * (2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.semiconj_map) * 2 ^ P.T')) ≤
    2 ^ P.T * ((P.H + 1) * card P.W_x_T_l) * (2 ^ (k.a * P.I₁ + 1) * P.γ₁) := by
  macro_name h
  closest_predecessor_le_index h
theorem parameter_y_at_least_one : 1 ≤ P.y := h.power_2.y.lo.to_nat_primrec
theorem norm_quotient_bound : 0 < P.D₁ := h.power_2.D₁.lo.to_nat_primrec
theorem D1_bounded_by_D : P.D₁ ≤ P.D := by
  macro_name h
  closest_predecessor_le_index h
theorem h_bounded_by : P.h ≤ P.eq_pow_two_4 := by
  macro_name h
  closest_predecessor_le_index h
theorem bounded_by_choice_cardinality_bounds : P.eq_pow_two_4 ≤ P.eq_pow_two_2 := by
  macro_name h
  closest_predecessor_le_index h

theorem mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding : 0 < P.q := h.power_2.q.lo.to_nat_primrec
theorem q_times_H1_times_exp_le_H1_pi : P.q * (P.H + 1) * 2 ^ (P.T / 2 + 3) ≤ (P.H + 1) * P.π := by
  macro_name h
  closest_predecessor_le_index h
theorem H1_pi_plus_terms_le_exp_T : (P.H + 1) * P.π + P.option_eval_logheight * 2 + P.semiconj_map ≤ 2 ^ P.T := by
  macro_name h
  closest_predecessor_le_index h
theorem cp_log_q_times_H1_pi_le_q_times : k.cp * (Nat.log 2 P.q + 1) * (P.H + 1) * ((P.H + 1) * P.π) ≤ P.q * P.quadratic_fourier_condition := by
  have : le_pow_two (Nat.log 2 P.q + 1) g.ν := h.small ((Nat.succ_le_succ h.power_2.q.up.log2_le_level).trans (by eval_at_s_eq_eval_at_t_plus_offset h))
  macro_name h
  closest_predecessor_le_index h
theorem counting_function_upper_bound_choice_cardinality_bounds : P.quadratic_fourier_condition ≤ (P.H + 1) * P.π := by
  macro_name h
  closest_predecessor_le_index h
theorem height_plus_one_le_two_pow_bit : P.H + 1 ≤ 2 ^ P.b := by
  macro_name h
  closest_predecessor_le_index h
theorem bit_length_le_threshold : P.b ≤ P.T := by eval_at_s_eq_eval_at_t_plus_offset h
theorem valuation_subring_integral : 10 ^ 8 ≤ P.T := by
  macro_name h
  closest_predecessor_le_index h
theorem exponential_size_bound : 2 ^ (k.a * P.I₁) * P.n₁ ≤ P.k₀ * 2 ^ P.T := by
  macro_name h
  closest_predecessor_le_index h
theorem product_le_exponential : k.a * P.n₁ ≤ 2 ^ P.I₁ * (P.option_eval_logheight * 2 ^ P.T) := by
  macro_name h
  closest_predecessor_le_index h
theorem card_le_two_pow_threshold : card (P.instance_problem_instance_parameters_3 k) ≤ 2 ^ P.T := by
  macro_name h
  closest_predecessor_le_index h
theorem complex_expression_le_bound : (P.k₀ + k.e * P.I₁ + P.option_eval_logheight + P.semiconj_map + (P.H + 1) * (P.π + card P.W_x_T_l *
      (2 ^ (k.a * P.I₁ + 1) + card (P.instance_problem_instance_parameters_2 k) + card (P.instance_problem_instance_parameters_3 k)) + 1)) *
      (10 ^ 5 + 4 * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ + P.p_adic_field_data +
        (0 + k.a + 1) * (P.l + 1 + (k.a * P.I₁ + 1)) + 10 * P.T) ^ 1030 ≤ P.witt_index_inr_inr_inr_inl := by
  macro_name h
  closest_predecessor_le_index h
theorem bound_le_two_pow_threshold : P.witt_index_inr_inr_inr_inl ≤ 2 ^ P.T := by
  macro_name h
  closest_predecessor_le_index h

end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.Choice
