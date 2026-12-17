module
public import Proofs.flat_poly_choice_bounds

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.Choice
open cone_bound_implication_chain sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)

variable {k : natural_params_struct} {pair_four_eq_neg_2 : extended_params_struct} {P : automorphic_data_axioms} {g : guide_parameters} (h : Choice k pair_four_eq_neg_2 P g)
include h

theorem one_le_I_one : 1 ≤ P.I₁ := by
  nonneg_pairing_implies_vh h
theorem one_le_two_pow_nat : 0 + 3 ≤ 2 ^ P.I₁ := by
  macro_name h; ad_mul_vec_mem_iff h
theorem positive_definite_preserved_by : 1 ≤ P.Co := by
  exact h.nat_poly_bound_growth_bound_predicates.Co.lo.to_nat_primrec
theorem k_times_Co_le : k.K * P.Co ≤ P.theta_span_condition_cyclotomic_field_height_bounds := by
  macro_name h; ad_mul_vec_mem_iff h
theorem n0_mul_pow_three_le_no : k.n₀ * (P.Co + P.theta_span_condition_cyclotomic_field_height_bounds) ^ 3 ≤ P.no := by
  macro_name h; ad_mul_vec_mem_iff h
theorem no_divides_two_pow_l_plus_one : P.no ∣ 2 ^ (P.l + 1) := by
  rw [show P.no = _ from h.nat_poly_bound_growth_bound_predicates.no]; exact pow_dvd_pow 2 (by nonneg_pairing_implies_vh h)
theorem K_mul_no_le_two_pow : k.K * P.no ≤ 2 ^ (P.l + 1) := by
  macro_name h; ad_mul_vec_mem_iff h
theorem K_Co_no_mul_le_D_one : k.K * (P.Co + P.theta_span_condition_cyclotomic_field_height_bounds) * P.no ≤ P.D₁ := by
  macro_name h; ad_mul_vec_mem_iff h
theorem one_le_gamma_one : 1 ≤ P.γ₁ := by
  exact h.nat_poly_bound_growth_bound_predicates.γ₁.lo.to_nat_primrec
theorem gamma_one_le_two_pow_I_one : P.γ₁ ≤ 2 ^ P.I₁ := by
  macro_name h; ad_mul_vec_mem_iff h
theorem six561_plus_k_a_I_one_lt_two_pow : 6561 + k.a * P.I₁ < 2 ^ P.p_adic_field_data_2 := by
  macro_name h; ad_mul_vec_mem_iff h
theorem two_pow_k_a_I_one_mul_gamma_one_le_two_pow_l_plus_one : 2 ^ (k.a * P.I₁ + 1) * P.γ₁ ≤ 2 ^ (P.l + 1) := by
  macro_name h; ad_mul_vec_mem_iff h
theorem six561_plus_k_a_I_one_plus_le_q_one : 6561 + k.a * P.I₁ + P.p_adic_field_data_2 ≤ P.q₁ := by
  nonneg_pairing_implies_vh h
theorem k_a_plus_1000_le_q_one : 0 + k.a + 1000 ≤ P.q₁ := by
  have := h.sc.sz_and_ratio_bounds; nonneg_pairing_implies_vh h
theorem l_plus_one_le_q_one : P.l + 1 ≤ P.q₁ := by
  nonneg_pairing_implies_vh h
theorem two_pow_l_plus_one_mul_expression_le_y : 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.semiconj_map) ≤ P.y := by
  macro_name h; ad_mul_vec_mem_iff h
theorem nine_mul_y_mul_two_pow_k_a_I_one_le_two_pow_T_prime : (0 + 3) ^ 2 * P.y * 2 ^ (k.a * P.I₁) ≤ 2 ^ P.T' := by
  macro_name h; ad_mul_vec_mem_iff h
theorem two_pow_k_a_I_one_mul_sigma_one_le_n_one : 2 ^ (k.a * P.I₁) * P.σ₁ ≤ P.n₁ := by
  macro_name h; ad_mul_vec_mem_iff h
theorem c_one_plus_product_term_plus_s_le :
    P.c₁ + 1 * (2 ^ (k.a * P.I₁) * P.n₁) * (4 * (k.K * 2 ^ (P.l + 1) * theta_log_map (2 ^ (P.l + 1))) + 3) + P.s ≤ P.eq_pow_two_4 := by
  macro_name h; ad_mul_vec_mem_iff h
theorem opaque_predicate_on_partition_parameters : (make_partition_params k.K P.Co P.theta_span_condition_cyclotomic_field_height_bounds (P.l + 1)).parameter_constraints_modular_lift_approximations P.eq_pow_two_4 (1 * (2 ^ (k.a * P.I₁) * P.n₁)) P.σ₁ := by
  have hK := h.K
  have e₁ : covering_condition_weight_decomposition_proximity (P.Co * 2 ^ (P.l + 1) / k.K) (2 * g.A₁ + 2 * g.ζ + (P.l + 1) - g.ν) :=
    covering_condition_weight_decomposition_proximity.bounded_div_instance (covering_condition_weight_decomposition_proximity.mul h.nat_poly_bound_growth_bound_predicates.Co.lo (covering_condition_weight_decomposition_proximity.is_pow_two_of_pow _)) h.choice_main_property_choice_cardinality_bounds_2.K (by omega) (by nonneg_pairing_implies_vh h)
  have e₂ : covering_condition_weight_decomposition_proximity (P.theta_span_condition_cyclotomic_field_height_bounds * 2 ^ (P.l + 1) / k.K) (4 * g.A₁ + 3 * g.ζ + (P.l + 1) - g.ν) :=
    covering_condition_weight_decomposition_proximity.bounded_div_instance (covering_condition_weight_decomposition_proximity.mul h.nat_poly_bound_growth_bound_predicates.theta_span_condition_cyclotomic_field_height_bounds.lo (covering_condition_weight_decomposition_proximity.is_pow_two_of_pow _)) h.choice_main_property_choice_cardinality_bounds_2.K (by omega) (by nonneg_pairing_implies_vh h)
  simp only [parameter_tuple_circuit_complexity_encoding.parameter_constraints_modular_lift_approximations, make_partition_params]
  constructor <;> (macro_name h; ad_mul_vec_mem_iff h)
theorem two_mul_sum_le_two_pow_T_times_card_times_product : 2 * (k.a * (P.I₁ + 2) * P.n₁ + P.γ₁ * (2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.semiconj_map) * 2 ^ P.T')) ≤
    2 ^ P.T * ((P.H + 1) * card P.W_x_T_l) * (2 ^ (k.a * P.I₁ + 1) * P.γ₁) := by
  macro_name h; ad_mul_vec_mem_iff h
theorem one_le_y_x : 1 ≤ P.y := by
  exact h.nat_poly_bound_growth_bound_predicates.y.lo.to_nat_primrec
theorem zero_pos_def : 0 < P.D₁ := by
  exact h.nat_poly_bound_growth_bound_predicates.D₁.lo.to_nat_primrec
theorem D_one_le_D : P.D₁ ≤ P.D := by
  macro_name h; ad_mul_vec_mem_iff h
theorem h_le_2 : P.h ≤ P.eq_pow_two_4 := by
  macro_name h; ad_mul_vec_mem_iff h
theorem theta_submodule : P.eq_pow_two_4 ≤ P.eq_pow_two_2 := by
  macro_name h; ad_mul_vec_mem_iff h

theorem height_one_inv_le_two : 0 < P.q := by
  exact h.nat_poly_bound_growth_bound_predicates.q.lo.to_nat_primrec
theorem choice_q_H_pi_bound : P.q * (P.H + 1) * 2 ^ (P.T / 2 + 3) ≤ (P.H + 1) * P.π := by
  macro_name h; ad_mul_vec_mem_iff h
theorem m_divisible_by_three : (P.H + 1) * P.π + P.triangular_group_structure * 2 + P.semiconj_map ≤ 2 ^ P.T := by
  macro_name h; ad_mul_vec_mem_iff h
theorem choice_cp_log_q_bound : k.cp * (Nat.log 2 P.q + 1) * (P.H + 1) * ((P.H + 1) * P.π) ≤ P.q * P.cubic_rational_function_identity := by
  have hq : p_adic_field_data (Nat.log 2 P.q + 1) g.ν := h.small (by have := h.nat_poly_bound_growth_bound_predicates.q.up.log_bound_by_c; nonneg_pairing_implies_vh h)
  macro_name h; ad_mul_vec_mem_iff h
theorem le_H_plus_one_times_pi : P.cubic_rational_function_identity ≤ (P.H + 1) * P.π := by
  macro_name h; ad_mul_vec_mem_iff h
theorem choice_H_plus_one_le_2_b : P.H + 1 ≤ 2 ^ P.b := by
  macro_name h; ad_mul_vec_mem_iff h
theorem choice_b_le_T : P.b ≤ P.T := by
  nonneg_pairing_implies_vh h
theorem spec_condition_a : 10 ^ 8 ≤ P.T := by
  macro_name h; ad_mul_vec_mem_iff h
theorem bound_iterated : 2 ^ (k.a * P.I₁) * P.n₁ ≤ P.k₀ * 2 ^ P.T := by
  macro_name h; ad_mul_vec_mem_iff h
theorem k_leq_R_bound : k.a * P.n₁ ≤ 2 ^ P.I₁ * (P.triangular_group_structure * 2 ^ P.T) := by
  macro_name h; ad_mul_vec_mem_iff h
theorem card_le_two_pow_T : card (P.instance_problem_instance_parameters_3 k) ≤ 2 ^ P.T := by
  macro_name h; ad_mul_vec_mem_iff h
theorem block_matrix_assembly : (P.k₀ + k.e * P.I₁ + P.triangular_group_structure + P.semiconj_map + (P.H + 1) * (P.π + card P.W_x_T_l *
      (2 ^ (k.a * P.I₁ + 1) + card (P.instance_problem_instance_parameters_2 k) + card (P.instance_problem_instance_parameters_3 k)) + 1)) *
      (10 ^ 5 + 4 * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ + P.p_adic_field_data_2 +
        (0 + k.a + 1) * (P.l + 1 + (k.a * P.I₁ + 1)) + 10 * P.T) ^ 1030 ≤ P.witt_index_inr_inr_inr_inl := by
  macro_name h; ad_mul_vec_mem_iff h
theorem le_two_pow_T : P.witt_index_inr_inr_inr_inl ≤ 2 ^ P.T := by
  macro_name h; ad_mul_vec_mem_iff h

end entropy_decomposition_determinant.circuit_complexity_encoding.Choice
