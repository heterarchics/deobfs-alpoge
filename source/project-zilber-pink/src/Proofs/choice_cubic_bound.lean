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

theorem i_two_ge_one : 1 ≤ P.I₂ := by
  nonneg_pairing_implies_vh h
theorem inv_gamma_mul_eq_one : P.α k + 3 ≤ 2 ^ P.I₂ := by
  h_macro h; ad_mul_vec_mem_iff h
theorem iterate_three_eq_compose : 1 ≤ P.coeffs_in_valuation_ring := by
  exact (Choice.nat_poly_bound_growth_bound_predicates h).coeffs_in_valuation_ring.lo.to_nat_primrec
theorem iterate_four_eq_compose : k.K * P.coeffs_in_valuation_ring ≤ P.eq_pow_two_3 := by
  h_macro h; ad_mul_vec_mem_iff h
theorem choice_cubic_bound : k.n₀ * (P.coeffs_in_valuation_ring + P.eq_pow_two_3) ^ 3 ≤ P.upper_triangular_forces_zero_column := by
  h_macro h; ad_mul_vec_mem_iff h
theorem iterate_six_unfold : P.upper_triangular_forces_zero_column ∣ 2 ^ P.l₂ := by
  rw [(Choice.nat_poly_bound_growth_bound_predicates h).upper_triangular_forces_zero_column]; exact Nat.pow_dvd_pow 2 (by nonneg_pairing_implies_vh h)
theorem k_times_bounded_by_power_of_two : k.K * P.upper_triangular_forces_zero_column ≤ 2 ^ P.l₂ := by
  h_macro h; ad_mul_vec_mem_iff h
theorem choice_triple_product_bound_choice_cardinality_bounds_3 : k.K * (P.coeffs_in_valuation_ring + P.eq_pow_two_3) * P.upper_triangular_forces_zero_column ≤ P.D₁ := by
  h_macro h; ad_mul_vec_mem_iff h
theorem gamma_two_lower_bound_one : 1 ≤ P.γ₂ := by
  exact (Choice.nat_poly_bound_growth_bound_predicates h).γ₂.lo.to_nat_primrec
theorem gamma2_upper_bound_by_two_pow_I2 : P.γ₂ ≤ 2 ^ P.I₂ := by
  exact (Choice.nat_poly_bound_growth_bound_predicates h).γ₂.up
theorem choice_complex_inequality : 6561 + 2 * (k.e * P.I₁) * (4 * 4 ^ P.α k) + k.a * P.I₂ < 2 ^ P.weight_eq := by
  rw [(Choice.lin h).weight_eq]; h_macro h; ad_mul_vec_mem_iff h
theorem y2_lower_bound_by_one : 1 ≤ P.y₂ k := by
  exact (Choice.choice_y2k_bound_without_nu h).to_nat_primrec
theorem card_combined_type_le_y2 : card (P.combined_type_problem_instance_parameters_2 k) ≤ P.y₂ k := by
  macro_name h; ad_mul_vec_mem_iff h
theorem choice_y2_power_bound : (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ (k.a * P.I₂) ≤ 2 ^ P.T₂ := by
  macro_name h; ad_mul_vec_mem_iff h
theorem choice_sigma3_bound : 2 ^ (k.a * P.I₂) * P.σ₃ ≤ P.n₂ k := by
  macro_name h; ad_mul_vec_mem_iff h
theorem choice_combined_upper_bound : P.c₂ + P.W₀ * 2 ^ P.T * P.scaled_n2_term k * (4 * (k.K * 2 ^ P.l₂ * theta_log_map (2 ^ P.l₂)) + 3) + P.s ≤ P.eq_pow_two_2 := by
  macro_name h; ad_mul_vec_mem_iff h
theorem choice_structural_property : (make_partition_params k.K P.coeffs_in_valuation_ring P.eq_pow_two_3 P.l₂).parameter_constraints_modular_lift_approximations P.eq_pow_two_2 (P.W₀ * 2 ^ P.T * P.scaled_n2_term k) P.σ₂ := by
  have hK := (Choice.K h); macro_name h
  have hC : covering_condition_weight_decomposition_proximity (P.coeffs_in_valuation_ring * 2 ^ P.l₂ / k.K) (3 * g.A₂ + 2 * P.I₂ + 3 * g.ζ + P.l₂ - g.ν) :=
    covering_condition_weight_decomposition_proximity.bounded_div_instance (covering_condition_weight_decomposition_proximity.mul (eq_pow_two.lo ‹_›) (covering_condition_weight_decomposition_proximity.is_pow_two_of_pow _)) ‹p_adic_field_data k.K g.ν› (by omega) (by clear * - h; nonneg_pairing_implies_vh h)
  have hC' : covering_condition_weight_decomposition_proximity (P.eq_pow_two_3 * 2 ^ P.l₂ / k.K) (6 * g.A₂ + 4 * P.I₂ + 5 * g.ζ + P.l₂ - g.ν) :=
    covering_condition_weight_decomposition_proximity.bounded_div_instance (covering_condition_weight_decomposition_proximity.mul (eq_pow_two.lo ‹_›) (covering_condition_weight_decomposition_proximity.is_pow_two_of_pow _)) ‹p_adic_field_data k.K g.ν› (by omega) (by clear * - h; nonneg_pairing_implies_vh h)
  dsimp only [parameter_tuple_circuit_complexity_encoding.parameter_constraints_modular_lift_approximations, make_partition_params]
  exact ⟨by ad_mul_vec_mem_iff h, by ad_mul_vec_mem_iff h⟩
theorem choice_final_inequality :
    2 * (k.a * (P.I₂ + 2) * P.n₂ k + P.γ₂ * (card (P.combined_type_problem_instance_parameters_2 k) * 2 ^ P.T₂)) ≤ P.eq_pow_two_6 * (2 ^ (k.a * P.I₂ + 1) * P.γ₂) := by
  macro_name h; ad_mul_vec_mem_iff h
theorem bound_on_scaled_n2 : 16 * k.a * 2 ^ (k.a * P.I₂) * P.n₂ k ≤ P.eq_pow_two_5 * 2 ^ (k.a * P.I₂ + 1) := by
  macro_name h; ad_mul_vec_mem_iff h
theorem bound_sum_below_lambda : ∀ b, 2 * (P.idx_2 b * (2 ^ (k.a * P.I₂ + 1) + card (P.combined_type_problem_instance_parameters_3 k)) + P.scaled_card_term k + 1) ≤ 2 ^ P.Λ := by
  macro_name h; intro b; cases b <;> simp only [automorphic_data_axioms.idx_2, cond] <;> ad_mul_vec_mem_iff h
theorem scaled_n2_term_below_lambda : P.scaled_n2_term k < 2 ^ P.Λ := by
  macro_name h; ad_mul_vec_mem_iff h
theorem q2_le_lambda_exponential_bound : P.q₂ k ≤ 2 ^ P.Λ := by
  macro_name h; ad_mul_vec_mem_iff h
theorem sigma2_sigma3_bound : 2 * (k.e * P.I₂) * P.σ₂ ≤ P.σ₃ * (P.analytic_continuation_data * 2 ^ P.T) := by
  macro_name h; ad_mul_vec_mem_iff h
theorem polynomial_T_bound_x2 : (P.W₀ + P.analytic_continuation_data + 1) * P.T ^ 5 ≤ P.x₂ := by
  macro_name h; ad_mul_vec_mem_iff h
theorem x2_le_T_exponential_bound : P.x₂ ≤ 2 ^ P.T := by
  macro_name h; ad_mul_vec_mem_iff h
theorem W0_le_T : P.W₀ * P.scaled_n2_term k ≤ 2 ^ P.T := by
  macro_name h; ad_mul_vec_mem_iff h
theorem c_le_c2 : P.c + P.e2_matrix_product k * 2 ^ P.T ≤ P.c₂ := by
  macro_name h; ad_mul_vec_mem_iff h

theorem D1_lt_d : P.D₁ * P.complex_bound_term k + P.complex_bound_term k < 2 ^ P.d := by
  macro_name h; ad_mul_vec_mem_iff h
theorem two_pow_d_le_D : 2 ^ P.d ≤ P.D := by
  exact (Choice.nat_poly_bound_growth_bound_predicates h).D.lo
theorem option_indexed_height_bound : card (P.combined_type_problem_instance_parameters_3 k) + (P.total_index_bound k + 1) * (P.d + 1) + 3 ≤ P.ceil_t_pow := by
  macro_name h; have := Choice.choice_bound_choice_cardinality_bounds_3 h; ad_mul_vec_mem_iff h
theorem D4_vec_mul_injective : 2 * P.linear_combination_problem_instance_parameters ≤ P.W₃ * 2 ^ (2 * P.ceil_t_pow) := by
  macro_name h; have := Choice.choice_linear_combination_upper_bound h
  apply integral_lub_minimal (by mono_tactic) (by h_proximity_mono)
  clear * - h; have := (Choice.sc h).w₃; nonneg_pairing_implies_vh h
theorem complex_sum_bounded_by : P.c + (P.e2_matrix_product k + (P.p₂ k).S) * 2 ^ P.T + 2 * (P.linear_combination_problem_instance_parameters * P.ceil_t_pow + 1) * 2 ^ P.T + P.s ≤ P.eq_pow_two_2 := by
  macro_name h; have := Choice.choice_p2_S_le_pow_two h; ad_mul_vec_mem_iff h

end entropy_decomposition_determinant.circuit_complexity_encoding.Choice
