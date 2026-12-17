module

public import Proofs.matrix_step_choice_bounds

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.Choice
open cone_bound_implication_chain sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)

variable {k : natural_params_struct} {pair_four_eq_neg : extended_params_struct} {P : automorphic_data_axioms} {g : guide_parameters} (h : Choice k pair_four_eq_neg P g)
include h

theorem choice_I2_lower_bound : 1 ≤ P.I₂ := by eval_at_s_eq_eval_at_t_plus_offset h
theorem choice_alpha_exponential_bound : P.α k + 3 ≤ 2 ^ P.I₂ := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem choice_lower_bound : 1 ≤ P.index_type_d := h.power_sum_product_bound.index_type_d.lo.to_nat_primrec
theorem choice_K_times_bound_choice_cardinality_bounds_2 : k.K * P.index_type_d ≤ P.eq_pow_two_3 := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem choice_n0_cubic_bound : k.n₀ * (P.index_type_d + P.eq_pow_two_3) ^ 3 ≤ P.upper_triangular_forces_zero_column := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem choice_divides_power_of_two : P.upper_triangular_forces_zero_column ∣ 2 ^ P.l₂ := by
  rw [h.power_sum_product_bound.upper_triangular_forces_zero_column]
  exact pow_dvd_pow _ (by eval_at_s_eq_eval_at_t_plus_offset h)
theorem choice_K_times_bound_choice_cardinality_bounds_3 : k.K * P.upper_triangular_forces_zero_column ≤ 2 ^ P.l₂ := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem choice_triple_product_bound_choice_cardinality_bounds_2 : k.K * (P.index_type_d + P.eq_pow_two_3) * P.upper_triangular_forces_zero_column ≤ P.D₁ := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem gamma_two_lower_bound : 1 ≤ P.γ₂ := h.power_sum_product_bound.γ₂.lo.to_nat_primrec
theorem gamma_two_upper_bound : P.γ₂ ≤ 2 ^ P.I₂ := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem exponential_growth_bound_choice_cardinality_bounds : 6561 + 2 * (k.e * P.I₁) * (4 * 4 ^ P.α k) + k.a * P.I₂ < 2 ^ P.weight_eq := by
  rw [h.lin.weight_eq]
  macro_name h
  ad_mul_vec_mem_iff h
theorem y_two_lower_bound : 1 ≤ P.y₂ k := h.choice_bound_y2k_without_nu.to_nat_primrec
theorem cardinality_bounded_by_y_two : card (P.combined_type_problem_instance_parameters_2 k) ≤ P.y₂ k := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem alpha_y_two_exponential_bound : (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ (k.a * P.I₂) ≤ 2 ^ P.T₂ := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem sigma_three_exponential_bound : 2 ^ (k.a * P.I₂) * P.σ₃ ≤ P.n₂ k := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem composite_upper_bound : P.c₂ + P.W₀ * 2 ^ P.T * P.scaled_n2_term k * (4 * (k.K * 2 ^ P.l₂ * r_log_bound (2 ^ P.l₂)) + 3) + P.s ≤ P.eq_pow_two_2 := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem predicate_application : (make_partition_params k.K P.index_type_d P.eq_pow_two_3 P.l₂).tendsto_cubic_bound P.eq_pow_two_2 (P.W₀ * 2 ^ P.T * P.scaled_n2_term k) P.σ₂ := by
  have : ge_pow_two (P.index_type_d * 2 ^ P.l₂ / k.K) (3 * g.A₂ + 2 * P.I₂ + 3 * g.ζ + P.l₂ - g.ν) :=
    (h.power_sum_product_bound.index_type_d.lo.mul (.two_pow_le_T _)).map_div_2 h.choice_admissibility_holds.K h.K (by eval_at_s_eq_eval_at_t_plus_offset h)
  have : ge_pow_two (P.eq_pow_two_3 * 2 ^ P.l₂ / k.K) (6 * g.A₂ + 4 * P.I₂ + 5 * g.ζ + P.l₂ - g.ν) :=
    (h.power_sum_product_bound.eq_pow_two_3.lo.mul (.two_pow_le_T _)).map_div_2 h.choice_admissibility_holds.K h.K (by eval_at_s_eq_eval_at_t_plus_offset h)
  simp only [parameter_tuple_circuit_complexity_encoding.tendsto_cubic_bound, make_partition_params]
  macro_name h
  constructor <;> ad_mul_vec_mem_iff h
theorem n_two_gamma_two_inequality :
    2 * (k.a * (P.I₂ + 2) * P.n₂ k + P.γ₂ * (card (P.combined_type_problem_instance_parameters_2 k) * 2 ^ P.T₂)) ≤ P.eq_pow_two_6 * (2 ^ (k.a * P.I₂ + 1) * P.γ₂) := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem sixteen_a_exponential_bound : 16 * k.a * 2 ^ (k.a * P.I₂) * P.n₂ k ≤ P.eq_pow_two_5 * 2 ^ (k.a * P.I₂ + 1) := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem uniform_lambda_bound : ∀ b, 2 * (P.idx_2 b * (2 ^ (k.a * P.I₂ + 1) + card (P.combined_type_problem_instance_parameters_3 k)) + P.scaled_card_term k + 1) ≤ 2 ^ P.Λ := by
  macro_name h
  rintro (_ | _) <;> simp only [automorphic_data_axioms.idx_2, Bool.cond_false, Bool.cond_true] <;> ad_mul_vec_mem_iff h
theorem lambda_bound : P.scaled_n2_term k < 2 ^ P.Λ := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem q_two_lambda_bound : P.q₂ k ≤ 2 ^ P.Λ := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem sigma_two_sigma_three_bound : 2 * (k.e * P.I₂) * P.σ₂ ≤ P.σ₃ * (P.witness_structure_algebraic_independence_closure * 2 ^ P.T) := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem t_power_five_bound : (P.W₀ + P.witness_structure_algebraic_independence_closure + 1) * P.T ^ 5 ≤ P.x₂ := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem x2_le_two_pow_T : P.x₂ ≤ 2 ^ P.T := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem W0_times_le_two_pow_T : P.W₀ * P.scaled_n2_term k ≤ 2 ^ P.T := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem c_plus_times_two_pow_T_le_c2 : P.c + P.transition_matrix_entry k * 2 ^ P.T ≤ P.c₂ := by
  macro_name h
  ad_mul_vec_mem_iff h

theorem discr_abs_ge_one : P.D₁ * P.complex_bound_term k + P.complex_bound_term k < 2 ^ P.d := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem poly_g_nonvanishing : 2 ^ P.d ≤ P.D := h.power_sum_product_bound.D.lo
theorem card_plus_linear_le : card (P.combined_type_problem_instance_parameters_3 k) + (P.total_index_bound k + 1) * (P.d + 1) + 3 ≤ P.ceil_t_pow := by
  have := h.choice_bound_choice_cardinality_bounds_2
  macro_name h
  ad_mul_vec_mem_iff h
theorem two_le_W3_two_pow_2 : 2 * P.linear_combination_problem_instance_parameters ≤ P.W₃ * 2 ^ (2 * P.ceil_t_pow) := by
  have := h.sc.w₃
  exact le_of_log_le_log (le_pow_two.computable_binary_composition_computable_function_closure_5.mul h.choice_bound_linear_combination) (h.power_sum_product_bound.W₃.lo.mul (.two_pow_le_T _)) (by eval_at_s_eq_eval_at_t_plus_offset h)
theorem complex_sum_le : P.c + (P.transition_matrix_entry k + (P.p₂ k).S) * 2 ^ P.T + 2 * (P.linear_combination_problem_instance_parameters * P.ceil_t_pow + 1) * 2 ^ P.T + P.s ≤ P.eq_pow_two_2 := by
  have := h.choice_bound_p2_k_S_component
  macro_name h
  ad_mul_vec_mem_iff h

end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.Choice
