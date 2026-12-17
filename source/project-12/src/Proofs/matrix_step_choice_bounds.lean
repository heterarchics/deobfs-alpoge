module

public import Proofs.choice_admissibility

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.Choice
open cone_bound_implication_chain sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)

variable {k : natural_params_struct} {scaled_product_le_c_m_sq_c_le_one : extended_params_struct} {P : large_params_struct} {g : guide_parameters} (h : Choice k scaled_product_le_c_m_sq_c_le_one P g)
include h

theorem choice_bound_n1_with_T_plus_nu : le_pow_two P.n₁ (g.Γ + g.p + P.T + g.ν) := by
  unfold large_params_struct.n₁
  h_macro h
  ad_iterate_step_membership h
theorem choice_bound_n1_without_nu : ge_pow_two P.n₁ (g.Γ + g.p + P.T) := by
  have : ge_pow_two (0 + 3) 0 := .divisibility_base_case (by omega)
  unfold large_params_struct.n₁
  h_macro h
  macro_name_2 h
theorem choice_bound_y2k_with_nu : le_pow_two (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1) + 60 * g.ν) := by
  unfold large_params_struct.y₂
  h_macro h
  ad_iterate_step_membership h
theorem choice_bound_y2k_without_nu : ge_pow_two (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1)) := by
  have : ge_pow_two (k.a * P.I₁ + 2) 0 := .divisibility_base_case (by omega)
  have : ge_pow_two P.q₁ 0 := .divisibility_base_case (by eval_at_s_eq_eval_at_t_plus_offset h)
  have := ge_pow_two.log_cubed_bound (2 ^ (P.l + 1))
  unfold large_params_struct.y₂
  h_macro h
  macro_name_2 h
theorem choice_bound_k_with_nu : le_pow_two (P.y_two_alt k) (g.A₁ + g.Γ + (P.l + 1) + 10 * g.ν) := by
  unfold large_params_struct.y_two_alt
  h_macro h
  ad_iterate_step_membership h

theorem choice_bound_n2k : le_pow_two (P.n₂ k) (g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  have := h.choice_bound_y2k_with_nu
  unfold large_params_struct.n₂
  h_macro h
  ad_iterate_step_membership h
theorem choice_bound_n2k_alt : ge_pow_two (P.n₂ k) (g.A₁ + g.Γ + (P.l + 1) + P.T₂) := by
  have := h.choice_bound_y2k_without_nu
  have : ge_pow_two (P.α k + 3) 0 := .divisibility_base_case (by omega)
  unfold large_params_struct.n₂
  macro_name_2 h
theorem choice_bound_k_choice_cardinality_bounds_2 : le_pow_two (P.scaled_n2_term k) (g.A₂ + g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  have := h.choice_bound_n2k
  unfold large_params_struct.scaled_n2_term
  ad_iterate_step_membership h
theorem choice_bound_k_choice_cardinality_bounds_3 : le_pow_two (P.complex_bound_term k) (g.A₂ + P.I₂ + g.α₀ + P.l₂) := by
  unfold large_params_struct.complex_bound_term
  h_macro h
  ad_iterate_step_membership h
theorem choice_bound_q2k : le_pow_two (P.q₂ k) (g.A₂ + P.I₂ + g.ν) := by
  unfold large_params_struct.q₂
  h_macro h
  ad_iterate_step_membership h
theorem choice_bound_k_choice_cardinality_bounds_4 : le_pow_two (P.scaled_card_term k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 4 * g.ν) := by
  have := h.choice_bound_card_combined_type_k_adjoin_fixed_vector
  unfold large_params_struct.scaled_card_term
  ad_iterate_step_membership h
theorem choice_bound_k_choice_cardinality_bounds_5 : le_pow_two (P.sum_problem_instance_parameters k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 5 * g.ν) := by
  have := h.choice_bound_k_choice_cardinality_bounds_4
  have := h.choice_bound_k_choice_cardinality_bounds_2
  unfold large_params_struct.sum_problem_instance_parameters
  ad_iterate_step_membership h
omit h in
theorem strictly_upper_triangular_weight_bound : ge_pow_two (P.sum_problem_instance_parameters k) (P.l + 1) := by
  unfold large_params_struct.sum_problem_instance_parameters large_params_struct.scaled_card_term
  exact strictly_upper_triangular_weight_bound_combined_type.weight_dominate ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (Nat.le_add_left ..))
theorem adjoin_fixed_vector_lifted_sum_bound : le_pow_two (log_cubed_bound (P.sum_problem_instance_parameters k)) (3 * g.ν) := h.choice_bound_k_choice_cardinality_bounds_5.log_cubed_bound (h.small (by eval_at_s_eq_eval_at_t_plus_offset h))
theorem adjoin_fixed_vector_weight_false_bound : le_pow_two (P.S_bound k false) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.ζ + 12 * g.ν) := by
  have := h.choice_bound_q2k; have := h.choice_bound_k_choice_cardinality_bounds_2; have := h.choice_bound_card_combined_type_l2_adjoin_fixed_vector; have := h.choice_bound_k_choice_cardinality_bounds_4
  simp only [large_params_struct.S_bound, large_params_struct.idx_2, Bool.cond_false]
  h_macro h
  ad_iterate_step_membership h
theorem adjoin_fixed_vector_weight_true_bound : le_pow_two (P.S_bound k true) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.A₂ + P.I₂ + g.ζ + 12 * g.ν) := by
  have := h.choice_bound_q2k; have := h.choice_bound_k_choice_cardinality_bounds_2; have := h.choice_bound_card_combined_type_l2_adjoin_fixed_vector; have := h.choice_bound_k_choice_cardinality_bounds_4
  simp only [large_params_struct.S_bound, large_params_struct.idx_2, Bool.cond_true]
  h_macro h
  ad_iterate_step_membership h
theorem choice_bound_linear_combination : le_pow_two P.linear_combination_problem_instance_parameters (g.w₀ + 2 * g.A₁ + 2 * (P.l + 1) + P.I₂ + 2 * g.ζ + 1) := by
  unfold large_params_struct.linear_combination_problem_instance_parameters
  h_macro h
  ad_iterate_step_membership h
theorem choice_bound_transition_matrix_entry_k : le_pow_two (P.product_cardinality_term k) (g.Ω + g.ζ + 3 * g.ν) := by
  have := h.eq_pow_two_bound_card_W_x_T_l; have := h.choice_bound_card_sigma_pair_k_adjoin_fixed_vector
  unfold large_params_struct.product_cardinality_term
  ad_iterate_step_membership h

macro "macro_name " h:ident : tactic => `(tactic|
  (h_macro $h
   have := Choice.choice_bound_card_sigma_pair_k_adjoin_fixed_vector $h; have := Choice.choice_bound_card_minimal_regular_k_adjoin_fixed_vector $h; have := Choice.choice_bound_card_combined_type_k_adjoin_fixed_vector $h; have := Choice.choice_bound_card_combined_type_l2_adjoin_fixed_vector $h
   have := Choice.eq_pow_two_bound_card_W_x_T_l $h; have := Choice.choice_bound_n1_with_T_plus_nu $h; have := Choice.choice_bound_n1_without_nu $h; have := Choice.choice_bound_y2k_with_nu $h
   have := Choice.choice_bound_y2k_without_nu $h; have := Choice.choice_bound_k_with_nu $h; have := Choice.choice_bound_n2k $h; have := Choice.choice_bound_n2k_alt $h
   have := Choice.choice_bound_k_choice_cardinality_bounds_2 $h; have := Choice.choice_bound_k_choice_cardinality_bounds_3 $h; have := Choice.choice_bound_q2k $h; have := Choice.choice_bound_k_choice_cardinality_bounds_4 $h
   have := Choice.choice_bound_k_choice_cardinality_bounds_5 $h; have := Choice.choice_bound_linear_combination $h; have := Choice.choice_bound_transition_matrix_entry_k $h))

theorem choice_bound_p2_k_s_component : le_pow_two (P.p₂ k).s (g.Ω + 3 * g.ζ) := by
  have := h.adjoin_fixed_vector_weight_false_bound; have := h.adjoin_fixed_vector_weight_true_bound
  simp only [large_params_struct.p₂]
  macro_name h
  ad_iterate_step_membership h
theorem choice_bound_p2_k_alpha_component : le_pow_two (P.p₂ k).α (g.w₀ + 8 * g.τ) := by
  simp only [large_params_struct.p₂]
  macro_name h
  ad_iterate_step_membership h
theorem choice_bound_p2_k_S_component : le_pow_two (P.p₂ k).S (g.Ω + 3 * g.ζ) := by
  simp only [large_params_struct.p₂]
  macro_name h
  ad_iterate_step_membership h
theorem choice_bound_pre_k_cm_component : le_pow_two (P.pre k).cm (g.Ω + 4 * g.ζ) := by
  change le_pow_two (0 + (0 + P.linear_combination_problem_instance_parameters * P.ceil_t_pow)) _
  macro_name h
  ad_iterate_step_membership h
theorem choice_bound_pre_k_s_component : le_pow_two (P.pre k).s (g.Ω + 4 * g.ζ) := by
  have := h.choice_bound_p2_k_s_component
  change le_pow_two (P.product_cardinality_term k + ((P.p₂ k).s + 10 * (P.linear_combination_problem_instance_parameters * P.ceil_t_pow + 1))) _
  macro_name h
  ad_iterate_step_membership h
theorem choice_bound_pre_k_alpha_component : le_pow_two (P.pre k).α (g.w₀ + 9 * g.τ) := by
  have := h.choice_bound_p2_k_alpha_component
  change le_pow_two (0 + ((P.p₂ k).α + 0)) _
  ad_iterate_step_membership h
theorem adjoin_fixed_vector_bound_on_pre_k_S : le_pow_two (P.pre k).S (g.Ω + 4 * g.ζ) := by
  have := h.choice_bound_p2_k_S_component
  change le_pow_two (P.product_cardinality_term k + ((P.p₂ k).S + (P.linear_combination_problem_instance_parameters * P.ceil_t_pow + 1))) _
  macro_name h
  ad_iterate_step_membership h

theorem adjoin_fixed_vector_bound_on_p_k : le_pow_two (P.p k scaled_product_le_c_m_sq_c_le_one).pair_sup (g.ζ + g.ν) := by
  change le_pow_two (3 * P.Schanuel_constants + 0 + (3 * P.Schanuel_constants + 0 + P.lam) + 0) _
  h_macro h
  ad_iterate_step_membership h
theorem adjoin_fixed_vector_bound_on_p_k_cm : le_pow_two (P.p k scaled_product_le_c_m_sq_c_le_one).cm (g.Ω + 8 * g.ζ + 2 * g.ν) := by
  have := h.adjoin_fixed_vector_bound_on_pre_k_S; have := h.choice_bound_pre_k_cm_component; have := h.adjoin_fixed_vector_lifted_sum_bound
  change le_pow_two (scaled_product_le_c_m_sq_c_le_one.C₂ * scaled_product_le_c_m_sq_c_le_one.K * P.Schanuel_constants * P.v * log_cubed_bound (2 ^ (P.l + 1)) + 0 + (scaled_product_le_c_m_sq_c_le_one.C₂ * scaled_product_le_c_m_sq_c_le_one.K * P.Schanuel_constants * P.v * log_cubed_bound (P.sum_problem_instance_parameters k) + 0 +
    P.z ^ 2 * P.lam * scaled_product_le_c_m_sq_c_le_one.K * P.v) + ((P.pre k).S + (P.pre k).cm)) _
  h_macro h
  ad_iterate_step_membership h
theorem adjoin_fixed_vector_bound_on_p_k_s : le_pow_two (P.p k scaled_product_le_c_m_sq_c_le_one).s (g.Ω + 156 * g.ζ + 2 * g.ν) := by
  have := h.adjoin_fixed_vector_bound_on_pre_k_S; have := h.choice_bound_pre_k_s_component; have := h.adjoin_fixed_vector_lifted_sum_bound
  change le_pow_two (scaled_product_le_c_m_sq_c_le_one.C₂ * scaled_product_le_c_m_sq_c_le_one.K * P.Schanuel_constants * P.v * log_cubed_bound (2 ^ (P.l + 1)) + 0 + (scaled_product_le_c_m_sq_c_le_one.C₂ * scaled_product_le_c_m_sq_c_le_one.K * P.Schanuel_constants * P.v * log_cubed_bound (P.sum_problem_instance_parameters k) + 0 +
    P.z ^ 2 * P.lam * scaled_product_le_c_m_sq_c_le_one.K * P.v * (P.kt + 1) ^ 2) + ((P.pre k).s + (P.pre k).S)) _
  h_macro h
  ad_iterate_step_membership h
theorem choice_alpha_bound : le_pow_two (P.p k scaled_product_le_c_m_sq_c_le_one).α (g.p + 12 * g.τ) := by
  have := h.choice_bound_pre_k_alpha_component
  have : le_pow_two (P.v / 2 ^ (P.l + 1)) (g.p + 5 * g.ζ) := (h.power_2.v.up.log_level_div (.log_level_pow_two _)).mono (by eval_at_s_eq_eval_at_t_plus_offset h)
  have : le_pow_two (P.v / P.sum_problem_instance_parameters k) (g.p + 5 * g.ζ) := (h.power_2.v.up.log_level_div strictly_upper_triangular_weight_bound).mono (by eval_at_s_eq_eval_at_t_plus_offset h)
  change le_pow_two (0 + P.v / 2 ^ (P.l + 1) * (P.T + P.T + P.T) ^ 11 + (0 + P.v / P.sum_problem_instance_parameters k * (P.T + P.T + P.T) ^ 11 + 0) +
    (P.pre k).α) _
  h_macro h
  ad_iterate_step_membership h
theorem choice_S_bound : le_pow_two (P.p k scaled_product_le_c_m_sq_c_le_one).S (g.Ω + 9 * g.ζ) := by
  change le_pow_two (scaled_product_le_c_m_sq_c_le_one.C₂ * P.Schanuel_constants * P.v + 0 + (scaled_product_le_c_m_sq_c_le_one.C₂ * P.Schanuel_constants * P.v + 0 + P.z ^ 2 * P.lam * P.v) + 0) _
  h_macro h
  ad_iterate_step_membership h

theorem choice_bound_choice_cardinality_bounds_2 : le_pow_two (P.total_index_bound k) (10 * g.ζ + 3 * g.ν) := by
  unfold large_params_struct.total_index_bound large_params_struct.i₁ large_params_struct.k₁
  h_macro h
  ad_iterate_step_membership h
theorem choice_r_bound : le_pow_two (P.r k scaled_product_le_c_m_sq_c_le_one) (12 * g.ζ) := by
  have := h.choice_bound_choice_cardinality_bounds_2; have := h.adjoin_fixed_vector_bound_on_p_k
  unfold large_params_struct.r
  h_macro h
  ad_iterate_step_membership h

end entropy_decomposition_determinant.circuit_complexity_encoding.Choice
