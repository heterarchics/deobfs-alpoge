module
public import Proofs.choice_cardinality_bounds
import Proofs.flat_subinterval_bounds

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.Choice
open cone_bound_implication_chain sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)

variable {k : natural_params_struct} {pair_four_eq_neg_2 : extended_params_struct} {P : automorphic_data_axioms} {g : guide_parameters} (h : Choice k pair_four_eq_neg_2 P g)
include h

theorem choice_n1_bound_with_nu : p_adic_field_data P.n₁ (g.Γ + g.p + P.T + g.ν) := by
  unfold automorphic_data_axioms.n₁; h_macro h; ad_iterate_step_membership h
theorem choice_n1_bound_without_nu : covering_condition_weight_decomposition_proximity P.n₁ (g.Γ + g.p + P.T) := by
  unfold automorphic_data_axioms.n₁; h_macro h
  have : covering_condition_weight_decomposition_proximity (0 + 3) 0 := covering_condition_weight_decomposition_proximity.is_pow_two_of_one_le (by omega)
  macro_name_2 h
theorem choice_y2k_bound_with_nu : p_adic_field_data (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1) + 60 * g.ν) := by
  unfold automorphic_data_axioms.y₂; h_macro h; ad_iterate_step_membership h
theorem choice_y2k_bound_without_nu : covering_condition_weight_decomposition_proximity (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1)) := by
  unfold automorphic_data_axioms.y₂; h_macro h
  have := covering_condition_weight_decomposition_proximity.theta_log_map (2 ^ (P.l + 1))
  have : covering_condition_weight_decomposition_proximity (k.a * P.I₁ + 2) 0 := covering_condition_weight_decomposition_proximity.is_pow_two_of_one_le (by omega)
  have : covering_condition_weight_decomposition_proximity P.q₁ 0 := covering_condition_weight_decomposition_proximity.is_pow_two_of_one_le (by have := h.lin.q₁; have := h.sc.sz_and_ratio_bounds; omega)
  macro_name_2 h
theorem choice_k_bound_with_nu : p_adic_field_data (P.y_two_alt k) (g.A₁ + g.Γ + (P.l + 1) + 10 * g.ν) := by
  unfold automorphic_data_axioms.y_two_alt; h_macro h; ad_iterate_step_membership h

theorem choice_n2k_bound : p_adic_field_data (P.n₂ k) (g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  unfold automorphic_data_axioms.n₂; h_macro h; have := choice_y2k_bound_with_nu h; ad_iterate_step_membership h
theorem choice_n2k_bound_without_T2 : covering_condition_weight_decomposition_proximity (P.n₂ k) (g.A₁ + g.Γ + (P.l + 1) + P.T₂) := by
  unfold automorphic_data_axioms.n₂; h_macro h
  have := choice_y2k_bound_without_nu h
  have : covering_condition_weight_decomposition_proximity (P.α k + 3) 0 := covering_condition_weight_decomposition_proximity.is_pow_two_of_one_le (by omega)
  macro_name_2 h
theorem choice_k_bound_choice_cardinality_bounds_2 : p_adic_field_data (P.scaled_n2_term k) (g.A₂ + g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  unfold automorphic_data_axioms.scaled_n2_term; h_macro h; have := choice_n2k_bound h; ad_iterate_step_membership h
theorem choice_k_bound_choice_cardinality_bounds_3 : p_adic_field_data (P.complex_bound_term k) (g.A₂ + P.I₂ + g.α₀ + P.l₂) := by
  unfold automorphic_data_axioms.complex_bound_term; h_macro h; ad_iterate_step_membership h
theorem choice_q2_le_pow_two_bound : p_adic_field_data (P.q₂ k) (g.A₂ + P.I₂ + g.ν) := by
  unfold automorphic_data_axioms.q₂; h_macro h; ad_iterate_step_membership h
theorem choice_scaled_card_term_le_pow_two_bound : p_adic_field_data (P.scaled_card_term k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 4 * g.ν) := by
  unfold automorphic_data_axioms.scaled_card_term; h_macro h; have := choice_bound_card_choice_cardinality_bounds_4 h; ad_iterate_step_membership h
theorem choice_sum_upper_bound : p_adic_field_data (P.sum_problem_instance_parameters k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 5 * g.ν) := by
  unfold automorphic_data_axioms.sum_problem_instance_parameters; h_macro h; have := choice_scaled_card_term_le_pow_two_bound h; have := choice_k_bound_choice_cardinality_bounds_2 h; ad_iterate_step_membership h
omit h in
theorem choice_sum_lower_bound : covering_condition_weight_decomposition_proximity (P.sum_problem_instance_parameters k) (P.l + 1) := by
  unfold automorphic_data_axioms.sum_problem_instance_parameters automorphic_data_axioms.scaled_card_term
  exact covering_condition_weight_decomposition_proximity.Le_antitone (covering_condition_weight_decomposition_proximity.Le_antitone card_choice_cardinality_bounds (Nat.le_mul_of_pos_left _ (by positivity))) (Nat.le_add_left _ _)
theorem choice_log_cubed_bound_upper : p_adic_field_data (theta_log_map (P.sum_problem_instance_parameters k)) (3 * g.ν) := by
  exact p_adic_field_data.theta_log_map (choice_sum_upper_bound h) (small h (by nonneg_pairing_implies_vh h))
theorem choice_normalized_limit_false_upper_bound : p_adic_field_data (P.weight_function_sieve_bilinear_intersection_axioms k false) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.ζ + 12 * g.ν) := by
  simp only [automorphic_data_axioms.weight_function_sieve_bilinear_intersection_axioms, automorphic_data_axioms.idx_2, cond]; h_macro h
  have := choice_q2_le_pow_two_bound h; have := choice_k_bound_choice_cardinality_bounds_2 h; have := choice_bound_card_choice_cardinality_bounds_5 h; have := choice_scaled_card_term_le_pow_two_bound h
  ad_iterate_step_membership h
theorem choice_normalized_limit_true_upper_bound : p_adic_field_data (P.weight_function_sieve_bilinear_intersection_axioms k true) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.A₂ + P.I₂ + g.ζ + 12 * g.ν) := by
  simp only [automorphic_data_axioms.weight_function_sieve_bilinear_intersection_axioms, automorphic_data_axioms.idx_2, cond]; h_macro h
  have := choice_q2_le_pow_two_bound h; have := choice_k_bound_choice_cardinality_bounds_2 h; have := choice_bound_card_choice_cardinality_bounds_5 h; have := choice_scaled_card_term_le_pow_two_bound h
  ad_iterate_step_membership h
theorem choice_linear_combination_upper_bound : p_adic_field_data P.linear_combination_problem_instance_parameters (g.w₀ + 2 * g.A₁ + 2 * (P.l + 1) + P.I₂ + 2 * g.ζ + 1) := by
  unfold automorphic_data_axioms.linear_combination_problem_instance_parameters; h_macro h; ad_iterate_step_membership h
theorem choice_product_cardinality_upper_bound : p_adic_field_data (P.e2_matrix_product k) (g.Ω + g.ζ + 3 * g.ν) := by
  unfold automorphic_data_axioms.e2_matrix_product; h_macro h; have := bound_card h; have := choice_bound_card_choice_cardinality_bounds_2 h; ad_iterate_step_membership h

macro "macro_name " h:ident : tactic => `(tactic|
  (h_macro $h
   have := Choice.choice_bound_card_choice_cardinality_bounds_2 $h; have := Choice.choice_bound_card_choice_cardinality_bounds_3 $h; have := Choice.choice_bound_card_choice_cardinality_bounds_4 $h; have := Choice.choice_bound_card_choice_cardinality_bounds_5 $h
   have := Choice.bound_card $h; have := Choice.choice_n1_bound_with_nu $h; have := Choice.choice_n1_bound_without_nu $h; have := Choice.choice_y2k_bound_with_nu $h
   have := Choice.choice_y2k_bound_without_nu $h; have := Choice.choice_k_bound_with_nu $h; have := Choice.choice_n2k_bound $h; have := Choice.choice_n2k_bound_without_T2 $h
   have := Choice.choice_k_bound_choice_cardinality_bounds_2 $h; have := Choice.choice_k_bound_choice_cardinality_bounds_3 $h; have := Choice.choice_q2_le_pow_two_bound $h; have := Choice.choice_scaled_card_term_le_pow_two_bound $h
   have := Choice.choice_sum_upper_bound $h; have := Choice.choice_linear_combination_upper_bound $h; have := Choice.choice_product_cardinality_upper_bound $h))

theorem choice_p2_s_upper_bound : p_adic_field_data (P.p₂ k).s (g.Ω + 3 * g.ζ) := by
  simp only [automorphic_data_axioms.p₂]; macro_name h; have := choice_normalized_limit_false_upper_bound h; have := choice_normalized_limit_true_upper_bound h; ad_iterate_step_membership h
theorem choice_p2_alpha_le_pow_two : p_adic_field_data (P.p₂ k).α (g.w₀ + 8 * g.τ) := by
  simp only [automorphic_data_axioms.p₂]; macro_name h; ad_iterate_step_membership h
theorem choice_p2_S_le_pow_two : p_adic_field_data (P.p₂ k).S (g.Ω + 3 * g.ζ) := by
  simp only [automorphic_data_axioms.p₂]; macro_name h; ad_iterate_step_membership h
theorem choice_pre_cm_le_pow_two : p_adic_field_data (P.pre k).cm (g.Ω + 4 * g.ζ) := by
  simp only [automorphic_data_axioms.pre, automorphic_data_axioms.p₁, automorphic_data_axioms.p₂, automorphic_data_axioms.p₃, iterative_descent_bounds.cm_add]; macro_name h; ad_iterate_step_membership h
theorem choice_pre_s_le_pow_two : p_adic_field_data (P.pre k).s (g.Ω + 4 * g.ζ) := by
  simp only [automorphic_data_axioms.pre, automorphic_data_axioms.p₁, automorphic_data_axioms.p₃, iterative_descent_bounds.s_add]; macro_name h; have := choice_p2_s_upper_bound h; ad_iterate_step_membership h
theorem choice_pre_alpha_le_pow_two : p_adic_field_data (P.pre k).α (g.w₀ + 9 * g.τ) := by
  simp only [automorphic_data_axioms.pre, automorphic_data_axioms.p₁, automorphic_data_axioms.p₃, iterative_descent_bounds.alpha_add]; macro_name h; have := choice_p2_alpha_le_pow_two h; ad_iterate_step_membership h
theorem choice_pre_S_le_pow_two : p_adic_field_data (P.pre k).S (g.Ω + 4 * g.ζ) := by
  simp only [automorphic_data_axioms.pre, automorphic_data_axioms.p₁, automorphic_data_axioms.p₃, iterative_descent_bounds.capital_S_add]; macro_name h; have := choice_p2_S_le_pow_two h; ad_iterate_step_membership h

theorem choice_bound_zeta_nu : p_adic_field_data (P.p k pair_four_eq_neg_2).term_soudpy (g.ζ + g.ν) := by
  simp only [automorphic_data_axioms.p, automorphic_data_axioms.pair_set_bounded_dependence_structure, automorphic_data_axioms.weighted_assignment_eval, automorphic_data_axioms.tuple_x, bound_tuple_constructor, iterative_descent_bounds.add_2_x]; macro_name h; ad_iterate_step_membership h
theorem choice_bound_cm_component : p_adic_field_data (P.p k pair_four_eq_neg_2).cm (g.Ω + 8 * g.ζ + 2 * g.ν) := by
  simp only [automorphic_data_axioms.p, automorphic_data_axioms.pair_set_bounded_dependence_structure, automorphic_data_axioms.weighted_assignment_eval, automorphic_data_axioms.tuple_x, bound_tuple_constructor, iterative_descent_bounds.cm_add]; macro_name h
  have := choice_pre_S_le_pow_two h; have := choice_pre_cm_le_pow_two h; have := choice_log_cubed_bound_upper h
  ad_iterate_step_membership h
theorem choice_bound_s_component : p_adic_field_data (P.p k pair_four_eq_neg_2).s (g.Ω + 156 * g.ζ + 2 * g.ν) := by
  simp only [automorphic_data_axioms.p, automorphic_data_axioms.pair_set_bounded_dependence_structure, automorphic_data_axioms.weighted_assignment_eval, automorphic_data_axioms.tuple_x, bound_tuple_constructor, iterative_descent_bounds.s_add]; macro_name h
  have := choice_pre_S_le_pow_two h; have := choice_pre_s_le_pow_two h; have := choice_log_cubed_bound_upper h
  ad_iterate_step_membership h
theorem choice_bound_alpha_component : p_adic_field_data (P.p k pair_four_eq_neg_2).α (g.p + 12 * g.τ) := by
  have a₁ : p_adic_field_data (P.v / 2 ^ (P.l + 1)) (g.p + 5 * g.ζ) :=
    (h.nat_poly_bound_growth_bound_predicates.v.up.bounded_div_instance (covering_condition_weight_decomposition_proximity.is_pow_two_of_pow _)).mono (by nonneg_pairing_implies_vh h)
  have a₂ : p_adic_field_data (P.v / P.sum_problem_instance_parameters k) (g.p + 5 * g.ζ) := (h.nat_poly_bound_growth_bound_predicates.v.up.bounded_div_instance choice_sum_lower_bound).mono (by nonneg_pairing_implies_vh h)
  simp only [automorphic_data_axioms.p, automorphic_data_axioms.pair_set_bounded_dependence_structure, automorphic_data_axioms.weighted_assignment_eval, automorphic_data_axioms.tuple_x, bound_tuple_constructor, iterative_descent_bounds.alpha_add]; macro_name h
  have := choice_pre_alpha_le_pow_two h
  ad_iterate_step_membership h
theorem choice_bound_S_component : p_adic_field_data (P.p k pair_four_eq_neg_2).S (g.Ω + 9 * g.ζ) := by
  simp only [automorphic_data_axioms.p, automorphic_data_axioms.pair_set_bounded_dependence_structure, automorphic_data_axioms.weighted_assignment_eval, automorphic_data_axioms.tuple_x, bound_tuple_constructor, iterative_descent_bounds.capital_S_add]; macro_name h; ad_iterate_step_membership h

theorem choice_bound_choice_cardinality_bounds_3 : p_adic_field_data (P.total_index_bound k) (10 * g.ζ + 3 * g.ν) := by
  unfold automorphic_data_axioms.total_index_bound automorphic_data_axioms.i₁ automorphic_data_axioms.k₁; macro_name h; ad_iterate_step_membership h
theorem choice_bound_r_component : p_adic_field_data (P.r k pair_four_eq_neg_2) (12 * g.ζ) := by
  unfold automorphic_data_axioms.r; macro_name h; have := choice_bound_choice_cardinality_bounds_3 h; have := choice_bound_zeta_nu h; ad_iterate_step_membership h

end entropy_decomposition_determinant.circuit_complexity_encoding.Choice
