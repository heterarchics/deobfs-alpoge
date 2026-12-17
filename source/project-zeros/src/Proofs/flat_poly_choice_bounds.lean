module
public import Proofs.choice_cardinality_bounds
import Proofs.flat_subinterval_bounds

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.Choice
open cone_bound_implication_chain sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)

variable {k : natural_params_struct} {pair_four_eq_neg_2 : extended_params_struct} {P : large_params_struct} {g : guide_parameters} (h : Choice k pair_four_eq_neg_2 P g)
include h

theorem choice_n1_bound_with_nu : le_pow_two P.n₁ (g.Γ + g.p + P.T + g.ν) := by
  unfold large_params_struct.n₁; h_macro h; ad_iterate_step_membership h
theorem choice_n1_bound_without_nu : ge_pow_two P.n₁ (g.Γ + g.p + P.T) := by
  unfold large_params_struct.n₁; h_macro h
  have : ge_pow_two (0 + 3) 0 := ge_pow_two.is_pow_two_of_one_le (by omega)
  macro_name_2 h
theorem choice_y2k_bound_with_nu : le_pow_two (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1) + 60 * g.ν) := by
  unfold large_params_struct.y₂; h_macro h; ad_iterate_step_membership h
theorem choice_y2k_bound_without_nu : ge_pow_two (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1)) := by
  unfold large_params_struct.y₂; h_macro h
  have := ge_pow_two.is_pow_of_succ (2 ^ (P.l + 1))
  have : ge_pow_two (k.a * P.I₁ + 2) 0 := ge_pow_two.is_pow_two_of_one_le (by omega)
  have : ge_pow_two P.q₁ 0 := ge_pow_two.is_pow_two_of_one_le (by have := h.lin.q₁; have := h.sc.sieve_complexity_bounds; omega)
  macro_name_2 h
theorem choice_k_bound_with_nu : le_pow_two (P.y_two_alt k) (g.A₁ + g.Γ + (P.l + 1) + 10 * g.ν) := by
  unfold large_params_struct.y_two_alt; h_macro h; ad_iterate_step_membership h

theorem choice_n2k_bound : le_pow_two (P.n₂ k) (g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  unfold large_params_struct.n₂; h_macro h; have := choice_y2k_bound_with_nu h; ad_iterate_step_membership h
theorem choice_n2k_bound_without_T2 : ge_pow_two (P.n₂ k) (g.A₁ + g.Γ + (P.l + 1) + P.T₂) := by
  unfold large_params_struct.n₂; h_macro h
  have := choice_y2k_bound_without_nu h
  have : ge_pow_two (P.α k + 3) 0 := ge_pow_two.is_pow_two_of_one_le (by omega)
  macro_name_2 h
theorem choice_k_bound_choice_cardinality_bounds_2 : le_pow_two (P.scaled_n2_term k) (g.A₂ + g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  unfold large_params_struct.scaled_n2_term; h_macro h; have := choice_n2k_bound h; ad_iterate_step_membership h
theorem choice_k_bound_choice_cardinality_bounds_3 : le_pow_two (P.complex_bound_term k) (g.A₂ + P.I₂ + g.α₀ + P.l₂) := by
  unfold large_params_struct.complex_bound_term; h_macro h; ad_iterate_step_membership h
theorem choice_q2_le_pow_two_bound : le_pow_two (P.q₂ k) (g.A₂ + P.I₂ + g.ν) := by
  unfold large_params_struct.q₂; h_macro h; ad_iterate_step_membership h
theorem choice_scaled_card_term_le_pow_two_bound : le_pow_two (P.scaled_card_term k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 4 * g.ν) := by
  unfold large_params_struct.scaled_card_term; h_macro h; have := choice_bound_card_choice_cardinality_bounds_4 h; ad_iterate_step_membership h
theorem choice_sum_upper_bound : le_pow_two (P.sum_problem_instance_parameters k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 5 * g.ν) := by
  unfold large_params_struct.sum_problem_instance_parameters; h_macro h; have := choice_scaled_card_term_le_pow_two_bound h; have := choice_k_bound_choice_cardinality_bounds_2 h; ad_iterate_step_membership h
omit h in
theorem choice_sum_lower_bound : ge_pow_two (P.sum_problem_instance_parameters k) (P.l + 1) := by
  unfold large_params_struct.sum_problem_instance_parameters large_params_struct.scaled_card_term
  exact ge_pow_two.monotone_first (ge_pow_two.monotone_first card_choice_cardinality_bounds (Nat.le_mul_of_pos_left _ (by positivity))) (Nat.le_add_left _ _)
theorem choice_log_cubed_bound_upper : le_pow_two (is_pow_of_succ (P.sum_problem_instance_parameters k)) (3 * g.ν) := by
  exact le_pow_two.is_pow_of_succ (choice_sum_upper_bound h) (small h (by nonneg_pairing_implies_vh h))
theorem choice_normalized_limit_false_upper_bound : le_pow_two (P.S_bound k false) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.ζ + 12 * g.ν) := by
  simp only [large_params_struct.S_bound, large_params_struct.idx_2, cond]; h_macro h
  have := choice_q2_le_pow_two_bound h; have := choice_k_bound_choice_cardinality_bounds_2 h; have := choice_bound_card_choice_cardinality_bounds_5 h; have := choice_scaled_card_term_le_pow_two_bound h
  ad_iterate_step_membership h
theorem choice_normalized_limit_true_upper_bound : le_pow_two (P.S_bound k true) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.A₂ + P.I₂ + g.ζ + 12 * g.ν) := by
  simp only [large_params_struct.S_bound, large_params_struct.idx_2, cond]; h_macro h
  have := choice_q2_le_pow_two_bound h; have := choice_k_bound_choice_cardinality_bounds_2 h; have := choice_bound_card_choice_cardinality_bounds_5 h; have := choice_scaled_card_term_le_pow_two_bound h
  ad_iterate_step_membership h
theorem choice_linear_combination_upper_bound : le_pow_two P.linear_combination_problem_instance_parameters (g.w₀ + 2 * g.A₁ + 2 * (P.l + 1) + P.I₂ + 2 * g.ζ + 1) := by
  unfold large_params_struct.linear_combination_problem_instance_parameters; h_macro h; ad_iterate_step_membership h
theorem choice_product_cardinality_upper_bound : le_pow_two (P.sign_at_real_places k) (g.Ω + g.ζ + 3 * g.ν) := by
  unfold large_params_struct.sign_at_real_places; h_macro h; have := bound_card h; have := choice_bound_card_choice_cardinality_bounds_2 h; ad_iterate_step_membership h

macro "macro_name " h:ident : tactic => `(tactic|
  (h_macro $h
   have := Choice.choice_bound_card_choice_cardinality_bounds_2 $h; have := Choice.choice_bound_card_choice_cardinality_bounds_3 $h; have := Choice.choice_bound_card_choice_cardinality_bounds_4 $h; have := Choice.choice_bound_card_choice_cardinality_bounds_5 $h
   have := Choice.bound_card $h; have := Choice.choice_n1_bound_with_nu $h; have := Choice.choice_n1_bound_without_nu $h; have := Choice.choice_y2k_bound_with_nu $h
   have := Choice.choice_y2k_bound_without_nu $h; have := Choice.choice_k_bound_with_nu $h; have := Choice.choice_n2k_bound $h; have := Choice.choice_n2k_bound_without_T2 $h
   have := Choice.choice_k_bound_choice_cardinality_bounds_2 $h; have := Choice.choice_k_bound_choice_cardinality_bounds_3 $h; have := Choice.choice_q2_le_pow_two_bound $h; have := Choice.choice_scaled_card_term_le_pow_two_bound $h
   have := Choice.choice_sum_upper_bound $h; have := Choice.choice_linear_combination_upper_bound $h; have := Choice.choice_product_cardinality_upper_bound $h))

theorem choice_p2_s_upper_bound : le_pow_two (P.p₂ k).s (g.Ω + 3 * g.ζ) := by
  simp only [large_params_struct.p₂]; macro_name h; have := choice_normalized_limit_false_upper_bound h; have := choice_normalized_limit_true_upper_bound h; ad_iterate_step_membership h
theorem choice_p2_alpha_le_pow_two : le_pow_two (P.p₂ k).α (g.w₀ + 8 * g.τ) := by
  simp only [large_params_struct.p₂]; macro_name h; ad_iterate_step_membership h
theorem choice_p2_S_le_pow_two : le_pow_two (P.p₂ k).S (g.Ω + 3 * g.ζ) := by
  simp only [large_params_struct.p₂]; macro_name h; ad_iterate_step_membership h
theorem choice_pre_cm_le_pow_two : le_pow_two (P.pre k).cm (g.Ω + 4 * g.ζ) := by
  simp only [large_params_struct.pre, large_params_struct.p₁, large_params_struct.p₂, large_params_struct.p₃, iterative_descent_bounds.cm_add]; macro_name h; ad_iterate_step_membership h
theorem choice_pre_s_le_pow_two : le_pow_two (P.pre k).s (g.Ω + 4 * g.ζ) := by
  simp only [large_params_struct.pre, large_params_struct.p₁, large_params_struct.p₃, iterative_descent_bounds.s_add]; macro_name h; have := choice_p2_s_upper_bound h; ad_iterate_step_membership h
theorem choice_pre_alpha_le_pow_two : le_pow_two (P.pre k).α (g.w₀ + 9 * g.τ) := by
  simp only [large_params_struct.pre, large_params_struct.p₁, large_params_struct.p₃, iterative_descent_bounds.alpha_add]; macro_name h; have := choice_p2_alpha_le_pow_two h; ad_iterate_step_membership h
theorem choice_pre_S_le_pow_two : le_pow_two (P.pre k).S (g.Ω + 4 * g.ζ) := by
  simp only [large_params_struct.pre, large_params_struct.p₁, large_params_struct.p₃, iterative_descent_bounds.capital_S_add]; macro_name h; have := choice_p2_S_le_pow_two h; ad_iterate_step_membership h

theorem choice_bound_zeta_nu : le_pow_two (P.p k pair_four_eq_neg_2).bounded_complexity_in_range (g.ζ + g.ν) := by
  simp only [large_params_struct.p, large_params_struct.bounded_function_finset, large_params_struct.weighted_assignment_eval, large_params_struct.tuple_x, bound_tuple_constructor, iterative_descent_bounds.add_2_x]; macro_name h; ad_iterate_step_membership h
theorem choice_bound_cm_component : le_pow_two (P.p k pair_four_eq_neg_2).cm (g.Ω + 8 * g.ζ + 2 * g.ν) := by
  simp only [large_params_struct.p, large_params_struct.bounded_function_finset, large_params_struct.weighted_assignment_eval, large_params_struct.tuple_x, bound_tuple_constructor, iterative_descent_bounds.cm_add]; macro_name h
  have := choice_pre_S_le_pow_two h; have := choice_pre_cm_le_pow_two h; have := choice_log_cubed_bound_upper h
  ad_iterate_step_membership h
theorem choice_bound_s_component : le_pow_two (P.p k pair_four_eq_neg_2).s (g.Ω + 156 * g.ζ + 2 * g.ν) := by
  simp only [large_params_struct.p, large_params_struct.bounded_function_finset, large_params_struct.weighted_assignment_eval, large_params_struct.tuple_x, bound_tuple_constructor, iterative_descent_bounds.s_add]; macro_name h
  have := choice_pre_S_le_pow_two h; have := choice_pre_s_le_pow_two h; have := choice_log_cubed_bound_upper h
  ad_iterate_step_membership h
theorem choice_bound_alpha_component : le_pow_two (P.p k pair_four_eq_neg_2).α (g.p + 12 * g.τ) := by
  have a₁ : le_pow_two (P.v / 2 ^ (P.l + 1)) (g.p + 5 * g.ζ) :=
    (h.power_2.v.up.rescale_2 (ge_pow_two.is_pow_two_of_pow _)).mono (by nonneg_pairing_implies_vh h)
  have a₂ : le_pow_two (P.v / P.sum_problem_instance_parameters k) (g.p + 5 * g.ζ) := (h.power_2.v.up.rescale_2 choice_sum_lower_bound).mono (by nonneg_pairing_implies_vh h)
  simp only [large_params_struct.p, large_params_struct.bounded_function_finset, large_params_struct.weighted_assignment_eval, large_params_struct.tuple_x, bound_tuple_constructor, iterative_descent_bounds.alpha_add]; macro_name h
  have := choice_pre_alpha_le_pow_two h
  ad_iterate_step_membership h
theorem choice_bound_S_component : le_pow_two (P.p k pair_four_eq_neg_2).S (g.Ω + 9 * g.ζ) := by
  simp only [large_params_struct.p, large_params_struct.bounded_function_finset, large_params_struct.weighted_assignment_eval, large_params_struct.tuple_x, bound_tuple_constructor, iterative_descent_bounds.capital_S_add]; macro_name h; ad_iterate_step_membership h

theorem choice_bound_choice_cardinality_bounds_3 : le_pow_two (P.total_index_bound k) (10 * g.ζ + 3 * g.ν) := by
  unfold large_params_struct.total_index_bound large_params_struct.i₁ large_params_struct.k₁; macro_name h; ad_iterate_step_membership h
theorem choice_bound_r_component : le_pow_two (P.r k pair_four_eq_neg_2) (12 * g.ζ) := by
  unfold large_params_struct.r; macro_name h; have := choice_bound_choice_cardinality_bounds_3 h; have := choice_bound_zeta_nu h; ad_iterate_step_membership h

end entropy_decomposition_determinant.circuit_complexity_encoding.Choice
