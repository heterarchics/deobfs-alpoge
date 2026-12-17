module

public import Proofs.flat_circuit_param_encoding

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.Choice
open cone_bound_implication_chain sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)

variable {k : natural_params_struct} {scaled_product_le_c_m_sq_c_le_one : extended_params_struct} {P : large_params_struct} {g : guide_parameters} (h : Choice k scaled_product_le_c_m_sq_c_le_one P g)
include h

theorem small {x : ℕ} (hx : x ≤ g.μ) : le_pow_two x g.ν := h.power_2.μ.weight_dominate hx

structure choice_admissibility (k : natural_params_struct) (scaled_product_le_c_m_sq_c_le_one : extended_params_struct) (P : large_params_struct) (g : guide_parameters) : Prop where
  a : le_pow_two k.a g.ν
  e : le_pow_two k.e g.ν
  K : le_pow_two k.K g.ν
  n₀ : le_pow_two k.n₀ g.ν
  cp : le_pow_two k.cp g.ν
  x : le_pow_two scaled_product_le_c_m_sq_c_le_one.x g.ν
  C : le_pow_two scaled_product_le_c_m_sq_c_le_one.C g.ν
  C₂ : le_pow_two scaled_product_le_c_m_sq_c_le_one.C₂ g.ν
  C₃ : le_pow_two scaled_product_le_c_m_sq_c_le_one.C₃ g.ν
  n₄ : le_pow_two scaled_product_le_c_m_sq_c_le_one.n₀ g.ν
  β : le_pow_two scaled_product_le_c_m_sq_c_le_one.β g.ν
  field_data : le_pow_two scaled_product_le_c_m_sq_c_le_one.K g.ν
  ζ : le_pow_two g.ζ g.ν
  τ : le_pow_two g.τ g.ν
  I₁ : le_pow_two P.I₁ g.ν
  I₂ : le_pow_two P.I₂ g.ν
  l : le_pow_two P.l g.ν
  l₂ : le_pow_two P.l₂ g.ν
  p_adic_field_data : le_pow_two P.p_adic_field_data g.ν
  q₁ : le_pow_two P.q₁ g.ν
  d : le_pow_two P.d g.ν
  Λ : le_pow_two P.Λ g.ν

theorem choice_admissibility_holds : choice_admissibility k scaled_product_le_c_m_sq_c_le_one P g := by
  have := h.sc.bounds_on_k_function_and_log_inequality
  constructor <;> exact h.small (by eval_at_s_eq_eval_at_t_plus_offset h)

macro "choice_macro " h:ident : tactic => `(tactic| (cases Choice.power_2 $h; cases Choice.choice_admissibility_holds $h))

theorem component_K_strictly_upper_triangular_at_zero : ge_pow_two k.K 0 := h.K
theorem T_in_tau_plus_16 : le_pow_two P.T (g.τ + 16) := by
  refine le_pow_two.weight_dominate (y := 16 * P.ceil_t_pow) ?_ (by eval_at_s_eq_eval_at_t_plus_offset h)
  choice_macro h
  ad_iterate_step_membership h
theorem parameter_T_strictly_upper_triangular_at_tau : ge_pow_two P.T g.τ := by
  exact h.power_2.ceil_t_pow.lo.weight_dominate (by eval_at_s_eq_eval_at_t_plus_offset h)
theorem triple_T_in : le_pow_two (P.T + P.T + P.T) (2 * g.τ) := by
  have := h.T_in_tau_plus_16
  choice_macro h
  ad_iterate_step_membership h
theorem log_T_plus_two_le_mu : Nat.log 2 P.T + 2 ≤ g.μ := by
  have := h.T_in_tau_plus_16.log2_le_level
  eval_at_s_eq_eval_at_t_plus_offset h
theorem log_T_plus_two_in : le_pow_two (Nat.log 2 P.T + 2) g.ν := h.small h.log_T_plus_two_le_mu
theorem good_parameters_adjoin_fixed_vector_at_nu : le_pow_two P.Schanuel_constants g.ν := h.log_T_plus_two_in.weight_dominate (Nat.le_succ _)
theorem H_in_at_b : le_pow_two P.H P.b := h.power_2.H.up.weight_dominate (Nat.le_succ _)
theorem P_head_adjoin_fixed_vector_at_bound : le_pow_two P.h (g.Ω + P.T + 22 * g.ζ + 1) := by
  choice_macro h
  rw [h.h]
  ad_iterate_step_membership h
theorem P_alpha_k_adjoin_fixed_vector_at_bound : le_pow_two (P.α k) (12 * g.A₁ + 10 * g.ζ + 2 * g.ν) := by
  choice_macro h
  ad_iterate_step_membership h
theorem P_adjoin_fixed_vector_at_alpha_zero : le_pow_two P.weight_eq g.α₀ := by
  have := h.P_alpha_k_adjoin_fixed_vector_at_bound
  rw [h.lin.weight_eq]
  choice_macro h
  ad_iterate_step_membership h
theorem power_two_l_plus_one_adjoin_fixed_vector_at_bound : le_pow_two (log_cubed_bound (2 ^ (P.l + 1))) (3 * g.ν) := (le_pow_two.log_level_pow_two _).log_cubed_bound (h.small (by eval_at_s_eq_eval_at_t_plus_offset h))
theorem choice_bound_for_power_two_l2_adjoin_fixed_vector : le_pow_two (log_cubed_bound (2 ^ P.l₂)) (3 * g.ν) := (le_pow_two.log_level_pow_two _).log_cubed_bound (h.small (by eval_at_s_eq_eval_at_t_plus_offset h))

macro "h_macro " h:ident : tactic => `(tactic|
  (choice_macro $h
   have := Choice.component_K_strictly_upper_triangular_at_zero $h; have := Choice.T_in_tau_plus_16 $h; have := Choice.parameter_T_strictly_upper_triangular_at_tau $h; have := Choice.log_T_plus_two_in $h
   have := Choice.good_parameters_adjoin_fixed_vector_at_nu $h; have := Choice.H_in_at_b $h; have := Choice.P_head_adjoin_fixed_vector_at_bound $h; have := Choice.P_alpha_k_adjoin_fixed_vector_at_bound $h
   have := Choice.P_adjoin_fixed_vector_at_alpha_zero $h; have := Choice.power_two_l_plus_one_adjoin_fixed_vector_at_bound $h; have := Choice.choice_bound_for_power_two_l2_adjoin_fixed_vector $h))

omit h in
theorem card_eq_two_pow_n (n : ℕ) : card (bool_vec n) = 2 ^ n := by simp

theorem choice_bound_card_sigma_pair_k_adjoin_fixed_vector : le_pow_two (card (P.instance_problem_instance_parameters_3 k)) (g.A₁ + 3 * g.ν) := by
  rw [sigma_pair_cardinality le_rfl]
  h_macro h
  ad_iterate_step_membership h
theorem choice_bound_card_minimal_regular_k_adjoin_fixed_vector : le_pow_two (card (P.instance_problem_instance_parameters_2 k)) (2 * g.A₁ + g.Γ + 7 * g.ν) := by
  refine le_pow_two.weight_dominate ?_ (input_tuple_cardinality_bound le_rfl)
  h_macro h
  ad_iterate_step_membership h
theorem choice_bound_card_combined_type_k_adjoin_fixed_vector : le_pow_two (card (P.combined_type_problem_instance_parameters_2 k)) (g.A₁ + (P.l + 1) + 4 * g.ν) := by
  have := h.choice_bound_card_sigma_pair_k_adjoin_fixed_vector
  have := h.choice_bound_card_minimal_regular_k_adjoin_fixed_vector
  rw [Fintype.card_sum, Fintype.card_prod (P.instance_problem_instance_parameters_3 k), card_eq_two_pow_n]
  h_macro h
  ad_iterate_step_membership h
omit h in
theorem strictly_upper_triangular_weight_bound_combined_type : ge_pow_two (card (P.combined_type_problem_instance_parameters_2 k)) (P.l + 1) := by
  rw [Fintype.card_sum, Fintype.card_prod (P.instance_problem_instance_parameters_3 k), card_eq_two_pow_n, sigma_pair_cardinality le_rfl]
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_left ..)
theorem choice_bound_card_combined_type_l2_adjoin_fixed_vector : le_pow_two (card (P.combined_type_problem_instance_parameters_3 k)) (g.A₂ + P.l₂ + 4 * g.ν) := by
  rw [Fintype.card_sum, Fintype.card_prod (sigma_pair_index_type _ _), card_eq_two_pow_n, sigma_pair_cardinality le_rfl]
  refine le_pow_two.weight_dominate ?_ (Nat.add_le_add_right (input_tuple_cardinality_bound le_rfl) _)
  h_macro h
  ad_iterate_step_membership h
theorem eq_pow_two_bound_card_W_x_T_l : eq_pow_two (card P.W_x_T_l) (g.w₀ + P.T₂ + P.l₂) := by
  rw [Fintype.card_prod, card_eq_two_pow_n, Fintype.card_fin, h.power_2.W₀, ← pow_add, add_assoc]
  rfl

end entropy_decomposition_determinant.circuit_complexity_encoding.Choice
