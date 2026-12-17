module
public import Proofs.flat_circuit_constraints

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.Choice
open cone_bound_implication_chain sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)

variable {k : natural_params_struct} {pair_four_eq_neg_2 : extended_params_struct} {P : automorphic_data_axioms} {g : guide_parameters} (h : Choice k pair_four_eq_neg_2 P g)
include h

theorem small {x : ℕ} (hx : x ≤ g.μ) : p_adic_field_data x g.ν := by
  exact h.nat_poly_bound_growth_bound_predicates.μ.Le_antitone hx

structure choice_admissibility (k : natural_params_struct) (pair_four_eq_neg_2 : extended_params_struct) (P : automorphic_data_axioms) (g : guide_parameters) : Prop where
  a : p_adic_field_data k.a g.ν
  e : p_adic_field_data k.e g.ν
  K : p_adic_field_data k.K g.ν
  n₀ : p_adic_field_data k.n₀ g.ν
  cp : p_adic_field_data k.cp g.ν
  x : p_adic_field_data pair_four_eq_neg_2.x g.ν
  C : p_adic_field_data pair_four_eq_neg_2.C g.ν
  C₂ : p_adic_field_data pair_four_eq_neg_2.C₂ g.ν
  C₃ : p_adic_field_data pair_four_eq_neg_2.C₃ g.ν
  n₄ : p_adic_field_data pair_four_eq_neg_2.n₀ g.ν
  β : p_adic_field_data pair_four_eq_neg_2.β g.ν
  field_data_2 : p_adic_field_data pair_four_eq_neg_2.K g.ν
  ζ : p_adic_field_data g.ζ g.ν
  τ : p_adic_field_data g.τ g.ν
  I₁ : p_adic_field_data P.I₁ g.ν
  I₂ : p_adic_field_data P.I₂ g.ν
  l : p_adic_field_data P.l g.ν
  l₂ : p_adic_field_data P.l₂ g.ν
  p_adic_field_data_2 : p_adic_field_data P.p_adic_field_data_2 g.ν
  q₁ : p_adic_field_data P.q₁ g.ν
  d : p_adic_field_data P.d g.ν
  Λ : p_adic_field_data P.Λ g.ν

theorem choice_main_property_choice_cardinality_bounds_2 : choice_admissibility k pair_four_eq_neg_2 P g := by
  have := h.sc.sz_and_ratio_bounds
  constructor <;> apply small h <;> nonneg_pairing_implies_vh h

macro "choice_macro " h:ident : tactic => `(tactic| (cases Choice.nat_poly_bound_growth_bound_predicates $h; cases Choice.choice_main_property_choice_cardinality_bounds_2 $h))

theorem choice_k_positive : covering_condition_weight_decomposition_proximity k.K 0 := by
  exact covering_condition_weight_decomposition_proximity.is_pow_two_of_one_le h.K
theorem choice_T_tau_plus_16 : p_adic_field_data P.T (g.τ + 16) := by
  have fl := h.flat; have := fl.T; have := fl.order
  rw [p_adic_field_data, pow_add, ← h.nat_poly_bound_growth_bound_predicates.ceil_t_pow]; omega
theorem choice_T_tau : covering_condition_weight_decomposition_proximity P.T g.τ := by
  have fl := h.flat; have := fl.T; have := fl.order
  rw [covering_condition_weight_decomposition_proximity, ← h.nat_poly_bound_growth_bound_predicates.ceil_t_pow]; omega
theorem choice_triple_T_double_tau : p_adic_field_data (P.T + P.T + P.T) (2 * g.τ) := by
  have hT := choice_T_tau_plus_16 h; have o := h.flat.order
  rw [p_adic_field_data, pow_add, ← h.nat_poly_bound_growth_bound_predicates.ceil_t_pow] at hT; rw [p_adic_field_data, two_mul, pow_add, ← h.nat_poly_bound_growth_bound_predicates.ceil_t_pow]
  have : 196608 ≤ P.ceil_t_pow := by omega
  norm_num at hT; nlinarith
theorem log_two_T_plus_two_le_mu : Nat.log 2 P.T + 2 ≤ g.μ := by
  have := (choice_T_tau_plus_16 h).log_bound_by_c; have := h.flat.order; omega
theorem choice_log2_T_property_nu : p_adic_field_data (Nat.log 2 P.T + 2) g.ν := by
  exact small h (log_two_T_plus_two_le_mu h)
theorem choice_property_nu : p_adic_field_data P.OpSubgroupStructure g.ν := by
  exact (choice_log2_T_property_nu h).Le_antitone (Nat.le_succ _)
theorem choice_bound_H : p_adic_field_data P.H P.b := by
  exact h.nat_poly_bound_growth_bound_predicates.H.up.Le_antitone (Nat.le_succ _)
theorem choice_bound_h : p_adic_field_data P.h (g.Ω + P.T + 22 * g.ζ + 1) := by
  rw [h.h]; choice_macro h; ad_iterate_step_membership h
theorem choice_bound_alpha_k : p_adic_field_data (P.α k) (12 * g.A₁ + 10 * g.ζ + 2 * g.ν) := by
  choice_macro h; ad_iterate_step_membership h
theorem choice_bound_choice_cardinality_bounds_4 : p_adic_field_data P.weight_eq g.α₀ := by
  rw [h.lin.weight_eq]; have := choice_bound_alpha_k h; choice_macro h; ad_iterate_step_membership h
theorem choice_bound_l_plus_one : p_adic_field_data (theta_log_map (2 ^ (P.l + 1))) (3 * g.ν) := by
  exact (p_adic_field_data.is_pow_two_of_pow _).theta_log_map (small h (by nonneg_pairing_implies_vh h))
theorem choice_bound_l2 : p_adic_field_data (theta_log_map (2 ^ P.l₂)) (3 * g.ν) := by
  exact (p_adic_field_data.is_pow_two_of_pow _).theta_log_map (small h (by nonneg_pairing_implies_vh h))

macro "h_macro " h:ident : tactic => `(tactic|
  (choice_macro $h
   have := Choice.choice_k_positive $h; have := Choice.choice_T_tau_plus_16 $h; have := Choice.choice_T_tau $h; have := Choice.choice_log2_T_property_nu $h
   have := Choice.choice_property_nu $h; have := Choice.choice_bound_H $h; have := Choice.choice_bound_h $h; have := Choice.choice_bound_alpha_k $h
   have := Choice.choice_bound_choice_cardinality_bounds_4 $h; have := Choice.choice_bound_l_plus_one $h; have := Choice.choice_bound_l2 $h))

omit h in
theorem card_eq_two_pow_choice_cardinality_bounds (n : ℕ) : card (bool_vec n) = 2 ^ n := by
  simp [bool_vec]

theorem choice_bound_card_choice_cardinality_bounds_2 : p_adic_field_data (card (P.instance_problem_instance_parameters_3 k)) (g.A₁ + 3 * g.ν) := by
  rw [card_index_set_circuit_complexity_encoding le_rfl]; choice_macro h; ad_iterate_step_membership h
theorem choice_bound_card_choice_cardinality_bounds_3 : p_adic_field_data (card (P.instance_problem_instance_parameters_2 k)) (2 * g.A₁ + g.Γ + 7 * g.ν) := by
  refine p_adic_field_data.Le_antitone ?_ (card_bound_with_params le_rfl); choice_macro h; ad_iterate_step_membership h
theorem choice_bound_card_choice_cardinality_bounds_4 : p_adic_field_data (card (P.combined_type_problem_instance_parameters_2 k)) (g.A₁ + (P.l + 1) + 4 * g.ν) := by
  rw [Fintype.card_sum, Fintype.card_prod (P.instance_problem_instance_parameters_3 k), card_eq_two_pow_choice_cardinality_bounds]; have := choice_bound_card_choice_cardinality_bounds_3 h; have := choice_bound_card_choice_cardinality_bounds_2 h; h_macro h; ad_iterate_step_membership h
omit h in
theorem card_choice_cardinality_bounds : covering_condition_weight_decomposition_proximity (card (P.combined_type_problem_instance_parameters_2 k)) (P.l + 1) := by
  rw [covering_condition_weight_decomposition_proximity, Fintype.card_sum, Fintype.card_prod (P.instance_problem_instance_parameters_3 k), card_eq_two_pow_choice_cardinality_bounds, card_index_set_circuit_complexity_encoding le_rfl]
  exact le_add_left (Nat.le_mul_of_pos_left _ (by positivity))
theorem choice_bound_card_choice_cardinality_bounds_5 : p_adic_field_data (card (P.combined_type_problem_instance_parameters_3 k)) (g.A₂ + P.l₂ + 4 * g.ν) := by
  rw [Fintype.card_sum, Fintype.card_prod (sigma_pair_index_type _ _), card_eq_two_pow_choice_cardinality_bounds, card_index_set_circuit_complexity_encoding le_rfl]; h_macro h
  refine p_adic_field_data.Le_antitone ?_ (Nat.add_le_add_right (card_bound_with_params le_rfl) _); ad_iterate_step_membership h
theorem bound_card : eq_pow_two (card P.W_x_T_l) (g.w₀ + P.T₂ + P.l₂) := by
  rw [eq_pow_two, Fintype.card_prod, Fintype.card_fin, card_eq_two_pow_choice_cardinality_bounds, h.nat_poly_bound_growth_bound_predicates.W₀, ← pow_add, add_assoc]

end entropy_decomposition_determinant.circuit_complexity_encoding.Choice
