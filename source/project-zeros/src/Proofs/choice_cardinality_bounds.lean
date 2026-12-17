module
public import Proofs.flat_circuit_constraints

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.Choice
open cone_bound_implication_chain sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)

variable {k : natural_params_struct} {pair_four_eq_neg_2 : extended_params_struct} {P : large_params_struct} {g : guide_parameters} (h : Choice k pair_four_eq_neg_2 P g)
include h

theorem small {x : ℕ} (hx : x ≤ g.μ) : le_pow_two x g.ν := by
  exact h.power_2.μ.monotone_first hx

structure choice_admissibility (k : natural_params_struct) (pair_four_eq_neg_2 : extended_params_struct) (P : large_params_struct) (g : guide_parameters) : Prop where
  a : le_pow_two k.a g.ν
  e : le_pow_two k.e g.ν
  K : le_pow_two k.K g.ν
  n₀ : le_pow_two k.n₀ g.ν
  cp : le_pow_two k.cp g.ν
  x : le_pow_two pair_four_eq_neg_2.x g.ν
  C : le_pow_two pair_four_eq_neg_2.C g.ν
  C₂ : le_pow_two pair_four_eq_neg_2.C₂ g.ν
  C₃ : le_pow_two pair_four_eq_neg_2.C₃ g.ν
  n₄ : le_pow_two pair_four_eq_neg_2.n₀ g.ν
  β : le_pow_two pair_four_eq_neg_2.β g.ν
  field_data : le_pow_two pair_four_eq_neg_2.K g.ν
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

theorem kappa_and_delta_bounds : choice_admissibility k pair_four_eq_neg_2 P g := by
  have := h.sc.sieve_complexity_bounds
  constructor <;> apply small h <;> nonneg_pairing_implies_vh h

macro "choice_macro " h:ident : tactic => `(tactic| (cases Choice.power_2 $h; cases Choice.kappa_and_delta_bounds $h))

theorem choice_k_positive : ge_pow_two k.K 0 := by
  exact ge_pow_two.is_pow_two_of_one_le h.K
theorem choice_T_tau_plus_16 : le_pow_two P.T (g.τ + 16) := by
  have fl := h.flat; have := fl.T; have := fl.order
  rw [le_pow_two, pow_add, ← h.power_2.ceil_t_pow]; omega
theorem choice_T_tau : ge_pow_two P.T g.τ := by
  have fl := h.flat; have := fl.T; have := fl.order
  rw [ge_pow_two, ← h.power_2.ceil_t_pow]; omega
theorem choice_triple_T_double_tau : le_pow_two (P.T + P.T + P.T) (2 * g.τ) := by
  have hT := choice_T_tau_plus_16 h; have o := h.flat.order
  rw [le_pow_two, pow_add, ← h.power_2.ceil_t_pow] at hT; rw [le_pow_two, two_mul, pow_add, ← h.power_2.ceil_t_pow]
  have : 196608 ≤ P.ceil_t_pow := by omega
  norm_num at hT; nlinarith
theorem log_two_T_plus_two_le_mu : Nat.log 2 P.T + 2 ≤ g.μ := by
  have := (choice_T_tau_plus_16 h).log_le_sqrt_bound; have := h.flat.order; omega
theorem choice_log2_T_property_nu : le_pow_two (Nat.log 2 P.T + 2) g.ν := by
  exact small h (log_two_T_plus_two_le_mu h)
theorem choice_property_nu : le_pow_two P.log2_T_plus_one g.ν := by
  exact (choice_log2_T_property_nu h).monotone_first (Nat.le_succ _)
theorem choice_bound_H : le_pow_two P.H P.b := by
  exact h.power_2.H.up.monotone_first (Nat.le_succ _)
theorem choice_bound_h : le_pow_two P.h (g.Ω + P.T + 22 * g.ζ + 1) := by
  rw [h.h]; choice_macro h; ad_iterate_step_membership h
theorem choice_bound_alpha_k : le_pow_two (P.α k) (12 * g.A₁ + 10 * g.ζ + 2 * g.ν) := by
  choice_macro h; ad_iterate_step_membership h
theorem choice_bound_choice_cardinality_bounds_4 : le_pow_two P.weight_eq g.α₀ := by
  rw [h.lin.weight_eq]; have := choice_bound_alpha_k h; choice_macro h; ad_iterate_step_membership h
theorem choice_bound_l_plus_one : le_pow_two (is_pow_of_succ (2 ^ (P.l + 1))) (3 * g.ν) := by
  exact (le_pow_two.is_pow_two_of_pow _).is_pow_of_succ (small h (by nonneg_pairing_implies_vh h))
theorem choice_bound_l2 : le_pow_two (is_pow_of_succ (2 ^ P.l₂)) (3 * g.ν) := by
  exact (le_pow_two.is_pow_two_of_pow _).is_pow_of_succ (small h (by nonneg_pairing_implies_vh h))

macro "h_macro " h:ident : tactic => `(tactic|
  (choice_macro $h
   have := Choice.choice_k_positive $h; have := Choice.choice_T_tau_plus_16 $h; have := Choice.choice_T_tau $h; have := Choice.choice_log2_T_property_nu $h
   have := Choice.choice_property_nu $h; have := Choice.choice_bound_H $h; have := Choice.choice_bound_h $h; have := Choice.choice_bound_alpha_k $h
   have := Choice.choice_bound_choice_cardinality_bounds_4 $h; have := Choice.choice_bound_l_plus_one $h; have := Choice.choice_bound_l2 $h))

omit h in
theorem card_eq_two_pow_choice_cardinality_bounds (n : ℕ) : card (bool_vec n) = 2 ^ n := by
  simp [bool_vec]

theorem choice_bound_card_choice_cardinality_bounds_2 : le_pow_two (card (P.instance_problem_instance_parameters_3 k)) (g.A₁ + 3 * g.ν) := by
  rw [card_index_set_circuit_complexity_encoding le_rfl]; choice_macro h; ad_iterate_step_membership h
theorem choice_bound_card_choice_cardinality_bounds_3 : le_pow_two (card (P.instance_problem_instance_parameters_2 k)) (2 * g.A₁ + g.Γ + 7 * g.ν) := by
  refine le_pow_two.monotone_first ?_ (card_bound_with_params le_rfl); choice_macro h; ad_iterate_step_membership h
theorem choice_bound_card_choice_cardinality_bounds_4 : le_pow_two (card (P.combined_type_problem_instance_parameters_2 k)) (g.A₁ + (P.l + 1) + 4 * g.ν) := by
  rw [Fintype.card_sum, Fintype.card_prod (P.instance_problem_instance_parameters_3 k), card_eq_two_pow_choice_cardinality_bounds]; have := choice_bound_card_choice_cardinality_bounds_3 h; have := choice_bound_card_choice_cardinality_bounds_2 h; h_macro h; ad_iterate_step_membership h
omit h in
theorem card_choice_cardinality_bounds : ge_pow_two (card (P.combined_type_problem_instance_parameters_2 k)) (P.l + 1) := by
  rw [ge_pow_two, Fintype.card_sum, Fintype.card_prod (P.instance_problem_instance_parameters_3 k), card_eq_two_pow_choice_cardinality_bounds, card_index_set_circuit_complexity_encoding le_rfl]
  exact le_add_left (Nat.le_mul_of_pos_left _ (by positivity))
theorem choice_bound_card_choice_cardinality_bounds_5 : le_pow_two (card (P.combined_type_problem_instance_parameters_3 k)) (g.A₂ + P.l₂ + 4 * g.ν) := by
  rw [Fintype.card_sum, Fintype.card_prod (sigma_pair_index_type _ _), card_eq_two_pow_choice_cardinality_bounds, card_index_set_circuit_complexity_encoding le_rfl]; h_macro h
  refine le_pow_two.monotone_first ?_ (Nat.add_le_add_right (card_bound_with_params le_rfl) _); ad_iterate_step_membership h
theorem bound_card : eq_pow_two (card P.W_x_T_l) (g.w₀ + P.T₂ + P.l₂) := by
  rw [eq_pow_two, Fintype.card_prod, Fintype.card_fin, card_eq_two_pow_choice_cardinality_bounds, h.power_2.W₀, ← pow_add, add_assoc]

end entropy_decomposition_determinant.circuit_complexity_encoding.Choice
