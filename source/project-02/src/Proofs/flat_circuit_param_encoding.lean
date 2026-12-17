module

public import Proofs.problem_instance_params
public import Proofs.log2_level_ordering

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open cone_bound_implication_chain

structure guide_parameters where
  (ν ζ μ τ Γ Ω A₁ A₂ α₀ p R w₀ bound_n_H w₃ s₁ s₂ : ℕ)

structure linear_constraints (k : natural_params_struct) (pair_four_eq_neg_2 : extended_params_struct) (P : solution_data_main_conjecture_and_valuation_frame) (g : guide_parameters) : Prop where
  A₁ : k.a * P.I₁ = g.A₁
  A₂ : k.a * P.I₂ = g.A₂
  Γ : g.Γ = 464 * g.ζ
  I₁ : P.I₁ = g.Γ + 2 * g.ζ
  α₀ : g.α₀ = 12 * g.A₁ + 11 * g.ζ
  I₂ : P.I₂ = g.Γ + 2 * g.α₀
  l₂ : P.l₂ = 1021 * (g.A₂ + P.I₂)
  τ : g.τ = g.A₂ + P.l₂ + g.ζ
  l : P.l = 1040 * g.τ + pair_four_eq_neg_2.C₂ * (2 * g.τ)
  T₂ : P.T₂ = g.A₁ + P.I₂ + g.A₂ + (P.l + 1) + g.ζ
  Λ : P.Λ = P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.A₂ + P.I₂ + 2 * g.ζ
  w₀ : g.w₀ = g.bound_n_H + g.A₂ + P.I₂
  p : g.p = g.w₀ + (g.A₁ + P.I₂ + g.A₂ + (P.l + 1)) + P.l₂ + g.A₁
  R : g.R = g.w₀ + (g.A₁ + (463 * g.ζ + 2 * g.α₀) + g.A₂ + (P.l + 1)) + P.l₂ + g.A₁
  Ω : g.Ω = g.p + (P.l + 1)
  T' : P.T' = g.Ω + g.Γ + g.A₁ + g.ζ
  s₁ : g.s₁ = g.Γ + g.p + (g.Ω + g.Γ + g.ζ + (P.l + 1))
  s₂ : g.s₂ = g.bound_n_H + 2 * g.A₁ + P.I₂ + 2 * (P.l + 1) + P.T + g.Γ
  b : P.b = 10 * g.ζ
  p_adic_field_data : P.p_adic_field_data = g.ζ
  weight_eq : P.weight_eq = 4 * P.α k + g.ζ
  q₁ : P.q₁ = g.μ
  d : P.d = 2 * P.l₂
  w : P.w = 3 * P.T
  tower_function_growth_tower_construction : P.tower_function_growth_tower_construction = P.kt

structure scale_constraints (k : natural_params_struct) (pair_four_eq_neg_2 : extended_params_struct) (P : solution_data_main_conjecture_and_valuation_frame) (g : guide_parameters) : Prop where
  order : 10000 ≤ g.ν ∧ 10000 * g.ν ≤ g.ζ ∧ P.I₁ ≤ g.A₁ ∧ P.I₂ ≤ g.A₂ ∧ 10 * P.l ≤ g.μ ∧
    g.Ω = 10 * P.ceil_t_pow
  kt : 100 * g.μ ≤ P.kt ∧ 100 * P.kt ≤ P.ceil_t_pow
  sz_and_ratio_bounds : 1000 + k.a + k.e + k.K + k.n₀ + k.cp + pair_four_eq_neg_2.x + pair_four_eq_neg_2.C + pair_four_eq_neg_2.C₂ + pair_four_eq_neg_2.C₃ + pair_four_eq_neg_2.n₀ + pair_four_eq_neg_2.β + pair_four_eq_neg_2.K +
    pair_four_eq_neg_2.C₃ * (2 * g.τ) ≤ g.μ
  ζ : pair_four_eq_neg_2.C₃ * g.ν ≤ g.ζ
  τ : 2 * g.τ ≤ pair_four_eq_neg_2.e' * g.ζ
  w₃ : g.w₃ + g.τ + 2 * P.ceil_t_pow = g.Ω + 4 * g.ζ

structure divisibility_constraints_full (P : solution_data_main_conjecture_and_valuation_frame) (g : guide_parameters) : Prop where
  μ : le_pow_two g.μ g.ν
  z : eq_pow_two P.z g.ζ
  lam : eq_pow_two P.lam g.ζ
  ceil_t_pow : eq_pow_two P.ceil_t_pow g.τ
  H : eq_pow_two (P.H + 1) P.b
  π : eq_pow_two P.π g.p
  q : eq_pow_two P.q (22 * g.ζ)
  quadratic_fourier_condition : eq_pow_two P.quadratic_fourier_condition g.R
  option_eval_logheight : eq_pow_two P.option_eval_logheight g.R
  semiconj_map : eq_pow_two P.semiconj_map g.R
  witt_index_inr_inr_inr_inl : eq_pow_two P.witt_index_inr_inr_inr_inl (g.p + 1032 * g.τ)
  y : eq_pow_two P.y (g.Γ + g.Ω)
  γ₁ : eq_pow_two P.γ₁ g.Γ
  k₀ : eq_pow_two P.k₀ (g.A₁ + g.Γ + g.p + g.ζ)
  σ₁ : eq_pow_two P.σ₁ g.s₁
  Co : eq_pow_two P.Co (2 * g.A₁ + 2 * g.ζ)
  theta_span_condition_cyclotomic_field_height_bounds : eq_pow_two P.theta_span_condition_cyclotomic_field_height_bounds (4 * g.A₁ + 3 * g.ζ)
  no : eq_pow_two P.no (12 * g.A₁ + 10 * g.ζ)
  eq_pow_two_4 : eq_pow_two P.eq_pow_two_4 (g.Ω + P.T + g.A₁ + g.Γ + g.ζ)
  γ₂ : eq_pow_two P.γ₂ P.I₂
  W₀ : eq_pow_two P.W₀ g.w₀
  weight_bracket_coefficients : eq_pow_two P.weight_bracket_coefficients g.bound_n_H
  W₃ : eq_pow_two P.W₃ g.w₃
  σ₂ : eq_pow_two P.σ₂ g.s₂
  σ₃ : eq_pow_two P.σ₃ (2 * g.A₁ + g.Γ + 2 * (P.l + 1) + P.I₂ + g.ζ)
  index_type_d : eq_pow_two P.index_type_d (3 * g.A₂ + 2 * P.I₂ + 3 * g.ζ)
  eq_pow_two_3 : eq_pow_two P.eq_pow_two_3 (6 * g.A₂ + 4 * P.I₂ + 5 * g.ζ)
  upper_triangular_forces_zero_column : eq_pow_two P.upper_triangular_forces_zero_column (18 * g.A₂ + 12 * P.I₂ + 16 * g.ζ)
  eq_pow_two_2 : eq_pow_two P.eq_pow_two_2 (g.Ω + P.T + g.A₂ + P.I₂ + 2 * g.ζ)
  eq_pow_two_6 : eq_pow_two P.eq_pow_two_6 (2 * g.A₁ + 2 * (P.l + 1) + P.I₂ + 2 * g.ζ)
  eq_pow_two_5 : eq_pow_two P.eq_pow_two_5 (2 * g.A₁ + 2 * (P.l + 1) + 2 * P.I₂ + g.A₂ + 2 * g.ζ)
  x₂ : eq_pow_two P.x₂ (g.w₀ + 5 * g.τ + g.ζ)
  D₁ : eq_pow_two P.D₁ (25 * (g.A₂ + P.I₂))
  D : eq_pow_two P.D P.d
  v₀ : eq_pow_two P.v₀ g.Ω
  v : eq_pow_two P.v (g.Ω + 5 * g.ζ)
  C₀ : eq_pow_two P.C₀ (23 * g.ζ)
  C₀' : eq_pow_two P.C₀' (24 * g.ζ)
  n : eq_pow_two P.n (73 * g.ζ)
  kt : eq_pow_two P.kt (74 * g.ζ)
  Δ : eq_pow_two P.Δ (g.Ω + P.T)
  m₃ : eq_pow_two P.m₃ (g.Ω + P.T + 9 * g.ζ)
  g' : eq_pow_two P.g (g.Ω + P.T + 11 * g.ζ)
  s : eq_pow_two P.s (g.Ω + P.T + 11 * g.ζ)
  h₀ : eq_pow_two P.h₀ (g.Ω + 22 * g.ζ)
  c₁ : eq_pow_two P.c₁ (g.Ω + P.T + 23 * g.ζ)
  m₁ : eq_pow_two P.m₁ (g.Ω + P.T + g.Γ + 2 * g.ζ)
  c : eq_pow_two P.c (g.Ω + P.T + g.Γ + 13 * g.ζ)
  c₂ : eq_pow_two P.c₂ (g.Ω + P.T + g.Γ + 14 * g.ζ)
  eta_to_fourth : eq_pow_two P.eta_to_fourth (g.Ω + 167 * g.ζ)

structure Choice (k : natural_params_struct) (pair_four_eq_neg_2 : extended_params_struct) (P : solution_data_main_conjecture_and_valuation_frame) (g : guide_parameters) : Prop where
  lin : linear_constraints k pair_four_eq_neg_2 P g
  sc : scale_constraints k pair_four_eq_neg_2 P g
  power_2 : divisibility_constraints_full P g
  h : P.h = P.h₀ * 2 ^ P.T + 1
  K : 1 ≤ k.K

structure Flat (P : solution_data_main_conjecture_and_valuation_frame) (g : guide_parameters) : Prop where
  Γ : g.Γ = 464 * g.ζ
  I₁ : P.I₁ = 466 * g.ζ
  α₀ : g.α₀ = 12 * g.A₁ + 11 * g.ζ
  l₂ : P.l₂ = 1021 * g.A₂ + 1021 * P.I₂
  T₂ : P.T₂ = g.A₁ + g.A₂ + P.I₂ + P.l + g.ζ + 1
  Λ : P.Λ = 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 3 * g.ζ + 2
  w₀ : g.w₀ = g.bound_n_H + g.A₂ + P.I₂
  p : g.p = g.bound_n_H + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + P.l + 1
  R : g.R = g.bound_n_H + 26 * g.A₁ + 1023 * g.A₂ + 1022 * P.I₂ + P.l + 485 * g.ζ + 1
  Ω : g.Ω = g.bound_n_H + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 2
  T' : P.T' = g.bound_n_H + 3 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 465 * g.ζ + 2
  T : P.T = g.bound_n_H + 3 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 3 * P.l + 465 * g.ζ + 3
  s₁ : g.s₁ = 2 * g.bound_n_H + 4 * g.A₁ + 2046 * g.A₂ + 2046 * P.I₂ + 4 * P.l + 929 * g.ζ + 4
  s₂ : g.s₂ = 2 * g.bound_n_H + 5 * g.A₁ + 1023 * g.A₂ + 1024 * P.I₂ + 5 * P.l + 929 * g.ζ + 5
  b : P.b = 10 * g.ζ
  p_adic_field_data : P.p_adic_field_data = g.ζ
  q₁ : P.q₁ = g.μ
  d : P.d = 2042 * g.A₂ + 2042 * P.I₂
  tower_function_growth_tower_construction : P.tower_function_growth_tower_construction = P.kt
  order : 10000 ≤ g.ν ∧ 10000 * g.ν ≤ g.ζ ∧ 466 * g.ζ ≤ g.A₁ ∧ P.I₂ = 24 * g.A₁ + 486 * g.ζ ∧ P.I₂ ≤ g.A₂ ∧
    g.τ = 1022 * g.A₂ + 1021 * P.I₂ + g.ζ ∧ 1040 * g.τ ≤ P.l ∧ 10 * P.l ≤ g.μ ∧ 10000 * g.μ ≤ P.ceil_t_pow ∧
    g.bound_n_H + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 2 = 10 * P.ceil_t_pow

theorem Choice.flat {k : natural_params_struct} {pair_four_eq_neg_2 : extended_params_struct} {P : solution_data_main_conjecture_and_valuation_frame} {g : guide_parameters} (h : Choice k pair_four_eq_neg_2 P g) : Flat P g := by
  have l := h.lin
  have Γ := l.Γ
  have I₁ : P.I₁ = 466 * g.ζ := by rw [l.I₁, Γ]; ring
  have I₂ : P.I₂ = 24 * g.A₁ + 486 * g.ζ := by rw [l.I₂, l.α₀, Γ]; ring
  have l₂ : P.l₂ = 1021 * g.A₂ + 1021 * P.I₂ := by rw [l.l₂]; ring
  have Ω : g.Ω = g.bound_n_H + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 2 := by rw [l.Ω, l.p, l.w₀, l₂]; ring
  have T' : P.T' = g.bound_n_H + 3 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 465 * g.ζ + 2 := by rw [l.T', Ω, Γ]; ring
  obtain ⟨one_le_I1, three_le_two_pow_I1, one_le_Co_choice_cardinality_bounds_2, K_Co_le, n0_pow3_le_no, no_divides_two_pow⟩ := h.sc.order
  obtain ⟨t1, t2⟩ := h.sc.kt
  refine ⟨Γ, I₁, l.α₀, l₂, ?_, ?_, l.w₀, ?_, ?_, Ω, T', ?_, ?_, ?_, l.b, l.p_adic_field_data, l.q₁, ?_, l.tower_function_growth_tower_construction, one_le_I1, three_le_two_pow_I1, I₁ ▸ one_le_Co_choice_cardinality_bounds_2, I₂, K_Co_le,
    ?_, l.l ▸ Nat.le_add_right .., n0_pow3_le_no, by omega, Ω ▸ no_divides_two_pow⟩
  · rw [l.T₂]; ring
  · rw [l.Λ, l.T₂, l₂]; ring
  · rw [l.p, l.w₀, l₂]; ring
  · rw [l.R, l.w₀, l₂, l.α₀]; ring
  · rw [solution_data_main_conjecture_and_valuation_frame.T, T']; ring
  · rw [l.s₁, Ω, l.p, l.w₀, l₂, Γ]; ring
  · rw [l.s₂, solution_data_main_conjecture_and_valuation_frame.T, T', Γ]; ring
  · rw [l.d, l₂]; ring
  · rw [l.τ, l₂]; ring

macro "eval_at_s_eq_eval_at_t_plus_offset " h:ident : tactic => `(tactic|
  (have lin := Choice.lin $h
   have fl := Choice.flat $h
   try simp only [max_add, add_max, mul_max, max_le_iff, max_lt_iff, lin.A₁, lin.A₂, lin.w] at *
   try simp only [fl.Γ, fl.I₁, fl.α₀, fl.l₂, fl.T₂, fl.Λ, fl.w₀, fl.p, fl.R, fl.Ω, fl.T', fl.T, fl.s₁, fl.s₂, fl.b,
     fl.p_adic_field_data, fl.q₁, fl.d, fl.tower_function_growth_tower_construction] at *
   have order := fl.order
   repeat' apply And.intro
   all_goals omega))
macro "closest_predecessor_le_index " h:ident : tactic => `(tactic|
  ((with_reducible first | apply le_of_log_le_log | apply lt_of_log_lt_log); (· mono_tactic); (· h_proximity_mono); (· clear * - $h; eval_at_s_eq_eval_at_t_plus_offset $h)))
macro "ad_iterate_step_membership " h:ident : tactic => `(tactic| (apply le_pow_two.mono; (· mono_tactic); (· clear * - $h; eval_at_s_eq_eval_at_t_plus_offset $h)))
macro "macro_name_2 " h:ident : tactic => `(tactic| (apply ge_pow_two.mono; (· h_proximity_mono); (· clear * - $h; eval_at_s_eq_eval_at_t_plus_offset $h)))

end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
