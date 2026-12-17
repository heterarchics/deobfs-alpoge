module
public import Mathlib
public import Proofs.asymptotic_product_bound
public import Proofs.asymptotic_parameters
public import Proofs.growth_threshold_bounds
public import Proofs.exponential_threshold_bounds
public import Proofs.exp_log_inequalities
public import Proofs.power_two_threshold
public import Proofs.threshold_size_constraints
public import Proofs.asymptotic_poly_inequality
public import Proofs.analytic_inequality_chain
public import Proofs.iterative_decay_estimates
public import Proofs.power_sieve_inequalities

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework

def power_exponent_neg_one_third_pow_nine (T : ℝ) : ℝ := T ^ (-((1 / 3 : ℝ) ^ 9))

structure parameter_constraints_construction_threshold_bounds_2 (c : ℕ) (Θ T h Y η : ℝ) (n M : ℕ) : Prop where
  ge : 100 ≤ Θ
  pow_le : Θ ^ c ≤ T
  names : (M : ℝ) ≤ Θ
  eta : η⁻¹ ≤ Θ
  param_b_n_k_product : n * Real.log Y ≤ Θ
  hT : Real.log (h * T) ≤ Θ
  coeff_at_shifted_index : 0 < η
  eta_le_s_neg_three : η ≤ 1 / 10000
  h_threshold_8 : 2 ≤ n

def sqrt_N0_kappa_times_o_plus_T_pow (N₀ κ : ℕ) (T o : ℝ) : ℝ := Real.sqrt (N₀ * κ) * o + T ^ (-(9 / 10 : ℝ))

def C_r2_times_combined_plus_T_pow (C : ℝ) (r N₀ κ : ℕ) (T o : ℝ) : ℝ := C * r ^ 2 * sqrt_N0_kappa_times_o_plus_T_pow N₀ κ T o + T ^ (-(9 / 10 : ℝ))

def sqrt_Nprime_times_scaled_bound (C : ℝ) (r N₀ κ N' : ℕ) (T o : ℝ) : ℝ :=
  Real.sqrt N' * (C_r2_times_combined_plus_T_pow C r N₀ κ T o + 2 * T ^ (-(9 / 10 : ℝ)))

def C_eps_plus_T_pow_plus_r2_term_plus_exp (C A : ℝ) (r N₀ κ : ℕ) (h_witness_76 T o ε : ℝ) : ℝ :=
  C * (C * ε + power_exponent_neg_one_third_pow_nine T) + C * r ^ 2 * sqrt_N0_kappa_times_o_plus_T_pow N₀ κ T o + h_witness_76 ^ (-A)

def C_times_plus_T_pow (C A : ℝ) (r N₀ κ : ℕ) (h_witness_76 T o ε : ℝ) : ℝ := C * (C_eps_plus_T_pow_plus_r2_term_plus_exp C A r N₀ κ h_witness_76 T o ε + power_exponent_neg_one_third_pow_nine T)

def C_times_triple_nested_bound (C A : ℝ) (r N₀ κ : ℕ) (h_witness_76 T o δ : ℝ) : ℝ :=
  C * (C * (C * δ + power_exponent_neg_one_third_pow_nine T) + C * r ^ 2 * sqrt_N0_kappa_times_o_plus_T_pow N₀ κ T o + h_witness_76 ^ (-A) + power_exponent_neg_one_third_pow_nine T)

def C_times_cubic_r3_sqrt_bound (C A₁ : ℝ) (r N₀ κ : ℕ) (x T o : ℝ) : ℝ :=
  C * (C * r ^ 3 * Real.sqrt (x ^ (-A₁)) + C * r ^ 2 * sqrt_N0_kappa_times_o_plus_T_pow N₀ κ T o + power_exponent_neg_one_third_pow_nine T + C / T + power_exponent_neg_one_third_pow_nine T)

def X₁ (C : ℝ) (n m r side : ℕ) (E ε : ℝ) : ℝ :=
  C * ((m + 1) / (r + 1)) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)

def C_times_X_plus_n2 (C : ℝ) (n : ℕ) (X : ℝ) : ℝ := C * (X + n ^ 2)

structure main_parametric_constraints (C galois_orbit_finiteness_2 A A₁ cp : ℝ) (c : ℕ) (x η : ℝ) (n m r L side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N'' : ℕ)
    (k₀ : ℤ) (hp_decomp h_witness_76 subgroup_exists real_param T h Y E ρ o ε U δ : ℝ) : Prop where
  h_x_at_least_one : 1 ≤ x
  sc_T_lower_bound : 100 ≤ T
  t_pow_le_h : 1 ≤ h
  clog : c * Real.log (h * T) ≤ n / 100
  log_growth_bound : c * Real.log T ≤ T ^ (1 / 1000 : ℝ) / 20
  r_lower_bound_2 : 1 ≤ r
  rank_bound_by_U : r < m
  equiv_mul_right_x : cp * m ≤ 3 * r
  m_leq_D_n : m ≤ n
  x_power_bound : x ^ (-A₁) ≤ 1 / 10
  kappa_threshold : κ = ⌈(x ^ (-A₁))⁻¹ ^ 2⌉₊
  k_nonpositive : k₀ ≤ 0
  cone_pos : 1 ≤ N₀
  param_constraints_threshold : parameter_constraints_construction_threshold_bounds_2 c hp_decomp T h Y η n (L * (m + 1))
  n_at_least_eight : hp_decomp ^ 25 ≤ (N₀ * κ : ℕ)
  lattice_norm_exp_bound : ((N₀ * κ : ℕ) : ℝ) ≤ T ^ (1 / 2000 : ℝ)
  h_log_bound_17 : side * Real.log 2 ≤ hp_decomp
  term_yilrfv : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ side
  eta_bound_3 : η ≤ (side * Real.log 2) ^ (-3 : ℝ)
  recursive_polynomial_evaluation_main_implication_chain_2 : ((N₀ * κ : ℕ) : ℝ) * (h * (L * (m + 1)) * (m * (side * Real.log 2)) + h * (L * (m + 1)) * E) ≤ h * T / 4
  h_degree_bound_25 : ρ ≤ hp_decomp
  epsilon_upper_bound_one_over_hundred : ε ≤ 1 / 4
  bound_20beta_times_pow : o ≤ T ^ (-(6 / 10 : ℝ))
  U_at_least_100 : T ^ (1 / 1000 : ℝ) / 10 ≤ U
  upper_monotone_in_level : U ≤ T ^ (1 / 1000 : ℝ) / 2
  param_constraint_bound : parameter_constraints_construction_threshold_bounds_2 c h_witness_76 T h Y η n (L * (r + 1) * N₀ * κ)
  c_le_bound_2 : C ≤ h_witness_76
  x_lower_bound : (x ^ (-A₁))⁻¹ ≤ h_witness_76
  side_eq : side ≤ eq' + 4 * n
  param_constraint_2 : (2 : ℝ) ^ eq' * 3 ^ r * (r + 1) * T ^ 10 ≤ 2 ^ side
  log_two_bound_4 : side * Real.log 2 ≤ h_witness_76
  param_constraint_4 : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ eq'
  e1_2 : (2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c) ≤ 2 ^ eq'
  param_constraint : (C / x ^ (-A₁)) ^ (2 * r) * T ^ c ≤ 2 ^ e₁
  h_y_n_bound : Y ^ n * (h * T) ^ c ≤ 2 ^ e₁
  R₁ : hp_decomp ^ C * (N₀ * κ : ℕ) ≤ h_witness_76
  D₁ : h * (L * (r + 1) * N₀ * κ) * m * (side * Real.log 2) +
      h * (L * (r + 1) * N₀ * κ) * X₁ C n m r side E ε ≤ h * T
  sqrt_kappa_bound : sqrt_N0_kappa_times_o_plus_T_pow N₀ κ T o ≤ T ^ (-(6 / 10 : ℝ))
  epsilon_constraint : C * ε + power_exponent_neg_one_third_pow_nine T ≤ 1
  log_gap_lower_bound : T ^ (1 / 1000 : ℝ) / 10 ≤ U - side * Real.log 2 - c * Real.log T
  threshold_bound_3 : parameter_constraints_construction_threshold_bounds_2 c subgroup_exists T h Y η n (L * (r + 1) * N₀ * κ * (r + 1))
  exp_decay_bound : Real.exp (-(k₀ * η)) ≤ subgroup_exists
  pow_bound_4 : subgroup_exists ^ (25 * C) ≤ N'
  N'_le : (N' : ℝ) ≤ T ^ (1 / 2000 : ℝ)
  power_bound_inequality_2 : (2 : ℝ) ^ e₁ * T ^ 10 ≤ 2 ^ eq'
  power_bound_15 : (2 : ℝ) ^ eq₂ * T ^ 10 ≤ 2 ^ eq'
  h_pow_bound_32 : (2 : ℝ) ^ e₁' * T ^ 10 ≤ 2 ^ e₁
  param_constraint_3 : (2 : ℝ) ^ e₁' * T ^ 10 ≤ 2 ^ eq₂
  parametric_constraint_2 : (2 : ℝ) ^ e₃ * T ^ 10 ≤ 2 ^ e₁'
  sieve_weight_bound_2 : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ e₃
  eq_le_eq_add_n : eq' ≤ eq₂ + n
  log_two_le_bound : eq' * Real.log 2 ≤ subgroup_exists
  eta_bound_5 : η ≤ (eq' * Real.log 2) ^ (-3 : ℝ)
  R₂ : h_witness_76 ^ C ≤ subgroup_exists
  D₂ : (N' : ℝ) * (h * (L * (r + 1) * N₀ * κ * (r + 1)) * m * (eq' * Real.log 2) +
      h * (L * (r + 1) * N₀ * κ * (r + 1)) * C_times_X_plus_n2 C n (X₁ C n m r side E ε) + T ^ c) ≤ h * T / 2
  combined_bound : C_r2_times_combined_plus_T_pow C r N₀ κ T o ≤ T ^ (-(6 / 10 : ℝ)) / 2
  weighted_degree_bound_valuation_degree_coefficient_bounds : C_eps_plus_T_pow_plus_r2_term_plus_exp C A r N₀ κ h_witness_76 T o ε ≤ 1 / 4
  parametric_constraint_5 : C_eps_plus_T_pow_plus_r2_term_plus_exp C A r N₀ κ h_witness_76 T o ε * n * (eq' * Real.log 2) ^ 2 ≤ n ^ 2
  parametric_bound_2 : T ^ (1 / 1000 : ℝ) / 5 ≤ U - side * Real.log 2 - C * n - 2 * c * Real.log T
  t_upper_bound_2 : (120 : ℝ) ≤ T ^ (1 / 100 : ℝ)
  threshold_bound_7 : parameter_constraints_construction_threshold_bounds_2 c real_param T h Y η n (L * (r + 1) * N₀ * κ * N' * (r + 1))
  exp_bound_6 : Real.exp (-(k₀ * η)) ≤ real_param
  pow_t_leq_pow_e : (2 : ℝ) ^ e₃ * T ^ 10 ≤ 2 ^ eq₂
  h_size_bound_8 : Y ^ n * (h * T) ^ c ≤ 2 ^ e₃
  log_two_bound : eq₂ * Real.log 2 ≤ real_param
  R₃ : subgroup_exists ^ C * N' ≤ real_param
  D₃ : h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * m * (eq₂ * Real.log 2) +
      h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * C_times_X_plus_n2 C n (C_times_X_plus_n2 C n (X₁ C n m r side E ε)) ≤ h * T
  h_param_constraint_2 : (10 * (subgroup_exists ^ C * N') + real_param ^ C) ^ 2 ≤ N''
  h_npp_le_t : (N'' : ℝ) ≤ T
  parametric_constraint : (N'' : ℝ) * (10 * (h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * m * (eq₂ * Real.log 2) +
      h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * C_times_X_plus_n2 C n (C_times_X_plus_n2 C n (X₁ C n m r side E ε)) + T ^ c)) ≤
      h * T ^ 2 / 10 ^ 9
  sqrt_bound_9 : sqrt_Nprime_times_scaled_bound C r N₀ κ N' T o ≤ T ^ (-(6 / 10 : ℝ))
  c_times_t_le_one : C_times_plus_T_pow C A r N₀ κ h_witness_76 T o ε ≤ 1
  u_upper_bound : T ^ (1 / 1000 : ℝ) / 10 ≤ U - side * Real.log 2 - C * n - eq' * Real.log 2 - 3 * c * Real.log T
  parametric_bound : C * N' * (100 + subgroup_exists ^ C) ≤ T ^ (1 / 100 : ℝ)
  height_bound_5 : C * (C_times_X_plus_n2 C n (C_times_X_plus_n2 C n (X₁ C n m r side E ε)) + 1) ≤ galois_orbit_finiteness_2 * (E + n ^ 2)
  sqrt_log_bound : C * Real.sqrt (r + 1) * Real.log T ≤ x
  h_sqrt_bound_3 : 10 * Real.sqrt N'' * (sqrt_Nprime_times_scaled_bound C r N₀ κ N' T o + T ^ (-(9 / 10 : ℝ))) ≤ T ^ (-(13 / 20 : ℝ))
  sieve_degree_constraint : C ^ 2 * (r + 1) ≤ galois_orbit_finiteness_2 * r
  h_ineq : U / 2 ≤ U - side * Real.log 2 - C * n - eq' * Real.log 2 - C * r - 4 * c * Real.log T
  h_convexity_bound : 10 * C_times_triple_nested_bound C A r N₀ κ h_witness_76 T o δ + power_exponent_neg_one_third_pow_nine T ≤ galois_orbit_finiteness_2 * δ + x ^ (-(A₁ / 3))
  cubic_r3_bound : C * C_times_cubic_r3_sqrt_bound C A₁ r N₀ κ x T o + C * (C * N' * (C / T)) + power_exponent_neg_one_third_pow_nine T ≤ x ^ (-(A₁ / 3))
  h_param_bound_9 : N'' * (10 * (C * N' * (100 + subgroup_exists ^ C)) + 300) ≤ T ^ (1 / 100 : ℝ)
  parametric_constraint_3 : 10 * N'' * (C * N' * (C / T)) ≤ T ^ (-(1 / 2 : ℝ))
  parametric_constraint_4 : 10 * C_times_plus_T_pow C A r N₀ κ h_witness_76 T o ε + power_exponent_neg_one_third_pow_nine T ≤ galois_orbit_finiteness_2 * ε + x ^ (-(A₁ / 3))

theorem parameter_constraints_construction_threshold_bounds_2.implies_main_existence_framework_2 {c : ℕ} {Θ T h Y η : ℝ} {n M : ℕ} (hS : construction_threshold_bounds.parameter_constraints_construction_threshold_bounds_2 c Θ T h Y η n M) :
    parameter_constraints_construction_threshold_bounds_2 c Θ T h Y η n M :=
  ⟨hS.ge, hS.pow_le, hS.names, hS.eta, hS.param_b_n_k_product, hS.hT, hS.coeff_at_shifted_index, hS.eta_le_s_neg_three, hS.h_threshold_8⟩

theorem main_existence_theorem_main_existence_framework_2_2 : ∀ C : ℝ, 1 ≤ C → ∀ cp : ℝ, 0 < cp → ∃ galois_orbit_finiteness_2 : ℝ, 1 ≤ galois_orbit_finiteness_2 ∧
    ∀ ϑ A₁ : ℝ, 0 < ϑ → 20 ≤ A₁ → ∀ c₀ : ℕ, ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ), c₀ ≤ c ∧ ∀ B : ℝ, ∃ x₀ : ℝ, 1 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-(4 : ℝ)) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ m : ℕ, cp * n ≤ m → m ≤ n →
    ∀ L : ℕ, 1 ≤ L → (L : ℝ) ≤ x ^ a → ∀ side : ℕ, n * Real.log x ^ 3 ≤ side → (side : ℝ) ≤ 2 * n * Real.log x ^ 3 →
    ∃ (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (hp_decomp h_witness_76 subgroup_exists real_param : ℝ),
      1 ≤ N₀ * κ * N' * N'' ∧ ((N₀ * κ * N' * N'' : ℕ) : ℝ) ≤ x ^ a' ∧ e₃ ≤ eq₂ ∧ eq₂ ≤ side ∧
      (side : ℝ) - eq₂ ≤ galois_orbit_finiteness_2 * n ∧ (eq₂ : ℝ) - e₃ ≤ galois_orbit_finiteness_2 * n ∧
    ∀ T h Y E ρ o ε U δ : ℝ, x ^ c ≤ T → T ^ c ≤ h → c * Real.log (h * T) ≤ B * Real.log x →
      Real.log Y ≤ B * Real.log x → 1 ≤ Y → 0 ≤ E → E ≤ (n : ℝ) ^ 3 → ρ ≤ x ^ a →
      0 ≤ o → o ≤ T ^ (-(7 / 10 : ℝ)) → 0 ≤ ε → ε ≤ (n : ℝ) ^ (-(2 : ℝ)) → 0 ≤ δ →
      T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ T ^ (1 / 1000 : ℝ) / 2 →
      main_parametric_constraints C galois_orbit_finiteness_2 (A₁ + 4) A₁ cp c₀ x η n m ⌊cp * m / 2⌋₊ L side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N''
        ⌊Real.log (x ^ (-A₁)) / η⌋ hp_decomp h_witness_76 subgroup_exists real_param T h Y E ρ o ε U δ := by
  intro C hC cp hcp
  have h_c_sq_bound : (0 : ℝ) ≤ construction_threshold_bounds.four_element_fin_vector C := Nat.cast_nonneg _
  have h_prod_min_pos : 0 ≤ 100 * C ^ 4 * (1 + 1 / cp) := by positivity
  refine ⟨construction_threshold_bounds.polynomial_logarithmic_cost_expression C cp, by unfold construction_threshold_bounds.polynomial_logarithmic_cost_expression; linarith, ?_⟩
  intro ϑ A₁ h_threshold_pos hA₁ c₀ a
  obtain ⟨threshold_bound_witness, h_main_6⟩ := construction_threshold_bounds.asymptotic_parameter_existence C cp ϑ A₁ a c₀
  obtain ⟨h_threshold_bound_4, h_threshold_bounds⟩ := construction_threshold_bounds.existence_of_threshold_with_four_bounds C cp ϑ A₁ a c₀
  obtain ⟨h_threshold_5, h_threshold_7⟩ := construction_threshold_bounds.threshold_existence_with_bounds C cp ϑ A₁ a c₀
  obtain ⟨h_threshold_bound_5, h_side_bound_result⟩ := construction_threshold_bounds.existence_of_side_bound C cp ϑ A₁ a c₀
  obtain ⟨h_threshold_bound_3, h_power_bounds_2⟩ := construction_threshold_bounds.existence_of_threshold_with_power_bounds C cp ϑ A₁ a c₀
  obtain ⟨threshold_existence_3, h_threshold_bound_2⟩ := construction_threshold_bounds.existence_of_threshold_with_size_constraints C cp ϑ A₁ a c₀
  obtain ⟨h_bound_result_4, h_bound_14⟩ := construction_threshold_bounds.asymptotic_polynomial_bound_construction_threshold_bounds C cp ϑ A₁ a c₀
  obtain ⟨h_main_ineq_3, parameter_constraints_main⟩ := construction_threshold_bounds.main_inequality_chain_construction_threshold_bounds C cp ϑ A₁ a c₀
  obtain ⟨h_decay_bound_13, h_decay_estimate⟩ := construction_threshold_bounds.main_decay_estimate_construction_threshold_bounds C cp ϑ A₁ a c₀
  obtain ⟨h_sieve_param_3, param_bound_2⟩ := construction_threshold_bounds.sieve_param_existence C cp ϑ A₁ a c₀
  obtain ⟨h_asymptotic_bound, asymptotic_bound⟩ := construction_threshold_bounds.asymptotic_product_bound C cp ϑ A₁ a
  refine ⟨construction_threshold_bounds.log_scale_factor C A₁ a, c₀ + threshold_bound_witness + h_threshold_bound_4 + h_threshold_5 + h_threshold_bound_5 + h_threshold_bound_3 + threshold_existence_3 + h_bound_result_4 + h_main_ineq_3 + h_decay_bound_13 + h_sieve_param_3, by omega, ?_⟩
  intro B
  obtain ⟨h_decomp_11, h_b_bound_2⟩ := h_main_6 (c₀ + threshold_bound_witness + h_threshold_bound_4 + h_threshold_5 + h_threshold_bound_5 + h_threshold_bound_3 + threshold_existence_3 + h_bound_result_4 + h_main_ineq_3 + h_decay_bound_13 + h_sieve_param_3) (by omega) B
  obtain ⟨val_2, h_second_component_2⟩ := h_threshold_bounds (c₀ + threshold_bound_witness + h_threshold_bound_4 + h_threshold_5 + h_threshold_bound_5 + h_threshold_bound_3 + threshold_existence_3 + h_bound_result_4 + h_main_ineq_3 + h_decay_bound_13 + h_sieve_param_3) (by omega) B
  obtain ⟨omega_bound_3, omega_bound_result⟩ := h_threshold_7 (c₀ + threshold_bound_witness + h_threshold_bound_4 + h_threshold_5 + h_threshold_bound_5 + h_threshold_bound_3 + threshold_existence_3 + h_bound_result_4 + h_main_ineq_3 + h_decay_bound_13 + h_sieve_param_3) (by omega) B
  obtain ⟨h_decomposition_6, h_remainder_3⟩ := h_side_bound_result (c₀ + threshold_bound_witness + h_threshold_bound_4 + h_threshold_5 + h_threshold_bound_5 + h_threshold_bound_3 + threshold_existence_3 + h_bound_result_4 + h_main_ineq_3 + h_decay_bound_13 + h_sieve_param_3) (by omega) B
  obtain ⟨h_obtain_pair, h_obtain_pair_2⟩ := h_power_bounds_2 (c₀ + threshold_bound_witness + h_threshold_bound_4 + h_threshold_5 + h_threshold_bound_5 + h_threshold_bound_3 + threshold_existence_3 + h_bound_result_4 + h_main_ineq_3 + h_decay_bound_13 + h_sieve_param_3) (by omega) B
  obtain ⟨obtain_pair_2, h_sum_bound_7⟩ := h_threshold_bound_2 (c₀ + threshold_bound_witness + h_threshold_bound_4 + h_threshold_5 + h_threshold_bound_5 + h_threshold_bound_3 + threshold_existence_3 + h_bound_result_4 + h_main_ineq_3 + h_decay_bound_13 + h_sieve_param_3) (by omega) B
  obtain ⟨w_remainder, h_sum_bound_12⟩ := h_bound_14 (c₀ + threshold_bound_witness + h_threshold_bound_4 + h_threshold_5 + h_threshold_bound_5 + h_threshold_bound_3 + threshold_existence_3 + h_bound_result_4 + h_main_ineq_3 + h_decay_bound_13 + h_sieve_param_3) (by omega) B
  obtain ⟨h_sum_bound_18, h_bound_63⟩ := parameter_constraints_main (c₀ + threshold_bound_witness + h_threshold_bound_4 + h_threshold_5 + h_threshold_bound_5 + h_threshold_bound_3 + threshold_existence_3 + h_bound_result_4 + h_main_ineq_3 + h_decay_bound_13 + h_sieve_param_3) (by omega) B
  obtain ⟨omega_decompose_2, h_sum_bound_29⟩ := h_decay_estimate (c₀ + threshold_bound_witness + h_threshold_bound_4 + h_threshold_5 + h_threshold_bound_5 + h_threshold_bound_3 + threshold_existence_3 + h_bound_result_4 + h_main_ineq_3 + h_decay_bound_13 + h_sieve_param_3) (by omega) B
  obtain ⟨omega_decompose, h_remainder_8⟩ := param_bound_2 (c₀ + threshold_bound_witness + h_threshold_bound_4 + h_threshold_5 + h_threshold_bound_5 + h_threshold_bound_3 + threshold_existence_3 + h_bound_result_4 + h_main_ineq_3 + h_decay_bound_13 + h_sieve_param_3) (by omega) B
  refine ⟨1 + |h_asymptotic_bound| + |h_decomp_11| + |val_2| + |omega_bound_3| + |h_decomposition_6| + |h_obtain_pair| + |obtain_pair_2| + |w_remainder| + |h_sum_bound_18| + |omega_decompose_2| + |omega_decompose|, ?_, ?_⟩
  · linarith [abs_nonneg h_asymptotic_bound, abs_nonneg h_decomp_11, abs_nonneg val_2, abs_nonneg omega_bound_3, abs_nonneg h_decomposition_6, abs_nonneg h_obtain_pair, abs_nonneg obtain_pair_2, abs_nonneg w_remainder, abs_nonneg h_sum_bound_18, abs_nonneg omega_decompose_2, abs_nonneg omega_decompose]
  intro x hx η hη₁ hη₂ n hn₁ hn₂ m hm₁ hm₂ L hL₁ hL₂ side hs₁ hs₂
  have habs : ∀ y : ℝ, 0 ≤ |y| := fun y => abs_nonneg y
  have hx' : 1 + |h_asymptotic_bound| + |h_decomp_11| + |val_2| + |omega_bound_3| + |h_decomposition_6| + |h_obtain_pair| + |obtain_pair_2| + |w_remainder| + |h_sum_bound_18| + |omega_decompose_2| + |omega_decompose| ≤ x := hx
  have hx1 : 1 ≤ x := by linarith [habs h_asymptotic_bound, habs h_decomp_11, habs val_2, habs omega_bound_3, habs h_decomposition_6, habs h_obtain_pair, habs obtain_pair_2, habs w_remainder, habs h_sum_bound_18, habs omega_decompose_2, habs omega_decompose]
  have H0 : construction_threshold_bounds.parameter_constraints_construction_threshold_bounds_3 C cp ϑ A₁ a x η n m L side :=
    ⟨hC, hcp, h_threshold_pos, hA₁, hx1, hη₁, hη₂, hn₁, hn₂, hm₁, hm₂, hL₁, hL₂, hs₁, hs₂⟩
  obtain ⟨hP1, hP2⟩ := asymptotic_bound x (by linarith [le_abs_self h_asymptotic_bound, habs h_asymptotic_bound, habs h_decomp_11, habs val_2, habs omega_bound_3, habs h_decomposition_6, habs h_obtain_pair, habs obtain_pair_2, habs w_remainder, habs h_sum_bound_18, habs omega_decompose_2, habs omega_decompose]) η n m L side H0
  refine ⟨construction_threshold_bounds.power_25_ceil a x, construction_threshold_bounds.f_i A₁ x, construction_threshold_bounds.scaled_power_ceil C A₁ a x, construction_threshold_bounds.composite_ceil C A₁ a x, side - 4 * n,
    side - 4 * n - construction_threshold_bounds.four_element_fin_vector C * n, side - 4 * n - construction_threshold_bounds.four_element_fin_vector C * n - n, side - 4 * n - n,
    side - 4 * n - construction_threshold_bounds.four_element_fin_vector C * n - n - n, construction_threshold_bounds.power_with_clamped_exponent a x, construction_threshold_bounds.iterated_power_one C A₁ a x, construction_threshold_bounds.iterated_power_two C A₁ a x,
    construction_threshold_bounds.iterated_power_three C A₁ a x, hP1, hP2, ?_, ?_, ?_, ?_, ?_⟩
  · generalize construction_threshold_bounds.four_element_fin_vector C * n = k
    omega
  · omega
  · have hle : side ≤ side - 4 * n - n + 5 * n := by omega
    have hle' : (side : ℝ) ≤ ((side - 4 * n - n : ℕ) : ℝ) + 5 * n := by exact_mod_cast hle
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hcf : (5 : ℝ) ≤ construction_threshold_bounds.polynomial_logarithmic_cost_expression C cp := by unfold construction_threshold_bounds.polynomial_logarithmic_cost_expression; linarith
    nlinarith
  · have hle : side - 4 * n - n ≤ side - 4 * n - construction_threshold_bounds.four_element_fin_vector C * n - n - n + (construction_threshold_bounds.four_element_fin_vector C * n + n) := by
      generalize construction_threshold_bounds.four_element_fin_vector C * n = k
      omega
    have hle' : ((side - 4 * n - n : ℕ) : ℝ) ≤ ((side - 4 * n - construction_threshold_bounds.four_element_fin_vector C * n - n - n : ℕ) : ℝ) +
        (construction_threshold_bounds.four_element_fin_vector C * n + n) := by exact_mod_cast hle
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hcf : (construction_threshold_bounds.four_element_fin_vector C : ℝ) + 1 ≤ construction_threshold_bounds.polynomial_logarithmic_cost_expression C cp := by unfold construction_threshold_bounds.polynomial_logarithmic_cost_expression; linarith
    nlinarith
  intro T h Y E ρ o ε U δ hT hh h_mem_t hY pos_def_preserved h_disjoint_surj_4 hE hρ h_basic_proj ho hε₀ hε hδ hU₁ hU₂
  have W : construction_threshold_bounds.derived_quantities C cp A₁ a x η n m side (construction_threshold_bounds.polynomial_logarithmic_cost_expression C cp) (A₁ + 4) ⌊cp * m / 2⌋₊
      ⌊Real.log (x ^ (-A₁)) / η⌋ (construction_threshold_bounds.power_25_ceil a x) (construction_threshold_bounds.f_i A₁ x) (construction_threshold_bounds.scaled_power_ceil C A₁ a x)
      (construction_threshold_bounds.composite_ceil C A₁ a x) (side - 4 * n) (side - 4 * n - construction_threshold_bounds.four_element_fin_vector C * n)
      (side - 4 * n - construction_threshold_bounds.four_element_fin_vector C * n - n) (side - 4 * n - n) (side - 4 * n - construction_threshold_bounds.four_element_fin_vector C * n - n - n)
      (construction_threshold_bounds.power_with_clamped_exponent a x) (construction_threshold_bounds.iterated_power_one C A₁ a x) (construction_threshold_bounds.iterated_power_two C A₁ a x) (construction_threshold_bounds.iterated_power_three C A₁ a x) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have good_set_abc_polynomial_construction : construction_threshold_bounds.auxiliary_constraints (c₀ + threshold_bound_witness + h_threshold_bound_4 + h_threshold_5 + h_threshold_bound_5 + h_threshold_bound_3 + threshold_existence_3 + h_bound_result_4 + h_main_ineq_3 + h_decay_bound_13 + h_sieve_param_3) B x a n T h Y E ρ o ε U δ :=
    ⟨hT, hh, h_mem_t, hY, pos_def_preserved, h_disjoint_surj_4, hE, hρ, h_basic_proj, ho, hε₀, hε, hδ, hU₁, hU₂⟩
  have hle : ∀ y : ℝ, y ≤ 1 + |h_asymptotic_bound| + |h_decomp_11| + |val_2| + |omega_bound_3| + |h_decomposition_6| + |h_obtain_pair| + |obtain_pair_2| + |w_remainder| + |h_sum_bound_18| + |omega_decompose_2| + |omega_decompose| → y ≤ x := fun y hy => hy.trans hx'
  clear hx
  obtain ⟨h_obtained_10, h_obtained_11, obtain_component_2, h_large_tuple_2, h_component_6, h_4, term_farefj, h_decomp_component_5, h_large_tuple, h_last_component_17, h_remaining_20, term_ugznvs, h_decomp_tuple, h_obtained_data, h_tuple_component_6, h_remaining_37, h_remaining_25, obtain_result_7, tuple_component_3, h_obtain_3, large_obtain_bundle, obtain_tuple_component⟩ := h_b_bound_2 x (hle _ (by linarith [habs h_asymptotic_bound, habs h_decomp_11, habs val_2, habs omega_bound_3, habs h_decomposition_6, habs h_obtain_pair, habs obtain_pair_2, habs w_remainder, habs h_sum_bound_18, habs omega_decompose_2, habs omega_decompose, le_abs_self h_decomp_11])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ good_set_abc_polynomial_construction
  obtain ⟨h_decomp_3, h_obtain_component_2, h_obtained_4, h_last_component_14⟩ := h_second_component_2 x (hle _ (by linarith [habs h_asymptotic_bound, habs h_decomp_11, habs val_2, habs omega_bound_3, habs h_decomposition_6, habs h_obtain_pair, habs obtain_pair_2, habs w_remainder, habs h_sum_bound_18, habs omega_decompose_2, habs omega_decompose, le_abs_self val_2])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ good_set_abc_polynomial_construction
  obtain ⟨h_decomp_result_5, term_aypkyz, h_decomp_result_3, h_bound_111, h_abs_bound_5, term_hvcnbm, remaining_component_2, last_component_6, h_tuple_component_5, h_decomposition_4, h_witness_41, h_bound_32, h_extra_44, h_last_component_2⟩ := omega_bound_result x (hle _ (by linarith [habs h_asymptotic_bound, habs h_decomp_11, habs val_2, habs omega_bound_3, habs h_decomposition_6, habs h_obtain_pair, habs obtain_pair_2, habs w_remainder, habs h_sum_bound_18, habs omega_decompose_2, habs omega_decompose, le_abs_self omega_bound_3])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ good_set_abc_polynomial_construction
  obtain ⟨h_main_result_7, h_witness_34, h_obtained_component_4, h_witness_51, h_obtain_prop, h_obtained_component_2, h_result_7, h_witness_8_2, h_last_component_34⟩ := h_remainder_3 x (hle _ (by linarith [habs h_asymptotic_bound, habs h_decomp_11, habs val_2, habs omega_bound_3, habs h_decomposition_6, habs h_obtain_pair, habs obtain_pair_2, habs w_remainder, habs h_sum_bound_18, habs omega_decompose_2, habs omega_decompose, le_abs_self h_decomposition_6])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ good_set_abc_polynomial_construction
  obtain ⟨h_witness_tuple, h_second_component_15, h_third_component_8, witness_component_2, result_2, h_witness_42, h_coefficient, h_last_component_9, h_last_14⟩ := h_obtain_pair_2 x (hle _ (by linarith [habs h_asymptotic_bound, habs h_decomp_11, habs val_2, habs omega_bound_3, habs h_decomposition_6, habs h_obtain_pair, habs obtain_pair_2, habs w_remainder, habs h_sum_bound_18, habs omega_decompose_2, habs omega_decompose, le_abs_self h_obtain_pair])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ good_set_abc_polynomial_construction
  obtain ⟨term_mpwwca, h_obtained_tuple, obtain_tuple_3, term_arustj, h_fifth_component, h_last_component_43, h_bound_result, h_last_component_6⟩ := h_sum_bound_7 x (hle _ (by linarith [habs h_asymptotic_bound, habs h_decomp_11, habs val_2, habs omega_bound_3, habs h_decomposition_6, habs h_obtain_pair, habs obtain_pair_2, habs w_remainder, habs h_sum_bound_18, habs omega_decompose_2, habs omega_decompose, le_abs_self obtain_pair_2])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ good_set_abc_polynomial_construction
  obtain ⟨h_exists_4, h_bound_18, h_remainder_10⟩ := h_sum_bound_12 x (hle _ (by linarith [habs h_asymptotic_bound, habs h_decomp_11, habs val_2, habs omega_bound_3, habs h_decomposition_6, habs h_obtain_pair, habs obtain_pair_2, habs w_remainder, habs h_sum_bound_18, habs omega_decompose_2, habs omega_decompose, le_abs_self w_remainder])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ good_set_abc_polynomial_construction
  obtain ⟨obtain_tuple_4, h_20, h_bound_81, h_bound_37, h_final_bound_4⟩ := h_bound_63 x (hle _ (by linarith [habs h_asymptotic_bound, habs h_decomp_11, habs val_2, habs omega_bound_3, habs h_decomposition_6, habs h_obtain_pair, habs obtain_pair_2, habs w_remainder, habs h_sum_bound_18, habs omega_decompose_2, habs omega_decompose, le_abs_self h_sum_bound_18])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ good_set_abc_polynomial_construction
  obtain ⟨h_obtain_result_2, obtain_result, split_witness, h_fourth⟩ := h_sum_bound_29 x (hle _ (by linarith [habs h_asymptotic_bound, habs h_decomp_11, habs val_2, habs omega_bound_3, habs h_decomposition_6, habs h_obtain_pair, habs obtain_pair_2, habs w_remainder, habs h_sum_bound_18, habs omega_decompose_2, habs omega_decompose, le_abs_self omega_decompose_2])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ good_set_abc_polynomial_construction
  obtain ⟨h_tuple_4, term_ypavns, obtained_bound, h_bound_90, bound_component, h_last_obtain_2⟩ := h_remainder_8 x (hle _ (by linarith [habs h_asymptotic_bound, habs h_decomp_11, habs val_2, habs omega_bound_3, habs h_decomposition_6, habs h_obtain_pair, habs obtain_pair_2, habs w_remainder, habs h_sum_bound_18, habs omega_decompose_2, habs omega_decompose, le_abs_self omega_decompose])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ good_set_abc_polynomial_construction

  exact
    { h_x_at_least_one := h_obtained_10
      sc_T_lower_bound := h_obtained_11
      t_pow_le_h := obtain_component_2
      clog := h_large_tuple_2
      log_growth_bound := h_component_6
      r_lower_bound_2 := h_4
      rank_bound_by_U := term_farefj
      equiv_mul_right_x := h_decomp_component_5
      m_leq_D_n := h_large_tuple
      x_power_bound := h_last_component_17
      kappa_threshold := h_remaining_20
      k_nonpositive := term_ugznvs
      cone_pos := h_decomp_tuple
      param_constraints_threshold := parameter_constraints_construction_threshold_bounds_2.implies_main_existence_framework_2 h_decomp_3
      n_at_least_eight := h_decomp_result_5
      lattice_norm_exp_bound := term_mpwwca
      h_log_bound_17 := term_aypkyz
      term_yilrfv := h_main_result_7
      eta_bound_3 := h_witness_34
      recursive_polynomial_evaluation_main_implication_chain_2 := term_arustj
      h_degree_bound_25 := h_obtained_data
      epsilon_upper_bound_one_over_hundred := h_tuple_component_6
      bound_20beta_times_pow := h_remaining_37
      U_at_least_100 := h_remaining_25
      upper_monotone_in_level := obtain_result_7
      param_constraint_bound := parameter_constraints_construction_threshold_bounds_2.implies_main_existence_framework_2 h_obtain_component_2
      c_le_bound_2 := h_decomp_result_3
      x_lower_bound := h_bound_111
      side_eq := h_obtained_component_4
      param_constraint_2 := h_witness_51
      log_two_bound_4 := h_abs_bound_5
      param_constraint_4 := h_obtain_prop
      e1_2 := h_obtained_component_2
      param_constraint := h_result_7
      h_y_n_bound := h_witness_8_2
      R₁ := term_hvcnbm
      D₁ := h_fifth_component
      sqrt_kappa_bound := h_obtain_result_2
      epsilon_constraint := tuple_component_3
      log_gap_lower_bound := obtain_tuple_4
      threshold_bound_3 := parameter_constraints_construction_threshold_bounds_2.implies_main_existence_framework_2 h_obtained_4
      exp_decay_bound := remaining_component_2
      pow_bound_4 := last_component_6
      N'_le := h_obtained_tuple
      power_bound_inequality_2 := h_witness_tuple
      power_bound_15 := h_second_component_15
      h_pow_bound_32 := h_third_component_8
      param_constraint_3 := witness_component_2
      parametric_constraint_2 := result_2
      sieve_weight_bound_2 := h_witness_42
      eq_le_eq_add_n := h_coefficient
      log_two_le_bound := h_tuple_component_5
      eta_bound_5 := h_last_component_34
      R₂ := h_decomposition_4
      D₂ := h_exists_4
      combined_bound := obtain_result
      weighted_degree_bound_valuation_degree_coefficient_bounds := h_tuple_4
      parametric_constraint_5 := term_ypavns
      parametric_bound_2 := h_20
      t_upper_bound_2 := h_obtain_3
      threshold_bound_7 := parameter_constraints_construction_threshold_bounds_2.implies_main_existence_framework_2 h_last_component_14
      exp_bound_6 := h_witness_41
      pow_t_leq_pow_e := h_last_component_9
      h_size_bound_8 := h_last_14
      log_two_bound := h_bound_32
      R₃ := h_extra_44
      D₃ := h_bound_18
      h_param_constraint_2 := h_last_component_2
      h_npp_le_t := obtain_tuple_3
      parametric_constraint := h_remainder_10
      sqrt_bound_9 := split_witness
      c_times_t_le_one := obtained_bound
      u_upper_bound := h_bound_81
      parametric_bound := h_last_component_43
      height_bound_5 := h_final_bound_4
      sqrt_log_bound := obtain_tuple_component
      h_sqrt_bound_3 := h_fourth
      sieve_degree_constraint := large_obtain_bundle
      h_ineq := h_bound_37
      h_convexity_bound := bound_component
      cubic_r3_bound := h_last_obtain_2
      h_param_bound_9 := h_bound_result
      parametric_constraint_3 := h_last_component_6
      parametric_constraint_4 := h_bound_90 }

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework
