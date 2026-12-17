module
public import Mathlib

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework.construction_threshold_bounds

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


def four_element_fin_vector (C : ℝ) : ℕ := ⌈Real.logb 2 C⌉₊ + 3

def polynomial_logarithmic_cost_expression (C cp : ℝ) : ℝ := 100 * C ^ 4 * (1 + 1 / cp) + four_element_fin_vector C + 10

def max_a_four_plus_two (a : ℝ) : ℝ := max a 4 + 2

def ceil_t_pow (C A₁ : ℝ) : ℕ := ⌈C⌉₊ + 2 * ⌈A₁⌉₊ + 30

def power_with_clamped_exponent (a x : ℝ) : ℝ := x ^ max_a_four_plus_two a

def iterated_power_one (C A₁ a x : ℝ) : ℝ := power_with_clamped_exponent a x ^ ceil_t_pow C A₁

def iterated_power_two (C A₁ a x : ℝ) : ℝ := iterated_power_one C A₁ a x ^ ceil_t_pow C A₁

def iterated_power_three (C A₁ a x : ℝ) : ℝ := iterated_power_two C A₁ a x ^ (30 * ceil_t_pow C A₁)

def f_i (A₁ x : ℝ) : ℕ := ⌈(x ^ (-A₁))⁻¹ ^ 2⌉₊

def power_25_ceil (a x : ℝ) : ℕ := ⌈power_with_clamped_exponent a x ^ 25⌉₊

def scaled_power_ceil (C A₁ a x : ℝ) : ℕ := ⌈iterated_power_two C A₁ a x ^ (25 * C)⌉₊

def composite_ceil (C A₁ a x : ℝ) : ℕ := ⌈(10 * (iterated_power_two C A₁ a x ^ C * scaled_power_ceil C A₁ a x) + iterated_power_three C A₁ a x ^ C) ^ 2⌉₊

def log_scale_factor (C A₁ a : ℝ) : ℝ := 200 * C * max_a_four_plus_two a * (ceil_t_pow C A₁ : ℝ) ^ 3 + 2 * A₁ + 20

structure parameter_constraints_construction_threshold_bounds_3 (C cp ϑ A₁ a x η : ℝ) (n m L side : ℕ) : Prop where
  c_lower_bound_3 : 1 ≤ C
  cp_pos : 0 < cp
  theta_pos_4 : 0 < ϑ
  a1_lower_bound : 20 ≤ A₁
  h_x_at_least_one : 1 ≤ x
  eta_lower_bound_2 : x ^ (-a) ≤ η
  eta_bound_7 : η ≤ x ^ (-(4 : ℝ))
  h_threshold_8 : x ^ ϑ ≤ n
  n_le_two_en : (n : ℝ) ≤ x ^ (0.95 : ℝ)
  m_ge : cp * n ≤ m
  m_leq_D_n : m ≤ n
  h_lower_bound_l_2 : 1 ≤ L
  pointwise_bound : (L : ℝ) ≤ x ^ a
  log_cubed_le_side : n * Real.log x ^ 3 ≤ side
  distance_between_paths_sharing_a_bit_at_most_four : (side : ℝ) ≤ 2 * n * Real.log x ^ 3

structure auxiliary_constraints (mk_renaming_perm : ℕ) (B x a : ℝ) (n : ℕ) (T h Y E ρ o ε U δ : ℝ) : Prop where
  sc_T_lower_bound : x ^ mk_renaming_perm ≤ T
  t_pow_le_h : T ^ mk_renaming_perm ≤ h
  log_threshold_bound_2 : mk_renaming_perm * Real.log (h * T) ≤ B * Real.log x
  log_y_bound_4 : Real.log Y ≤ B * Real.log x
  h_y_bound : 1 ≤ Y
  h_energy_nonneg : 0 ≤ E
  E_le_of_singletons_le : E ≤ (n : ℝ) ^ 3
  h_degree_bound_25 : ρ ≤ x ^ a
  offset_nonneg : 0 ≤ o
  bound_20beta_times_pow : o ≤ T ^ (-(7 / 10 : ℝ))
  epsilon_nonneg : 0 ≤ ε
  epsilon_upper_bound_one_over_hundred : ε ≤ (n : ℝ) ^ (-(2 : ℝ))
  delta_nonneg_2 : 0 ≤ δ
  U_at_least_100 : T ^ (1 / 1000 : ℝ) / 4 ≤ U
  upper_monotone_in_level : U ≤ T ^ (1 / 1000 : ℝ) / 2

structure derived_quantities (C cp A₁ a x η : ℝ) (n m side : ℕ) (galois_orbit_finiteness_2 A : ℝ) (r : ℕ) (k₀ : ℤ)
    (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (hp_decomp h_witness_76 subgroup_exists real_param : ℝ) : Prop where
  poly_degree_eq : galois_orbit_finiteness_2 = polynomial_logarithmic_cost_expression C cp
  linear_expansion_of_A : A = A₁ + 4
  r_eq : r = ⌊cp * m / 2⌋₊
  k₀_eq : k₀ = ⌊Real.log (x ^ (-A₁)) / η⌋
  n_zero_product : N₀ = power_25_ceil a x
  kappa_threshold : κ = f_i A₁ x
  poly_g_bound : N' = scaled_power_ceil C A₁ a x
  n_double_prime : N'' = composite_ceil C A₁ a x
  eq_eq : eq' = side - 4 * n
  e1_2 : e₁ = eq' - four_element_fin_vector C * n
  eq_two_def : eq₂ = eq' - n
  e_prime_def : e₁' = e₁ - n
  e3_def : e₃ = e₁' - n
  clamped_exp_eq : hp_decomp = power_with_clamped_exponent a x
  eq_iter : h_witness_76 = iterated_power_one C A₁ a x
  iterated_power_eq : subgroup_exists = iterated_power_two C A₁ a x
  eq_5_x : real_param = iterated_power_three C A₁ a x

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework.construction_threshold_bounds
