module
public import Proofs.additive_sieve_approximation
public import Proofs.zeta_sieve_monotone
public import Proofs.exponential_approximation
public import Proofs.log_pow_linear_bound
public import Proofs.additive_sieve_product_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant

structure large_parameter_structure_additive_combinatorics_sieve (c c' c_i_in_E cH m : ℕ) where
  sc : sieve_parameter_context
  sc₁ : sieve_parameter_context
  g : Parameters
  L : ℕ
  q₀ : Nat.Primes
  ℓ : ℝ
  b : ℕ
  large_param : ℕ
  k : ℕ
  T' : ℝ
  n_eq : sc.n = 2 * m
  n₁ : sc₁.n = 1
  ω₁ : sc₁.ω = sc.ω
  T₁ : sc₁.T = sc.T
  e₁ : sc₁.e = sc.e
  τ₁ : sc₁.τ = sc.τ
  G₁ : sc₁.G = sc.G
  lo₁ : sc₁.lo = sc.lo
  Y₁ : sc₁.Y = sc.Y
  c_le_m : c' ≤ m
  ell_ge_two : 2 ≤ ℓ
  Y_sandwich_bound : sc.Y ≤ 4 * sc.lo
  full_approximation_property : parameter_constraints_main_result_estimates c' sc g
  h_log_bound : Real.log sc.Y ≤ ℓ
  ell_le_m : ℓ ≤ m
  ell_pow_le_m : ℓ ^ c ≤ m
  eta_bound_5 : g.η ≤ ((m : ℝ) ^ c')⁻¹
  exp_bound_2 : (m : ℝ) ^ c' ≤ Real.exp (L * g.η)
  exp_growth_bound : 4 * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) ≤ g.β * Real.exp (g.K * g.η)
  m_pow_le_t : (m : ℝ) ^ c' ≤ sc.T
  bound_le_q_pow_k : sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ (q₀ : ℝ) ^ k
  log_bound_6 : k * Real.log q₀ ≤ m * ℓ ^ 2
  h_sieve_bound_6 : ∀ n ≤ 2 * m, sc.Y * (g.β * sc.T) ^ c' ≤ (q₀ : ℝ) ^ (n + large_param + b) ∧
    Real.exp (ℓ ^ c) ≤ (q₀ : ℝ) ^ (n + large_param + b)
  param_estimates : parameter_constraints_main_result_estimates c_i_in_E sc g
  q_le_two_x : (q₀ : ℝ) ≤ sc.T
  lower_monotone_in_level : g.K ≤ 2 * L
  exp_upper_bound_4 : Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T)
  b_lower_bound : (g.β * sc.T) ^ c_i_in_E ≤ (q₀ : ℝ) ^ b
  sieve_upper_bound_4 : sc.Y * (g.β * sc.T) ^ c_i_in_E ≤ (q₀ : ℝ) ^ large_param
  cur_k_pow_60_le_T : 2 * m + large_param + b ≤ k
  h_log_bound_57 : k * Real.log q₀ ≤ sc.T
  power_bound_2 : sc.Y ^ (2 * m) * (g.β * sc.T) ^ (c_i_in_E * (2 * m + 1)) ≤ (q₀ : ℝ) ^ k
  symbol_upper_bound : (m : ℝ) ^ (c' * c_i_in_E) ≤ g.β
  main_height_sum_bound : 2 * (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) * (k * Real.log q₀) +
      (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) * ℓ ^ c +
      (m : ℝ) ^ c' * m * (m * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) * ℓ ^ c ≤ sc.G
  depth_le : c * (m * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) ≤ g.β * sc.T
  t_le_t_prime : sc.T ≤ T'
  inverse_t_bound : T'⁻¹ ≤ sc.e
  field_setup_2 : field_setup cH sc g T'
  beta_t_pow_bound : (g.β * T') ^ cH ≤ sc.G
  tau_bound : sc.τ ≤ (T' ^ cH)⁻¹
  beta_inv_bound : g.β⁻¹ ≤ sc.τ
  parameter_upper_bound : sc.Y ^ (2 * m) * (g.β * T') ^ cH ≤ (q₀ : ℝ) ^ k
  sieve_upper_bound_3 : sc.Y * (g.β * T') ^ cH ≤ (q₀ : ℝ) ^ large_param
  Z_O_i_le_S : (Real.exp (L * g.η) * (m : ℝ) ^ 2) ^ 2 ≤ sc.T
  log_q_bound_2 : Real.log q₀ ≤ L * g.η + 3 / m
  eta_upper_bound : g.η ≤ (m : ℝ)⁻¹
  log_upper_bound : ((large_param + b : ℕ) : ℝ) * Real.log q₀ ≤ ℓ ^ (c + 2)
  log_T_bound : Real.log sc.T ≤ ℓ
  exp_lower_bound : 2 ≤ Real.exp (L * g.η)
  t_lower_bound_3 : 8 * c * m ≤ sc.T

end additive_combinatorics_sieve
