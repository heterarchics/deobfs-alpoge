module

public import Proofs.spectral_sieve_data

@[expose] public section

noncomputable section

namespace spectral_character_approximation.independent_set_frobenius_density

open additive_combinatorics_sieve

def cost_expression_a_cH (a : ℝ) (cH : ℕ) : ℝ := (a + 12) * cH + 10 * (a + 8)

def power_product_q0_x_a_d (d q₀ : ℕ) (x a : ℝ) : ℝ := (q₀ : ℝ) ^ (10 * d) * x ^ (4 * (a + 30))

def ceil_x_pow_2a30 (x a : ℝ) : ℕ := ⌈x ^ (2 * (a + 30))⌉₊

def ceil_log_P_x_a (x a : ℝ) (P : ℕ) : ℕ := ⌈Real.log P * x ^ (a + 30)⌉₊

def ceil_sum_log_ratio (x a : ℝ) (q₀ P : ℕ) : ℕ := ceil_log_P_x_a x a P + ⌈3 * ceil_log_P_x_a x a P * Real.log q₀ / Real.log P⌉₊

def log_P_over_product (x a : ℝ) (P : ℕ) : ℝ := Real.log P / (ceil_x_pow_2a30 x a * ceil_log_P_x_a x a P)

def h_x_cubed_q0 (h x : ℝ) (q₀ : ℕ) : ℝ := h * x / (q₀ : ℝ) ^ 3

def construct_parameters_from_bounds (x a h : ℝ) (q₀ P : ℕ) (hβ : 0 < h_x_cubed_q0 h x q₀) (hη : 0 < log_P_over_product x a P)
    (eta_bound : log_P_over_product x a P ≤ 1 / 50) : Parameters :=
  ⟨h_x_cubed_q0 h x q₀, log_P_over_product x a P, ceil_x_pow_2a30 x a * ceil_sum_log_ratio x a q₀ P, hβ, hη, eta_bound⟩

def ceil_log_lo_sq_over_P (lo : ℝ) (P : ℕ) : ℕ := ⌈Real.log (lo ^ 2) / Real.log P⌉₊

def ceil_log_q0sq_over_x_eta (x η' : ℝ) (q₀ : ℕ) : ℕ := ⌈Real.log ((q₀ : ℝ) ^ 2 / x) / η'⌉₊

def construct_parameters_exp_decay (x η' h : ℝ) (q₀ K₁ : ℕ) (hh : 0 < h) (hη : 0 < η') (eta_bound : η' ≤ 1 / 50) : Parameters :=
  ⟨h * Real.exp (-(ceil_log_q0sq_over_x_eta x η' q₀ * η')), η', ceil_log_q0sq_over_x_eta x η' q₀ + K₁, mul_pos hh (Real.exp_pos _), hη, eta_bound⟩

end spectral_character_approximation.independent_set_frobenius_density
