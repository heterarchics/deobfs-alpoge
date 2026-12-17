module

public import Proofs.shapiro_weight_prime
public import Proofs.dirichlet_series_analytic_data
public import Mathlib.Analysis.Calculus.LogDeriv

@[expose] public section

namespace spectral_character_approximation

open Complex

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

noncomputable def ramp_clamp_function (ξ h x : ℝ) : ℝ :=
  max 0 (min 1 ((ξ + h - x) / h))

noncomputable def finite_difference_integral_kernel (ξ h : ℝ) (s : ℂ) : ℂ :=
  (((ξ + h : ℝ) : ℂ) ^ (s + 1) - ((ξ : ℝ) : ℂ) ^ (s + 1)) / ((h : ℂ) * s * (s + 1))

noncomputable def analytic_input_data.dirichlet_series_error_term (D : analytic_input_data sh) (σ : G) (ξ h : ℝ) (s : ℂ) : ℂ :=
  (1 / ((Fintype.card G : ℂ) * (s - 1)) - ∑ k, D.coef σ k * logDeriv (D.fn k) s) *
    finite_difference_integral_kernel ξ h s

end spectral_character_approximation
