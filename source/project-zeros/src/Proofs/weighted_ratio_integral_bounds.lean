module

public import Proofs.weighted_grid_sum_defs

@[expose] public section

namespace spectral_character_approximation.bump_function_integral_bounds

variable {G : Type*} [Group G] [Fintype G]

noncomputable def step_count_bound_bump_function_integral_bounds (ε T Δ : ℝ) (r : ℕ) : ℕ :=
  ⌈Real.exp (ε * T) * (2 * ε * T / (2 * ε * T + r * Δ)) * Real.exp ((r : ℝ) * Δ / 2) / ε⌉₊

noncomputable def phi_eval_at_threshold (φ : G → ℕ → ℕ → ℕ → ℝ) (ε T Δ : ℝ) (τ : G) (r : ℕ) : ℕ → ℝ :=
  φ τ ⌊(r : ℝ) * Δ⌋₊ (step_count_bound_bump_function_integral_bounds ε T Δ r)

noncomputable def weight_function_composition (φ : G → ℕ → ℕ → ℕ → ℝ) (η β ε T Δ : ℝ) (τ : G) (r : ℕ) : ℝ → ℝ :=
  weighted_exp_sum_over_grid η β ((r : ℝ) * Δ) Δ (phi_eval_at_threshold φ ε T Δ τ r)

noncomputable def ratio_of_integrals (φ : G → ℕ → ℕ → ℕ → ℝ) (η β ε T Δ γ : ℝ) (ψ : G → ℂ) (τ : G)
    (r : ℕ) : ℝ :=
  (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ (2 * ε * T) T τ u) /
    ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, weight_function_composition φ η β ε T Δ τ r u

noncomputable def summed_weighted_ratio (φ : G → ℕ → ℕ → ℕ → ℝ) (η β ε T Δ γ : ℝ) (ψ : G → ℂ) (R : ℕ) :
    G → ℝ → ℝ :=
  fun τ u => ∑ r ∈ Finset.range R, ratio_of_integrals φ η β ε T Δ γ ψ τ r * weight_function_composition φ η β ε T Δ τ r u

noncomputable def scaling_constant (ε T Δ c1 : ℝ) : ℝ :=
  Real.exp (ε * T) * c1 / (40 * Δ * ε)

end spectral_character_approximation.bump_function_integral_bounds
