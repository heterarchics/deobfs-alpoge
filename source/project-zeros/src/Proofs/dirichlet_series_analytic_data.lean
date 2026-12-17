module

public import Proofs.group_indexed_integral_sum
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

namespace spectral_character_approximation

open Complex

variable {G : Type*} [Group G] [Fintype G]

open scoped Classical in
noncomputable def dirichlet_series_prime_term (sh : G → ℕ → ℝ) (σ : G) (s : ℂ) (pj : ℕ × ℕ) : ℂ :=
  if pj.1.Prime ∧ 1 ≤ pj.2 then
    (Real.log pj.1 * ∑ c with c ^ pj.2 = σ, sh c pj.1 : ℝ) * (pj.1 : ℂ) ^ (-((pj.2 : ℂ) * s))
  else 0

structure analytic_input_data (sh : G → ℕ → ℝ) where
  idx : Type
  [fin : Fintype idx]
  fn : idx → ℂ → ℂ
  coef : G → idx → ℂ
  C : ℝ
  B : ℝ
  entire_function_subalgebra : ∀ k, Differentiable ℂ (fn k)
  fn_ne_zero : ∀ k s, 1 / 2 < s.re → fn k s ≠ 0
  exists_critical_growth_constant : ∀ k s, 0 ≤ s.re → ‖fn k s‖ ≤ C * (1 + ‖s‖) ^ B
  lower : ∀ k (t : ℝ), 1 / C ≤ ‖fn k (2 + t * I)‖
  coef_star_symm : ∀ σ k, coef σ⁻¹ k = starRingEnd ℂ (coef σ k)
  power_series_sum_definition : ∀ σ s, 1 < s.re → HasSum (dirichlet_series_prime_term sh σ s)
    (1 / ((Fintype.card G : ℂ) * (s - 1)) - ∑ k, coef σ k * (deriv (fn k) s / fn k s))

attribute [instance] analytic_input_data.fin

noncomputable def analytic_input_data.average_gap {sh : G → ℕ → ℝ} (D : analytic_input_data sh) (γ : ℝ) (σ : G) : ℂ :=
  ∑ k, D.coef σ k * (analyticOrderNatAt (D.fn k) (1 / 2 + γ * I) : ℂ)

end spectral_character_approximation
