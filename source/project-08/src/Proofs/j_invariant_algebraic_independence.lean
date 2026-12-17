module
public import Proofs.prime_height_bound_curve

@[expose] public section

namespace valuation_height_bounds_4

open PowerSeries Complex Filter Topology

noncomputable def j_invariant_valuation_height_bounds_5 (z : ℂ) : ℂ :=
  1728 * ModularForm.E₄ (UpperHalfPlane.ofComplex z) ^ 3 /
    (ModularForm.E₄ (UpperHalfPlane.ofComplex z) ^ 3 - ModularForm.E₆ (UpperHalfPlane.ofComplex z) ^ 2)

noncomputable def moebius_transform (a b c d : ℤ) (τ : ℂ) : ℂ := (a * τ + b) / (c * τ + d)

noncomputable def artin_exponential_series (f : ℂ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n ↦ iteratedDeriv n f 0 / n.factorial

noncomputable def monodromy_constraint_expression (j₀ : ℂ) (ψ : ℂ → ℂ) (s : ℂ) : ℂ :=
  (2 * deriv ψ s * deriv (deriv (deriv ψ)) s - 3 * deriv (deriv ψ) s ^ 2) *
      ((j₀ + s) ^ 2 * (j₀ + s - 1728) ^ 2 * ((j₀ + ψ s) ^ 2 * (j₀ + ψ s - 1728) ^ 2)) +
    deriv ψ s ^ 4 * ((j₀ + ψ s) ^ 2 - 1968 * (j₀ + ψ s) + 2654208) *
      ((j₀ + s) ^ 2 * (j₀ + s - 1728) ^ 2) -
    deriv ψ s ^ 2 * ((j₀ + s) ^ 2 - 1968 * (j₀ + s) + 2654208) *
      ((j₀ + ψ s) ^ 2 * (j₀ + ψ s - 1728) ^ 2)

def power_series_uniqueness_valuation_height_bounds_5_3 : Prop :=
  ∀ (j₀ : ℤ), j₀ = 0 ∨ j₀ = 1728 → ∀ (u : ℂ) (φ ψ : ℂ⟦X⟧), u ≠ 0 → modular_equation_condition (j₀ : ℂ) u φ →
    modular_equation_condition (j₀ : ℂ) u ψ → φ = ψ

def analytic_to_power_series_lift_valuation_height_bounds_5_2 : Prop :=
  ∀ (j₀ u : ℂ) (ψ : ℂ → ℂ), AnalyticAt ℂ ψ 0 → ψ 0 = 0 → deriv ψ 0 = u →
    (∀ᶠ s in 𝓝 0, monodromy_constraint_expression j₀ ψ s = 0) → modular_equation_condition j₀ u (artin_exponential_series ψ)

def algebraic_dependence_propagation_valuation_height_bounds_5_2 : Prop :=
  ∀ (j₀ : ℂ) (ψ : ℂ → ℂ) (A : MvPolynomial (Fin 2) ℂ), AnalyticAt ℂ ψ 0 →
    MvPolynomial.aeval ![C j₀ + X, C j₀ + artin_exponential_series ψ] A = 0 →
      ∀ᶠ s in 𝓝 0, MvPolynomial.eval ![j₀ + s, j₀ + ψ s] A = 0

def j_invariant_algebraic_independence_valuation_height_bounds_5_2 : Prop :=
  ∀ (p : ℕ) (a b c d : ℤ) (A : MvPolynomial (Fin 2) ℂ) (τ₀ : ℂ), p.Prime → a * d - b * c = p →
    A.degreeOf 1 ≤ p → 0 < τ₀.im → (∀ᶠ τ in 𝓝 τ₀,
      MvPolynomial.eval ![j_invariant_valuation_height_bounds_5 τ, j_invariant_valuation_height_bounds_5 (moebius_transform a b c d τ)] A = 0) → A = 0

def monodromy_factorization_existence_valuation_height_bounds_5_2 : Prop :=
  ∀ (g R M : ℂ → ℂ) (τ₀ ζ : ℂ) (e : ℕ), 0 < e → IsPrimitiveRoot ζ e → AnalyticAt ℂ g τ₀ →
    g τ₀ = 0 → deriv g τ₀ ≠ 0 → AnalyticAt ℂ R τ₀ → R τ₀ = τ₀ → AnalyticAt ℂ M τ₀ → M τ₀ = τ₀ →
    (∀ᶠ τ in 𝓝 τ₀, g (R τ) = ζ * g τ) → (∀ᶠ τ in 𝓝 τ₀, R (M τ) = M (R τ)) →
      ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧ deriv ψ 0 = deriv M τ₀ ^ e ∧
        ∀ᶠ τ in 𝓝 τ₀, g (M τ) ^ e = ψ (g τ ^ e)

def local_uniformization_existence_valuation_height_bounds_5_2 : Prop :=
  ∀ (p : ℕ) (j₀ : ℤ) (u : ℂ), p.Prime → cm_point_condition p j₀ u →
    ∃ (g R : ℂ → ℂ) (τ₀ ζ : ℂ) (e : ℕ) (a b c d : ℤ), 0 < e ∧ IsPrimitiveRoot ζ e ∧
      0 < τ₀.im ∧ a * d - b * c = p ∧ AnalyticAt ℂ g τ₀ ∧ g τ₀ = 0 ∧ deriv g τ₀ ≠ 0 ∧
      AnalyticAt ℂ R τ₀ ∧ R τ₀ = τ₀ ∧ moebius_transform a b c d τ₀ = τ₀ ∧
      deriv (moebius_transform a b c d) τ₀ ^ e = u ∧ (∀ᶠ τ in 𝓝 τ₀, g (R τ) = ζ * g τ) ∧
      (∀ᶠ τ in 𝓝 τ₀, R (moebius_transform a b c d τ) = moebius_transform a b c d (R τ)) ∧
      ∀ᶠ τ in 𝓝 τ₀, j_invariant_valuation_height_bounds_5 τ = j₀ + g τ ^ e

def local_uniformization_uniqueness : Prop :=
  ∀ (j₀ : ℂ) (ψ : ℂ → ℂ) (τ₀ : ℂ) (a b c d : ℤ), 0 < τ₀.im → 0 < a * d - b * c →
    j_invariant_valuation_height_bounds_5 τ₀ = j₀ → AnalyticAt ℂ ψ 0 →
    (∀ᶠ τ in 𝓝 τ₀, j_invariant_valuation_height_bounds_5 (moebius_transform a b c d τ) = j₀ + ψ (j_invariant_valuation_height_bounds_5 τ - j₀)) →
    (∀ᶠ τ in 𝓝[≠] τ₀, j_invariant_valuation_height_bounds_5 τ ≠ j₀) → ∀ᶠ s in 𝓝 0, monodromy_constraint_expression j₀ ψ s = 0

def main_theorem_implication_chain_valuation_height_bounds_5_2 : Prop :=
  power_series_uniqueness_valuation_height_bounds_5_3 → analytic_to_power_series_lift_valuation_height_bounds_5_2 → algebraic_dependence_propagation_valuation_height_bounds_5_2 → j_invariant_algebraic_independence_valuation_height_bounds_5_2 → monodromy_factorization_existence_valuation_height_bounds_5_2 →
    local_uniformization_existence_valuation_height_bounds_5_2 → local_uniformization_uniqueness → nonvanishing_over_complex

end valuation_height_bounds_4
