module
public import Proofs.weierstrass_torsion_formula
public import Proofs.j_invariant_algebraic_independence
public import Proofs.weierstrass_period_lattice_2

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds PowerSeries WeierstrassCurve Filter Topology
open scoped Classical

def conjecture_power_series_coefficient_condition : Prop :=
  ∀ (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : ℂ) (T : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 ℂ j₀).toAffine.Point)
    (x₁ x_power_series : ℂ⟦X⟧) (φ : ℂ⟦X⟧), p.Prime → 5 ≤ p →
    reduction_condition_p_j0 p j₀ a b l θ → addOrderOf T = p → T.xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ x₁ →
    (l • T).xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ x_power_series →
    constantCoeff x_power_series = j0_scaled_x j₀ θ (constantCoeff x₁) → formal_tangent_vector_condition p j₀ T φ →
      modular_equation_condition (j₀ : ℂ) (coeff 1 φ) φ

def embeddable_into_complex_numbers : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [Countable K], Nonempty (K →+* ℂ)

def main_implication_chain_valuation_height_bounds_5_10 : Prop :=
  embeddable_into_complex_numbers → conjecture_power_series_coefficient_condition → main_hahn_series_condition

def analytic_torsion_x_coordinate : Prop :=
  ∀ (j₀ : ℤ) (p : ℕ) (T : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 ℂ j₀).toAffine.Point) (x₁ : ℂ⟦X⟧),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → addOrderOf T = p →
    T.xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ x₁ →
      ∀ k : ℕ, 0 < k → k < p → ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧
        (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ (artin_exponential_series f)

def analytic_family_convergence : Prop :=
  ∀ (j₀ : ℤ) (p : ℕ) (T : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 ℂ j₀).toAffine.Point) (f : ℕ → ℂ → ℂ),
    j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → addOrderOf T = p →
    (∀ k : ℕ, 0 < k → k < p → AnalyticAt ℂ (f k) 0 ∧
      (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ (artin_exponential_series (f k))) →
      ∃ (F : ℂ → ℂ) (S : (t : ℂ) → (weierstrass_curve_j0_t j₀ t).toAffine.Point),
        AnalyticAt ℂ F 0 ∧
        HahnSeries.ofPowerSeries ℤ ℂ (artin_exponential_series F) = modified_c4_invariant (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 ℂ j₀) p T ∧
        AnalyticAt ℂ (fun t : ℂ ↦ j_invariant_variant (weierstrass_curve_j0_t j₀ t)) 0 ∧
        HahnSeries.ofPowerSeries ℤ ℂ (artin_exponential_series fun t : ℂ ↦ j_invariant_variant (weierstrass_curve_j0_t j₀ t)) =
          j_invariant_variant (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 ℂ j₀) ∧
        (∀ᶠ t : ℂ in 𝓝[≠] 0, j_invariant_variant (weierstrass_curve_j0_t j₀ t) ≠ (j₀ : ℂ)) ∧
        ∀ᶠ t in 𝓝 (0 : ℂ), addOrderOf (S t) = p ∧ F t = modified_c4_invariant (weierstrass_curve_j0_t j₀ t) p (S t) ∧
          ∀ k : ℕ, 0 < k → k < p → (k • S t).xRep 0 = f k t

def modular_parameterization_existence : Prop :=
  ∀ (j₀ : ℤ) (p : ℕ) (S : (t : ℂ) → (weierstrass_curve_j0_t j₀ t).toAffine.Point) (f : ℕ → ℂ → ℂ) (a b : ℤ)
    (l : ℕ) (θ : ℂ), j₀ = 0 ∨ j₀ = 1728 → p.Prime → 5 ≤ p → reduction_condition_p_j0 p j₀ a b l θ →
    (∀ k : ℕ, 0 < k → k < p → AnalyticAt ℂ (f k) 0) →
    (∀ᶠ t in 𝓝 (0 : ℂ), addOrderOf (S t) = p ∧
      ∀ k : ℕ, 0 < k → k < p → (k • S t).xRep 0 = f k t) →
    (l • S 0).xRep 0 = j0_scaled_x j₀ θ ((S 0).xRep 0) →
      ∃ (τ : ℂ → ℂ) (τ₀ : ℂ) (a b c d : ℤ), 0 < τ₀.im ∧
        (τ₀ = Complex.I ∨ τ₀ = Complex.exp (2 * Real.pi * Complex.I / 3)) ∧ ContinuousAt τ 0 ∧
        τ 0 = τ₀ ∧ a * d - b * c = p ∧ j_invariant_valuation_height_bounds_5 τ₀ = j₀ ∧ moebius_transform a b c d τ₀ = τ₀ ∧
        ∀ᶠ t in 𝓝 (0 : ℂ), j_invariant_valuation_height_bounds_5 (τ t) = j_invariant_variant (weierstrass_curve_j0_t j₀ t) ∧
          j_invariant_valuation_height_bounds_5 (moebius_transform a b c d (τ t)) = modified_c4_invariant (weierstrass_curve_j0_t j₀ t) p (S t)

def local_j_invariant_expansion : Prop :=
  ∀ (j₀ : ℤ) (τ₀ : ℂ) (a b c d : ℤ), j₀ = 0 ∨ j₀ = 1728 → 0 < τ₀.im →
    (τ₀ = Complex.I ∨ τ₀ = Complex.exp (2 * Real.pi * Complex.I / 3)) →
    j_invariant_valuation_height_bounds_5 τ₀ = j₀ → 0 < a * d - b * c → moebius_transform a b c d τ₀ = τ₀ →
      ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧
        (∀ᶠ τ in 𝓝 τ₀, j_invariant_valuation_height_bounds_5 (moebius_transform a b c d τ) = j₀ + ψ (j_invariant_valuation_height_bounds_5 τ - j₀)) ∧
        ∀ᶠ τ in 𝓝[≠] τ₀, j_invariant_valuation_height_bounds_5 τ ≠ j₀

def analytic_factorization_property_valuation_height_bounds_5 : Prop :=
  ∀ (j₀ : ℂ) (F G ψ : ℂ → ℂ) (φ : ℂ⟦X⟧), AnalyticAt ℂ F 0 → AnalyticAt ℂ G 0 →
    AnalyticAt ℂ ψ 0 → G 0 = j₀ → (∀ᶠ t in 𝓝[≠] (0 : ℂ), G t ≠ j₀) →
    (∀ᶠ t in 𝓝 (0 : ℂ), F t = j₀ + ψ (G t - j₀)) →
    (∀ μ : ℕ, ∃ g : ℂ⟦X⟧, artin_exponential_series F - C j₀ -
        Polynomial.aeval (artin_exponential_series G - C j₀) (trunc μ φ) = (artin_exponential_series G - C j₀) ^ μ * g) →
      φ = artin_exponential_series ψ

def main_hypothesis_chain_valuation_height_bounds_5 : Prop :=
  analytic_torsion_x_coordinate → analytic_family_convergence → modular_parameterization_existence → local_j_invariant_expansion →
    analytic_factorization_property_valuation_height_bounds_5 → local_uniformization_uniqueness → analytic_to_power_series_lift_valuation_height_bounds_5_2 →
      conjecture_power_series_coefficient_condition

def weierstrass_p_continuity : Prop :=
  ∀ (b₀ b₁ : ℤ) (p : ℕ) (τ₀ : ℂ) (L : ℂ → PeriodPair), 0 < τ₀.im → 0 < p →
    (∀ᶠ τ in 𝓝 τ₀, (L τ).ω₁ = τ ∧ (L τ).ω₂ = 1) →
    (b₀ * τ₀ + b₁) / p ∉ (L τ₀).lattice →
      ContinuousAt (fun τ ↦ (L τ).weierstrassP ((b₀ * τ + b₁) / p)) τ₀

def weierstrass_p_hypothesis_chain : Prop :=
  weierstrass_parametrization_surjective → eisenstein_g2_g3_formula → product_formula_modular → weierstrass_p_continuity →
    modular_parameterization_existence

end valuation_height_bounds_4

