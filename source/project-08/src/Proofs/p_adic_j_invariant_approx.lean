module
public import Proofs.weierstrass_torsion_valuation

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical

def p_adic_approximation_of_j_invariant : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ a b : ℤ) (l : ℕ)
    (θ t₀ : L) (p : ℕ) (T : (weierstrass_curve_j0_t j₀ t₀).toAffine.Point)
    (P₀ : (weierstrass_curve_j0_t j₀ (0 : L)).toAffine.Point), p.Prime → 5 ≤ p → reduction_condition_p_j0 p j₀ a b l θ →
    w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 → addOrderOf T = p →
    addOrderOf P₀ = p → (l • P₀).xRep 0 = j0_scaled_x j₀ θ (P₀.xRep 0) →
    (∀ k : ℕ, 0 < k → k < p → w.valuation L ((k • P₀).xRep 0) ≤ 1 ∧
      w.valuation L ((k • T).xRep 0 - (k • P₀).xRep 0) < 1) →
    (∀ k : ℕ, 0 < k → k < p →
      w.valuation L (((weierstrass_curve_j0_t j₀ (0 : L)).preΨ p).derivative.eval ((k • P₀).xRep 0)) = 1) →
      ∃ (u : L) (φ : L⟦X⟧), cm_point_condition p j₀ u ∧ modular_equation_condition (j₀ : L) u φ ∧ ∀ μ : ℕ,
          w.valuation L (coeff μ φ) ≤ 1 ∧ w.valuation L (modified_c4_invariant (weierstrass_curve_j0_t j₀ t₀) p T - j₀ -
            (trunc μ φ).eval (j_invariant_variant (weierstrass_curve_j0_t j₀ t₀) - j₀)) ≤
              w.valuation L (j_invariant_variant (weierstrass_curve_j0_t j₀ t₀) - j₀) ^ μ

def conjunction_p_adic_torsion_hypotheses : Prop :=
  division_polynomial_vanishing → laurent_series_lift_of_torsion → j_invariant_expansion → integral_coefficients_of_phi → p_adic_approximation_of_j_invariant

end valuation_height_bounds_4
