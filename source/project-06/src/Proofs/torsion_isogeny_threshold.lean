module
public import Proofs.weierstrass_isogeny_lattice

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module

noncomputable def torsion_bound_threshold (c γ d : ℕ) (κ a : ℝ) : ℝ :=
  (10 ^ 50 * (c + 1) * (d * (γ + 1) * (1 + a) / (1 - 5 * κ / 6)) ^ 2) ^ (8 * (γ + 1))

def torsion_property_statement (c γ : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ a : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ a → height_bound_condition_valuation_height_bounds_5 F κ a →
    ∀ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → cm_by_integer_multiplication W → p.Prime →
      torsion_bound_threshold c γ (finrank ℚ F) κ a < p → galois_equivariant_torsion_embedding W p

def isogeny_property_statement (c γ : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ a : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ a → height_bound_condition_valuation_height_bounds_5 F κ a →
    ∀ (W₁ W₂ : WeierstrassCurve F) (p : ℕ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → p.Prime →
      torsion_bound_threshold c γ (finrank ℚ F) κ a < p → weierstrass_curves_isogenous_at_prime W₁ W₂ p → weierstrass_curves_isogenous W₁ W₂

end valuation_height_bounds_3
