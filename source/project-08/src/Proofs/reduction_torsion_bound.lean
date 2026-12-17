module
public import Proofs.torsion_point_height_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module
open scoped Classical

def bad_reduction_torsion_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (K : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p →
    FiniteDimensional F K →
    (∃ v : HeightOneSpectrum (𝓞 F), v.valuation F (p : F) < 1 ∧ 1 < v.valuation F (j_invariant_variant W)) →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : weierstrass_points_algebraic_closure W, p • T = 0 →
      galois_action_on_weierstrass_points W σ T ∈ AddSubgroup.zmultiples T) → p ≤ 12 * finrank F K * finrank ℚ F

def elliptic_height_lifting : Prop :=
  local_height_addition_formula → variable_change_x_scaling → p_torsion_product_number_field_valuation_height_bounds_5_3 → weierstrass_points_galois_action → modular_character_sum → rep_mod_p_satisfies_condition →
    elliptic_curve_height_bound_valuation_height_bounds_5_4 → bad_reduction_torsion_bound

def good_reduction_torsion_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (K : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p →
    FiniteDimensional F K →
    (∀ v : HeightOneSpectrum (𝓞 F), v.valuation F (p : F) < 1 → v.valuation F (j_invariant_variant W) ≤ 1) →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : weierstrass_points_algebraic_closure W, p • T = 0 →
      galois_action_on_weierstrass_points W σ T ∈ AddSubgroup.zmultiples T) → p ≤ 12 * finrank F K * finrank ℚ F

def combined_reduction_torsion_implication : Prop := bad_reduction_torsion_bound → good_reduction_torsion_bound → torsion_point_bound

end valuation_height_bounds_4
