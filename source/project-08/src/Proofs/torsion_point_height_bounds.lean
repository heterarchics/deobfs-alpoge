module
public import Proofs.galois_surjectivity_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds NumberField Real Module
open scoped Classical

def torsion_point_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (K : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p → FiniteDimensional F K →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : weierstrass_points_algebraic_closure W, p • T = 0 →
      galois_action_on_weierstrass_points W σ T ∈ AddSubgroup.zmultiples T) → p ≤ 12 * finrank F K * finrank ℚ F

def main_hypotheses_bundle_valuation_height_bounds_5 : Prop :=
  local_height_addition_formula → variable_change_x_scaling → p_torsion_product_number_field_valuation_height_bounds_5_3 → weierstrass_points_galois_action → modular_character_sum → rep_mod_p_satisfies_condition →
    elliptic_curve_height_bound_valuation_height_bounds_5_4 → torsion_point_bound

def height_bound_statement_valuation_height_bounds_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    security_parameter_bound ≤ p → 720 * finrank ℚ F < p → ¬ galois_equivariant_torsion_embedding W p →
      ht (j_invariant_variant W) ≤ log p ^ 21 ∨ normalized_varying_places_height (j_invariant_variant W / 1728) ≤ 47 / 48 * ht (j_invariant_variant W) + log p ^ 4

def height_bound_from_hypotheses_valuation_height_bounds_5 : Prop :=
  p_torsion_product_number_field_valuation_height_bounds_5_3 → galois_group_eigenvalue_or_full → galois_image_classification → torsion_point_height_bound_valuation_height_bounds_5_2 → galois_conjugation_torsion → number_field_height_valuation_bounds →
    two_torsion_galois_height_bound → torsion_point_bound → height_bound_disjunction →
    (∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
      3 ≤ p → ¬ galois_equivariant_torsion_embedding W p → j_point_height (j_invariant_variant W) ≤ 2 / (p + 1) * ht (j_invariant_variant W) + 80) →
      height_bound_statement_valuation_height_bounds_5

def auxiliary_convergence_statement : Prop :=
  height_bound_statement_valuation_height_bounds_5 → large_prime_surjectivity_implies_full → ∀ (c γ : ℕ) (A : ℕ → ℕ), 360 ≤ c → 1 ≤ γ →
    prime_polynomial_bound_statement c γ → (∀ d, extended_graph_type d (1 / 100) (A d)) →
      effective_bound_property (fun d D => explicit_bound_formula_valuation_height_bounds_5_2 c γ d (A d) D) ∧
        rational_effective_bound_property (explicit_bound_formula_valuation_height_bounds_5_2 c γ 1 (A 1) 1)

end valuation_height_bounds_4
