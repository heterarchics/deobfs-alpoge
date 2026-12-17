module
public import Proofs.torsion_point_height_bounds
public import Proofs.torsion_height_bound_3

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module
open scoped MatrixGroups Classical

def height_bound_for_weierstrass_curves : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    security_parameter_bound ≤ p → 720 * finrank ℚ F < p → ¬ galois_equivariant_torsion_embedding W p →
      j_point_height (j_invariant_variant W) ≤ 2 / (p + 1) * ht (j_invariant_variant W) + log p ^ 2

def main_implication_chain_proposition_valuation_height_bounds_5 : Prop :=
  p_torsion_product_number_field_valuation_height_bounds_5_3 → galois_group_eigenvalue_or_full → galois_image_classification → torsion_point_height_bound_valuation_height_bounds_5_3 → galois_conjugation_torsion →
    number_field_height_valuation_bounds → two_torsion_galois_height_bound → torsion_point_bound → height_bound_disjunction → height_bound_for_weierstrass_curves →
      height_bound_statement_valuation_height_bounds_5

end valuation_height_bounds_4
