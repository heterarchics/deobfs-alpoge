module

public import Proofs.weierstrass_valuation_chord

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve

theorem instance_valuation_height_bounds_5_3 : functoriality_and_abc_imply_global_torsion_height := by
  classical
  intro h_covariance h_l_analytic L _ _ W p T hΔ hp hp3 hT
  let f := Algebra.ofId L (AlgebraicClosure L)
  have hT' : addOrderOf (Affine.Point.map (W' := W) f T) = p :=
    (addOrderOf_injective _ (Affine.Point.map_injective (W' := W) f) T).trans hT
  exact h_l_analytic L W p _ (division_polynomial_product W p T) hΔ hp hp3 hT' (h_covariance L L _ W f p T).symm

end valuation_height_bounds_4
