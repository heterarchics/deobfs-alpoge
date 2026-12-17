module
public import Proofs.lattice_weil_pairing
public import Proofs.weierstrass_addition_formula_2

@[expose] public section

namespace valuation_height_bounds_3

open WeierstrassCurve WeierstrassCurve.Affine

open scoped Classical in
noncomputable def weierstrass_point_map (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) :
    W.toAffine.Point :=
  if h : z ∉ L.lattice ∧ W.toAffine.Nonsingular (weierstrass_x_coord_valuation_height_bounds_5_2 W L z) (weierstrass_y_coord_valuation_height_bounds_5_2 W L z) then
    .some _ _ h.2
  else 0

noncomputable def affine_point_map_field_hom {K K' : Type} [Field K] [Field K'] (f : K →+* K')
    {W : WeierstrassCurve K} : W.toAffine.Point → (W.map f).toAffine.Point
  | 0 => 0
  | .some x y h => .some (f x) (f y) ((W.toAffine.map_nonsingular f.injective x y).2 h)

end valuation_height_bounds_3
