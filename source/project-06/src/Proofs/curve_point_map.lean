module
public import Proofs.weierstrass_curve_equiv

@[expose] public section

namespace valuation_height_bounds_3

open WeierstrassCurve WeierstrassCurve.Affine

variable {K K' : Type} [Field K] [Field K'] [DecidableEq K] [DecidableEq K'] (f : K →+* K')
  {W : WeierstrassCurve K} {W' : WeierstrassCurve K'}

noncomputable def point_map_of_curve_eq (h : W.map f = W') : W.toAffine.Point →+ W'.toAffine.Point := by
  subst h
  exact affine_point_add_equiv f

theorem nonsingular_preserved_under_curve_map (h : W.map f = W') {x y : K} (hxy : W.toAffine.Nonsingular x y) :
    ∃ h' : W'.toAffine.Nonsingular (f x) (f y), point_map_of_curve_eq f h (.some x y hxy) = .some _ _ h' := by
  subst h
  exact ⟨_, rfl⟩

theorem point_map_injective_valuation_height_bounds_5_3 (h : W.map f = W') : Function.Injective (point_map_of_curve_eq f h) := by
  subst h
  exact map_injective_valuation_height_bounds_5 f

end valuation_height_bounds_3
