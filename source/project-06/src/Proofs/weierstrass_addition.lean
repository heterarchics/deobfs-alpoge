module

public import Proofs.weierstrass_addition_formula_2

@[expose] public section

namespace valuation_height_bounds_3

open WeierstrassCurve

theorem weierstrass_addition_formula_from_prerequisites : weierstrass_addition_from_prereqs := by
  intro hP hD W L z w hz hw kernel_nonzero
  have hx : weierstrass_x_coord_valuation_height_bounds_5_2 W L z ≠ weierstrass_x_coord_valuation_height_bounds_5_2 W L w := by simpa [weierstrass_x_coord_valuation_height_bounds_5_2] using kernel_nonzero
  have hsub : L.weierstrassP z - L.weierstrassP w ≠ 0 := sub_ne_zero.2 kernel_nonzero
  have eventually_near_zero_2 : W.toAffine.slope (weierstrass_x_coord_valuation_height_bounds_5_2 W L z) (weierstrass_x_coord_valuation_height_bounds_5_2 W L w) (weierstrass_y_coord_valuation_height_bounds_5_2 W L z)
      (weierstrass_y_coord_valuation_height_bounds_5_2 W L w) = (weierstrass_addition_slope L z w - W.a₁) / 2 := by
    have hdx : weierstrass_x_coord_valuation_height_bounds_5_2 W L z - weierstrass_x_coord_valuation_height_bounds_5_2 W L w = L.weierstrassP z - L.weierstrassP w := by
      simp only [weierstrass_x_coord_valuation_height_bounds_5_2]
      ring
    have hdy : weierstrass_y_coord_valuation_height_bounds_5_2 W L z - weierstrass_y_coord_valuation_height_bounds_5_2 W L w = (L.derivWeierstrassP z - L.derivWeierstrassP w -
        W.a₁ * (L.weierstrassP z - L.weierstrassP w)) / 2 := by
      simp only [weierstrass_y_coord_valuation_height_bounds_5_2, weierstrass_x_coord_valuation_height_bounds_5_2]
      ring
    rw [Affine.slope_of_X_ne hx, weierstrass_addition_slope, hdx, hdy]
    field_simp
  rw [eventually_near_zero_2]
  constructor
  · simp only [weierstrass_x_coord_valuation_height_bounds_5_2, Affine.addX, hP L z w hz hw kernel_nonzero, b₂]
    ring
  · simp only [weierstrass_x_coord_valuation_height_bounds_5_2, weierstrass_y_coord_valuation_height_bounds_5_2, Affine.addY, Affine.negY, Affine.negAddY, Affine.addX,
      hD L z w hz hw kernel_nonzero, hP L z w hz hw kernel_nonzero, b₂]
    ring

end valuation_height_bounds_3
