module

public import Proofs.weierstrass_valuation_chord

@[expose] public section

namespace valuation_height_bounds_3

open WeierstrassCurve

theorem weierstrass_point_map_commutes_valuation_height_bounds_5_3 : weierstrass_point_map_commutes_valuation_height_bounds_5_2 := by
  classical
  intro F K K' _ _ _ _ _ W f p T
  have hc (x : K) : weierstrass_cubic_polynomial (W.baseChange K') (f x) = f (weierstrass_cubic_polynomial (W.baseChange K) x) := by
    simp [weierstrass_cubic_polynomial, baseChange, map_ofNat]
  have hx (P : (W.baseChange K).toAffine.Point) :
      (Affine.Point.map (W' := W) f P).xRep 0 = f (P.xRep 0) := by
    cases P
    exacts [(map_one f).symm, rfl]
  have hk (k : ℕ) : weierstrass_cubic_polynomial (W.baseChange K') ((k • Affine.Point.map (W' := W) f T).xRep 0) =
      f (weierstrass_cubic_polynomial (W.baseChange K) ((k • T).xRep 0)) := by
    rw [← map_nsmul, hx, hc]
  have hΔ : (W.baseChange K').Δ = f (W.baseChange K).Δ := by simp [baseChange]
  simp only [division_polynomial_product, map_div₀, map_pow, map_prod, hk, hΔ]

end valuation_height_bounds_3
