module
public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.NumberTheory.EllipticDivisibilitySequence

@[expose] public section

namespace valuation_height_bounds_3

open WeierstrassCurve Polynomial
open scoped Classical

def elliptic_sequence_property : Prop :=
  ∀ (R : Type) [CommRing R] (b c d : R), IsEllipticSequence (normEDS b c d)

def division_polynomial_formula_on_weierstrass_curve_valuation_height_bounds_5_3 : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (x y : K) (h : W.toAffine.Nonsingular x y)
    (n : ℤ), (n • Affine.Point.some x y h = 0 ↔ (W.ΨSq n).eval x = 0) ∧
      ((W.ΨSq n).eval x ≠ 0 →
        (n • Affine.Point.some x y h).xRep 0 = (W.Φ n).eval x / (W.ΨSq n).eval x)

def elliptic_sequence_implies_division_polynomial_formula : Prop := elliptic_sequence_property → division_polynomial_formula_on_weierstrass_curve_valuation_height_bounds_5_3

end valuation_height_bounds_3
