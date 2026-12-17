module
public import Proofs.elliptic_curve_height_2
public import Mathlib.NumberTheory.Padics.PadicNumbers

@[expose] public section

namespace valuation_height_bounds_4

open scoped WithZero

def weierstrass_curve_from_AB {R : Type*} [CommRing R] (A B : R) : WeierstrassCurve R := ⟨0, 0, 0, A, B⟩

def reduction_type_point_condition {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) {A B : K} :
    (weierstrass_curve_from_AB A B).toAffine.Point → Prop
  | .zero => False
  | .some x y _ => v x ≤ 1 ∧ v y < 1 ∧ v (3 * x ^ 2 + A) < 1

def good_reduction_no_special_points : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (v : Valuation K ℤᵐ⁰) (A B : K), v 2 = 1 → v 3 = 1 →
    v A ≤ 1 → v B ≤ 1 → ∀ P Q : (weierstrass_curve_from_AB A B).toAffine.Point,
      ¬ reduction_type_point_condition v P → ¬ reduction_type_point_condition v Q → ¬ reduction_type_point_condition v (P - Q)

def bad_reduction_factorial_torsion : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (v : Valuation K ℤᵐ⁰) (A B : K), v 2 = 1 → v 3 = 1 →
    v A = 1 → v B ≤ 1 → ∀ n : ℕ, v (4 * A ^ 3 + 27 * B ^ 2) = WithZero.exp (-(n : ℤ)) →
      ∀ P : (weierstrass_curve_from_AB A B).toAffine.Point, ¬ reduction_type_point_condition v ((n + 2).factorial • P)

def good_implies_factorial_torsion : Prop := good_reduction_no_special_points → bad_reduction_factorial_torsion

def minimal_torsion_bound : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (v : Valuation K ℤᵐ⁰) (A B : K), v 2 = 1 → v 3 = 1 →
    v A < 1 → v B < 1 → ¬ (v A ≤ WithZero.exp (-4) ∧ v B ≤ WithZero.exp (-6)) →
      ∀ P : (weierstrass_curve_from_AB A B).toAffine.Point, ¬ reduction_type_point_condition v ((12 : ℕ) • P)

def good_implies_torsion_bound : Prop := good_reduction_no_special_points → minimal_torsion_bound

def good_reduction_main_conclusion : Prop :=
  good_reduction_no_special_points → bad_reduction_factorial_torsion → minimal_torsion_bound →
    bad_reduction_sum_nondegenerate ∧ factorial_smoothing_not_bad ∧ twelve_smoothing_not_bad

end valuation_height_bounds_4
