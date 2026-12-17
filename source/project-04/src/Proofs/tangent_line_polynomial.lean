module
public import Proofs.weierstrass_curve_equiv

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

variable {K : Type} [Field K] {W : WeierstrassCurve K}

def affine_point_to_element : W.toAffine.Point → K
  | 0 => 0
  | .some x _ _ => x

def point_y_coord : W.toAffine.Point → K
  | 0 => 0
  | .some _ y _ => y

noncomputable def tangent_line_polynomial (W : WeierstrassCurve K) (x₀ y₀ : K) : K[X] :=
  2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) +
    C (y₀ ^ 2 + (y₀ + W.a₁ * x₀ + W.a₃) ^ 2) + C W.a₁ * (X - C x₀) * C (W.a₁ * x₀ + W.a₃) -
    2 * (C W.a₂ + X + C x₀) * (X - C x₀) ^ 2

noncomputable def product_of_squares (S : Finset W.toAffine.Point) : K[X] :=
  ∏ T ∈ S, (X - C (affine_point_to_element T)) ^ 2

open Classical in
noncomputable def derivative_like_polynomial (S : Finset W.toAffine.Point) : K[X] :=
  ∑ T ∈ S, tangent_line_polynomial W (affine_point_to_element T) (point_y_coord T) * ∏ T' ∈ S.erase T, (X - C (affine_point_to_element T')) ^ 2

open Classical in
private theorem tangent_eval_identity {u v x₀ y₀ : K} (h : W.toAffine.Nonsingular u v)
    (hT : W.toAffine.Nonsingular x₀ y₀) (hx : u ≠ x₀) :
    (affine_point_to_element (.some u v h + .some x₀ y₀ hT) + affine_point_to_element (.some u v h + -.some x₀ y₀ hT)) *
      (u - x₀) ^ 2 = (tangent_line_polynomial W x₀ y₀).eval u := by
  have kernel_nonzero : u - x₀ ≠ 0 := sub_ne_zero.mpr hx
  have heq := (W.toAffine.equation_iff u v).mp h.1
  rw [Point.neg_some, Point.add_of_X_ne hx, Point.add_of_X_ne hx]
  simp only [affine_point_to_element, addX, slope_of_X_ne hx, negY, tangent_line_polynomial, eval_add, eval_sub, eval_mul,
    eval_pow, eval_X, eval_C, eval_ofNat]
  field_simp
  linear_combination 2 * heq

theorem product_squares_nonzero (S : Finset W.toAffine.Point) {u : K} (hu : ∀ T ∈ S, u ≠ affine_point_to_element T) :
    (product_of_squares S).eval u ≠ 0 := by
  simp only [product_of_squares, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
  exact Finset.prod_ne_zero_iff.mpr fun T hT ↦ pow_ne_zero _ (sub_ne_zero.mpr (hu T hT))

open Classical in
theorem derivative_like_eval_identity (S : Finset W.toAffine.Point)
    (h0 : (0 : W.toAffine.Point) ∉ S) (hneg : ∀ T ∈ S, -T ∈ S) {u v : K}
    (h : W.toAffine.Nonsingular u v) (hu : ∀ T ∈ S, u ≠ affine_point_to_element T) :
    2 * (∑ T ∈ S, affine_point_to_element (.some u v h + T)) * (product_of_squares S).eval u = (derivative_like_polynomial S).eval u := by
  have hsym : ∑ T ∈ S, affine_point_to_element (.some u v h + -T) = ∑ T ∈ S, affine_point_to_element (.some u v h + T) :=
    Finset.sum_nbij' (fun T ↦ -T) (fun T ↦ -T) hneg hneg (fun T _ ↦ neg_neg T)
      (fun T _ ↦ neg_neg T) (fun _ _ ↦ rfl)
  have h_lift_preserves_pair : ∀ T ∈ S, (affine_point_to_element (.some u v h + -T) + affine_point_to_element (.some u v h + T)) *
      (u - affine_point_to_element T) ^ 2 = (tangent_line_polynomial W (affine_point_to_element T) (point_y_coord T)).eval u := by
    intro T hT
    rcases T with _ | ⟨x₀, y₀, hT'⟩
    · exact absurd hT h0
    · rw [add_comm]
      exact tangent_eval_identity h hT' (hu _ hT)
  rw [two_mul, ← congrArg (· + _) hsym, ← Finset.sum_add_distrib]
  simp only [product_of_squares, derivative_like_polynomial, eval_prod, eval_finsetSum, eval_mul, eval_pow, eval_sub, eval_X,
    eval_C, Finset.sum_mul]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [← Finset.mul_prod_erase S (fun T' ↦ (u - affine_point_to_element T') ^ 2) hT, ← mul_assoc, h_lift_preserves_pair T hT]

variable {K' : Type} [Field K'] (f : K →+* K') {W' : WeierstrassCurve K'}

open Classical in
theorem product_squares_map (m : W.toAffine.Point → W'.toAffine.Point) (hm : Function.Injective m)
    (hx : ∀ T, affine_point_to_element (m T) = f (affine_point_to_element T)) (S : Finset W.toAffine.Point) :
    product_of_squares (S.image m) = (product_of_squares S).map f := by
  simp only [product_of_squares, Finset.prod_image hm.injOn, hx, Polynomial.map_prod, Polynomial.map_pow,
    Polynomial.map_sub, map_X, map_C]

open Classical in
theorem derivative_like_map (hW : W.map f = W') (m : W.toAffine.Point → W'.toAffine.Point)
    (hm : Function.Injective m) (hx : ∀ T, affine_point_to_element (m T) = f (affine_point_to_element T))
    (hy : ∀ T, point_y_coord (m T) = f (point_y_coord T)) (S : Finset W.toAffine.Point) :
    derivative_like_polynomial (S.image m) = (derivative_like_polynomial S).map f := by
  subst hW
  simp only [derivative_like_polynomial, Finset.sum_image hm.injOn, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [← Finset.image_erase hm, Finset.prod_image fun _ _ _ _ hab ↦ hm hab]
  simp only [hx, hy, tangent_line_polynomial, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, Polynomial.map_add,
    Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, Polynomial.map_ofNat,
    map_add, map_mul, map_pow]

end valuation_height_bounds_4
