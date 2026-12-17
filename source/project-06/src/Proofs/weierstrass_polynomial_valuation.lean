module
public import Proofs.minimal_weierstrass_equation

@[expose] public section

namespace valuation_height_bounds_3

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {K : Type} [Field K] {val : Valuation K (WithZero (Multiplicative ℤ))}
  {W : WeierstrassCurve K}

private lemma weierstrass_polynomial_expansion_valuation_height_bounds_5_3 (hW : minimal_weierstrass_equation val W) (x : K) :
    weierstrass_cubic_polynomial W x = 4 * (x ^ 3 + W.a₄ * x + W.a₆) := by
  simp only [weierstrass_cubic_polynomial, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, hW.a₁_eq,
    hW.a₂_eq, hW.a₃_eq]
  ring

private lemma valuation_of_four_is_one (hW : minimal_weierstrass_equation val W) : val (4 : K) = 1 := by
  have h : (4 : K) = 2 * 2 := by norm_num
  rw [h, map_mul, hW.quadratic_discr_formula, one_mul]

private lemma weierstrass_polynomial_valuation_bound (hW : minimal_weierstrass_equation val W) {x : K} (hx : val x ≤ 1) :
    val (weierstrass_cubic_polynomial W x) ≤ 1 := by
  rw [weierstrass_polynomial_expansion_valuation_height_bounds_5_3 hW, map_mul, valuation_of_four_is_one hW, one_mul]
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le ?_ ?_))
    hW.a6_val_le_one)
  · rw [map_pow]
    exact pow_le_one' hx 3
  · rw [map_mul]
    exact mul_le_one' hW.val_a4_le_one hx

private lemma weierstrass_polynomial_valuation_exact (hW : minimal_weierstrass_equation val W) {x : K} (hx : 1 < val x) :
    val (weierstrass_cubic_polynomial W x) = val x ^ 3 := by
  rw [weierstrass_polynomial_expansion_valuation_height_bounds_5_3 hW, map_mul, valuation_of_four_is_one hW, one_mul, add_assoc]
  have ideal_restriction_norm_bound : val (W.a₄ * x + W.a₆) < val (x ^ 3) := by
    have h1 : val (W.a₄ * x + W.a₆) ≤ val x := by
      refine (Valuation.map_add _ _ _).trans (max_le ?_ (hW.a6_val_le_one.trans hx.le))
      rw [map_mul]
      exact mul_le_of_le_one_left' hW.val_a4_le_one
    refine h1.trans_lt ?_
    rw [map_pow]
    calc val x = val x ^ 1 := (pow_one _).symm
      _ < val x ^ 3 := pow_lt_pow_right₀ hx (by norm_num)
  rw [Valuation.map_add_eq_of_lt_left _ ideal_restriction_norm_bound, map_pow]

open Classical in
private lemma division_polynomial_valuation_product (hW : minimal_weierstrass_equation val W) (p : ℕ) (T : W.toAffine.Point) :
    val (division_polynomial_product W p T) = (∏ k ∈ Finset.Ico 1 p, val (weierstrass_cubic_polynomial W ((k • T).xRep 0))) ^ 2 := by
  rw [division_polynomial_product, map_div₀, map_pow, map_pow, hW.equiv_preserves_discriminant, one_pow, div_one, map_prod]

open Classical in
theorem division_polynomial_valuation_nonneg (hW : minimal_weierstrass_equation val W) {p : ℕ} {T : W.toAffine.Point}
    (h : ∀ k ∈ Finset.Ico 1 p, val ((k • T).xRep 0) ≤ 1) :
    val (division_polynomial_product W p T) ≤ 1 := by
  rw [division_polynomial_valuation_product hW]
  exact pow_le_one' (Finset.prod_le_one fun k hk => weierstrass_polynomial_valuation_bound hW (h k hk)) 2

open Classical in
theorem division_polynomial_valuation_exact_large (hW : minimal_weierstrass_equation val W) {p : ℕ} {T : W.toAffine.Point}
    (h : ∀ k ∈ Finset.Ico 1 p, 1 < val ((k • T).xRep 0)) :
    val (division_polynomial_product W p T) = ∏ k ∈ Finset.Ico 1 p, val ((k • T).xRep 0) ^ 6 := by
  rw [division_polynomial_valuation_product hW, Finset.prod_congr rfl fun k hk => weierstrass_polynomial_valuation_exact hW (h k hk),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← pow_mul]

end valuation_height_bounds_3
