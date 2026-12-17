module
public import Proofs.weierstrass_point_addition

@[expose] public section

namespace valuation_height_bounds_4

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {K : Type} [Field K] {val : Valuation K (WithZero (Multiplicative ℤ))}
  {W : WeierstrassCurve K}

private lemma with_zero_multiplicative_le_one {b c : WithZero (Multiplicative ℤ)} (hc : c ≠ 0)
    (h : b * c ≤ c) : b ≤ 1 := by
  have h' := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_assoc, mul_inv_cancel₀ hc, mul_one] at h'

open Classical in
theorem valuation_sum_x_coordinate_bound (hW : minimal_weierstrass_equation val W) {P Q : W.toAffine.Point} (hP : P ≠ 0)
    (hQ : Q ≠ 0) (hxP : 1 < val (P.xRep 0)) (hxQ : val (Q.xRep 0) ≤ 1) :
    val ((P + Q).xRep 0) ≤ 1 := by
  set x := P.xRep 0 with h_def_x
  set y := Q.xRep 0 with h_y_def_5
  set a := val x with a_norm_sq
  have imaginary_part_inequality : 1 ≤ a := hxP.le
  have hya : val y ≤ a := hxQ.trans imaginary_part_inequality
  have hyx : val y < val x := hxQ.trans_lt hxP
  have hxy : x ≠ y := fun h => hyx.ne (by rw [h])
  have ha0 : a ≠ 0 := ne_of_gt (zero_lt_one.trans hxP)
  have h_idempotent_4 : a ≤ a * a := le_mul_of_one_le_left' imaginary_part_inequality
  have h_imaginary_part_bound : 1 ≤ a * a := imaginary_part_inequality.trans h_idempotent_4
  have h2 : val (2 : K) = 1 := hW.quadratic_discr_formula
  have h4 : val (4 : K) = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have hb₂ : W.b₂ = 0 := by simp [WeierstrassCurve.b₂, hW.a₁_eq, hW.a₂_eq]
  have h_4 : W.b₄ = 2 * W.a₄ := by simp [WeierstrassCurve.b₄, hW.a₁_eq, hW.a₃_eq]
  have coefficients_integral : W.b₆ = 4 * W.a₆ := by simp [WeierstrassCurve.b₆, hW.a₃_eq]
  have coeff_integrality : W.b₈ = -W.a₄ ^ 2 := by
    simp [WeierstrassCurve.b₈, hW.a₁_eq, hW.a₂_eq, hW.a₃_eq]
  have hsum : val (x + y) ≤ a := Valuation.map_add_le _ le_rfl hya
  have H_product_rule : val (x * y) ≤ a := by
    rw [map_mul]
    simpa using mul_le_mul' (le_refl a) hxQ
  have h_kahler_diff : val (2 * W.a₄) ≤ 1 := by rw [map_mul, h2, one_mul]; exact hW.val_a4_le_one
  have h_val_four_w : val (4 * W.a₆) ≤ 1 := by rw [map_mul, h4, one_mul]; exact hW.a6_val_le_one
  have hs : val (weierstrass_chord_sum_expr W x y) ≤ a * a := by
    unfold weierstrass_chord_sum_expr
    rw [hb₂, h_4, coefficients_integral]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
    · rw [map_mul, map_mul, h2, one_mul]
      exact mul_le_mul' hsum H_product_rule
    · simp
    · rw [map_mul]
      exact (mul_le_mul' h_kahler_diff hsum).trans (by rw [one_mul]; exact h_idempotent_4)
    · exact h_val_four_w.trans h_imaginary_part_bound
  have ht : val (weierstrass_chord_product_sq W x y) ≤ a * a := by
    unfold weierstrass_chord_product_sq
    rw [h_4, coefficients_integral, coeff_integrality]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · rw [map_pow, sq]
      exact mul_le_mul' H_product_rule H_product_rule
    · rw [map_mul]
      exact (mul_le_mul' h_kahler_diff H_product_rule).trans (by rw [one_mul]; exact h_idempotent_4)
    · rw [map_mul]
      exact (mul_le_mul' h_val_four_w hsum).trans (by rw [one_mul]; exact h_idempotent_4)
    · rw [Valuation.map_neg, map_pow, sq]
      exact (mul_le_mul' hW.val_a4_le_one hW.val_a4_le_one).trans (by rw [one_mul]; exact h_imaginary_part_bound)
  have hU : val ((x - y) ^ 2) = a * a := by
    rw [map_pow, sq, Valuation.map_sub_eq_of_lt_left _ hyx]
  have h_all_in_k0 : a * a ≠ 0 := mul_ne_zero ha0 ha0
  obtain ⟨hr₁, hr₂⟩ := weierstrass_curve_point_addition_x_identities W hP hQ hxy
  set X := (P + Q).xRep 0
  set X' := (P - Q).xRep 0
  have h_idempotent_eq : val (X + X') ≤ 1 := by
    refine with_zero_multiplicative_le_one h_all_in_k0 ?_
    rw [← hU, ← map_mul, hr₁, hU]
    exact hs
  have h_property_4 : val (X * X') ≤ 1 := by
    refine with_zero_multiplicative_le_one h_all_in_k0 ?_
    rw [← hU, ← map_mul, hr₂, hU]
    exact ht
  by_contra hX
  rw [not_le] at hX
  by_cases hXe : val X' = val X
  · rw [map_mul, hXe] at h_property_4
    exact (one_lt_mul'' hX hX).not_ge h_property_4
  · rw [Valuation.map_add_of_distinct_val _ (Ne.symm hXe)] at h_idempotent_eq
    exact (hX.trans_le (le_max_left _ _)).not_ge h_idempotent_eq

open Classical in
theorem integral_point_condition_valuation_height_bounds_5.sub_2 (hW : minimal_weierstrass_equation val W) {S T : W.toAffine.Point}
    (hS : integral_point_condition_valuation_height_bounds_5 val S) (hT : integral_point_condition_valuation_height_bounds_5 val T) :
    integral_point_condition_valuation_height_bounds_5 val (S - T) := by
  rcases hT with rfl | hT
  · simpa using hS
  have valuation_subring_integral_2 : T ≠ 0 := by
    rintro rfl
    simp at hT
  by_contra hST
  unfold integral_point_condition_valuation_height_bounds_5 at hST
  push Not at hST
  obtain ⟨st_nonneg, h_st_pair⟩ := hST
  rcases hS with rfl | hS
  · rw [zero_sub, Affine.Point.xRep_neg] at h_st_pair
    exact hT.not_ge h_st_pair
  · have e : T + (S - T) = S := by abel
    have h := valuation_sum_x_coordinate_bound hW            valuation_subring_integral_2 st_nonneg hT h_st_pair
    rw [e] at h
    exact hS.not_ge h

end valuation_height_bounds_4
