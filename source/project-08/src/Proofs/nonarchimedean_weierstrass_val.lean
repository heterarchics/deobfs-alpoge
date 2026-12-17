module

public import Proofs.weierstrass_height_bounds_2

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve
open scoped Classical

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma nonarchimedean_val_add_dominant (boolean_component_weight : IsNonarchimedean v) {a b : K} (h : v b < v a) :
    v (a + b) = v a := by
  refine le_antisymm ((boolean_component_weight a b).trans (max_le le_rfl h.le)) ?_
  by_contra hlt
  push Not at hlt
  have h1 := boolean_component_weight (a + b) (-b)
  rw [add_neg_cancel_right, AbsoluteValue.map_neg] at h1
  exact absurd h1 (not_le.mpr (max_lt hlt h))

private lemma nonarchimedean_val_add_lt (boolean_component_weight : IsNonarchimedean v) {a b : K} {c : ℝ} (ha : v a < c)
    (hb : v b < c) : v (a + b) < c :=
  (boolean_component_weight a b).trans_lt (max_lt ha hb)

private lemma nonarch_triangle_ineq (boolean_component_weight : IsNonarchimedean v) {a b : K} {c : ℝ} (ha : v a ≤ c)
    (hb : v b ≤ c) : v (a + b) ≤ c :=
  (boolean_component_weight a b).trans (max_le ha hb)

private lemma nonarch_nat_le_one (boolean_component_weight : IsNonarchimedean v) (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact nonarch_triangle_ineq boolean_component_weight ih (by simp)

private lemma nonarchimedean_val_two_eq_one (boolean_component_weight : IsNonarchimedean v) {p : ℕ} (hp : p.Prime) (p_ge_five : 5 ≤ p)
    (hvp : v (p : K) < 1) : v (2 : K) = 1 := by
  have h_two_pow_bound : v (2 : K) ≤ 1 := by simpa using nonarch_nat_le_one boolean_component_weight (K := K) 2
  refine le_antisymm h_two_pow_bound ?_
  by_contra h2
  push Not at h2
  obtain ⟨m, hm⟩ : Odd p := hp.odd_of_ne_two (by omega)
  have h1 : (1 : K) = p + -(2 * m) := by rw [hm]; push_cast; ring
  have hlt : v (1 : K) < 1 := by
    rw [h1]
    refine nonarchimedean_val_add_lt boolean_component_weight hvp ?_
    rw [AbsoluteValue.map_neg, map_mul]
    have hm1 := nonarch_nat_le_one boolean_component_weight (K := K) m
    have h_pow_le_pow_7 : 0 ≤ v (2 : K) := v.nonneg _
    nlinarith
  simp at hlt

private lemma weierstrass_neg_y_squared {W : WeierstrassCurve K} {x y : K} (h : W.toAffine.Equation x y) :
    (y - W.toAffine.negY x y) ^ 2 = weierstrass_cubic_polynomial W x := by
  rw [Affine.equation_iff] at h
  simp only [Affine.negY, weierstrass_cubic_polynomial, b₂, b₄, b₆]
  linear_combination 4 * h

private lemma discriminant_val_equals_b8_val (boolean_component_weight : IsNonarchimedean v) {W : WeierstrassCurve K} (hN : minimal_model_condition v W) :
    v W.Δ = v W.b₈ := by
  obtain ⟨hb2, h_vanishing_lift, h_last_component_5, h_scaled_degree_bound, hn_last⟩ := hN
  have h0 : 0 < v W.b₈ := v.pos hn_last
  have h4 : 0 ≤ v W.b₄ := v.nonneg _
  have reduction_coordinate_height_dichotomy : 0 ≤ v W.b₆ := v.nonneg _
  have h_v_eight_le_one : v (8 : K) ≤ 1 := by simpa using nonarch_nat_le_one boolean_component_weight (K := K) 8
  have h_val_le_one_2 : v (27 : K) ≤ 1 := by simpa using nonarch_nat_le_one boolean_component_weight (K := K) 27
  have exp_lower_bound : v (9 : K) ≤ 1 := by simpa using nonarch_nat_le_one boolean_component_weight (K := K) 9
  have z_sub_x_ne_zero : 0 ≤ v (8 : K) := v.nonneg _
  have h_exp_lower_bound : 0 ≤ v (27 : K) := v.nonneg _
  have h_sub_ne_zero : 0 ≤ v (9 : K) := v.nonneg _
  have hsq : v W.b₈ ^ 2 < v W.b₈ := by nlinarith
  have h_b4_cube_le_b8_sq : v W.b₄ ^ 3 ≤ v W.b₈ ^ 2 := by
    calc v W.b₄ ^ 3 ≤ v W.b₈ ^ 3 := by gcongr
      _ ≤ v W.b₈ ^ 2 := pow_le_pow_of_le_one h0.le h_scaled_degree_bound.le (by norm_num)
  rw [Δ, show -W.b₂ ^ 2 * W.b₈ - 8 * W.b₄ ^ 3 - 27 * W.b₆ ^ 2 + 9 * W.b₂ * W.b₄ * W.b₆ =
      -(W.b₂ ^ 2 * W.b₈) + (-(8 * W.b₄ ^ 3) + -(27 * W.b₆ ^ 2) + 9 * W.b₂ * W.b₄ * W.b₆) by ring]
  rw [nonarchimedean_val_add_dominant boolean_component_weight]
  · rw [AbsoluteValue.map_neg, map_mul, map_pow, hb2, one_pow, one_mul]
  · rw [AbsoluteValue.map_neg, map_mul, map_pow, hb2, one_pow, one_mul]
    refine nonarchimedean_val_add_lt boolean_component_weight (nonarchimedean_val_add_lt boolean_component_weight ?_ ?_) ?_
    · rw [AbsoluteValue.map_neg, map_mul, map_pow]
      nlinarith [pow_nonneg h4 3]
    · rw [AbsoluteValue.map_neg, map_mul, map_pow]
      have : v W.b₆ ^ 2 ≤ v W.b₈ ^ 2 := by gcongr
      nlinarith [pow_nonneg reduction_coordinate_height_dichotomy 2]
    · rw [map_mul, map_mul, map_mul, hb2, mul_one]
      have : v W.b₄ * v W.b₆ ≤ v W.b₈ ^ 2 := by rw [sq]; exact mul_le_mul h_vanishing_lift h_last_component_5 reduction_coordinate_height_dichotomy h0.le
      nlinarith [mul_nonneg h4 reduction_coordinate_height_dichotomy]

private lemma cubic_val_cubed (boolean_component_weight : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hN : minimal_model_condition v W) (h2 : v (2 : K) = 1) {x : K} (hx : 1 < v x) :
    v (weierstrass_cubic_polynomial W x) = v x ^ 3 := by
  obtain ⟨hb2, h_vanishing_lift, h_last_component_5, h_scaled_degree_bound, -⟩ := id hN
  have h4 : v (4 : K) = 1 := by rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have h_aux_bound_cubed : v W.b₄ < 1 := h_vanishing_lift.trans_lt h_scaled_degree_bound
  have v_b6_lt_one : v W.b₆ < 1 := h_last_component_5.trans_lt h_scaled_degree_bound
  have iterate_bound_8 : 0 ≤ v W.b₄ := v.nonneg _
  have hx2 : v x ^ 2 < v x ^ 3 := pow_lt_pow_right₀ hx (by norm_num)
  have hx1 : v x < v x ^ 2 := by nlinarith
  unfold weierstrass_cubic_polynomial
  rw [add_assoc, add_assoc, nonarchimedean_val_add_dominant boolean_component_weight]
  · rw [map_mul, map_pow, h4, one_mul]
  · rw [map_mul, map_pow, h4, one_mul]
    refine nonarchimedean_val_add_lt boolean_component_weight ?_ (nonarchimedean_val_add_lt boolean_component_weight ?_ ?_)
    · rw [map_mul, map_pow, hb2, one_mul]
      exact hx2
    · rw [map_mul, map_mul, h2, one_mul]
      nlinarith
    · nlinarith

private lemma doubling_x_coord_val_eq_one (boolean_component_weight : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hN : minimal_model_condition v W) (h2 : v (2 : K) = 1) {x y : K} (h : W.toAffine.Nonsingular x y)
    (hy : y ≠ W.toAffine.negY x y) (hx : v x = 1) (hψ : v (weierstrass_cubic_polynomial W x) < 1) :
    1 < v ((Affine.Point.some x y h + Affine.Point.some x y h).xRep 0) := by
  obtain ⟨-, h_vanishing_lift, h_last_component_5, h_scaled_degree_bound, -⟩ := id hN
  rw [Affine.Point.xRep_add_self_of_Y_ne h hy]
  simp only [Matrix.cons_val_zero]
  have psi_zero_eq : weierstrass_cubic_polynomial W x ≠ 0 := by
    rw [← weierstrass_neg_y_squared h.1]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hy)
  change 1 < v ((x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) / weierstrass_cubic_polynomial W x)
  have hnum : v (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) = 1 := by
    rw [show x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ =
      x ^ 4 + -(W.b₄ * x ^ 2 + 2 * W.b₆ * x + W.b₈) by ring]
    rw [nonarchimedean_val_add_dominant boolean_component_weight] <;> rw [map_pow, hx, one_pow]
    rw [AbsoluteValue.map_neg]
    refine nonarchimedean_val_add_lt boolean_component_weight (nonarchimedean_val_add_lt boolean_component_weight ?_ ?_) h_scaled_degree_bound
    · rw [map_mul, map_pow, hx, one_pow, mul_one]
      exact h_vanishing_lift.trans_lt h_scaled_degree_bound
    · rw [map_mul, map_mul, h2, hx, one_mul, mul_one]
      exact h_last_component_5.trans_lt h_scaled_degree_bound
  rw [map_div₀, hnum, one_lt_div (v.pos psi_zero_eq)]
  exact hψ

private lemma doubling_x_coord_val_gt_one (boolean_component_weight : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hN : minimal_model_condition v W) (h2 : v (2 : K) = 1) {x y : K} (h : W.toAffine.Nonsingular x y)
    (hx : 1 < v x) :
    Affine.Point.some x y h + Affine.Point.some x y h = 0 ∨
      1 < v ((Affine.Point.some x y h + Affine.Point.some x y h).xRep 0) := by
  by_cases hy : y = W.toAffine.negY x y
  · exact Or.inl (Affine.Point.add_self_of_Y_eq hy)
  right
  obtain ⟨-, h_vanishing_lift, h_last_component_5, h_scaled_degree_bound, -⟩ := id hN
  rw [Affine.Point.xRep_add_self_of_Y_ne h hy]
  simp only [Matrix.cons_val_zero]
  change 1 < v ((x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) / weierstrass_cubic_polynomial W x)
  have hx0 : 0 < v x := by linarith
  have hx2 : v x ^ 2 < v x ^ 4 := pow_lt_pow_right₀ hx (by norm_num)
  have hx1 : v x < v x ^ 4 := by nlinarith
  have iterate_bound_8 : 0 ≤ v W.b₄ := v.nonneg _
  have hnum : v (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) = v x ^ 4 := by
    rw [show x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ =
      x ^ 4 + -(W.b₄ * x ^ 2 + 2 * W.b₆ * x + W.b₈) by ring]
    rw [nonarchimedean_val_add_dominant boolean_component_weight] <;> rw [map_pow]
    rw [AbsoluteValue.map_neg]
    refine nonarchimedean_val_add_lt boolean_component_weight (nonarchimedean_val_add_lt boolean_component_weight ?_ ?_) (by nlinarith)
    · rw [map_mul, map_pow]
      nlinarith
    · rw [map_mul, map_mul, h2, one_mul]
      have v_b6_lt_one : v W.b₆ < 1 := h_last_component_5.trans_lt h_scaled_degree_bound
      nlinarith [v.nonneg W.b₆]
  rw [map_div₀, hnum, cubic_val_cubed boolean_component_weight hN h2 hx,
    show v x ^ 4 = v x * v x ^ 3 by ring, mul_div_cancel_right₀ _ (by positivity)]
  exact hx

private lemma addition_y_coord_val_gt_one (boolean_component_weight : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hN : minimal_model_condition v W) (h2 : v (2 : K) = 1) {x₁ x₂ single_element_monomial witt_index_inl : K} (hx : x₁ ≠ x₂)
    (hx₁ : 1 < v x₁) (hx₂ : 1 < v x₂)
    (hsum : (witt_index_inl + single_element_monomial) * (x₁ - x₂) ^ 2 = 2 * x₁ * x₂ * (x₁ + x₂) + W.b₂ * x₁ * x₂ +
      W.b₄ * (x₁ + x₂) + W.b₆)
    (H_product_rule : single_element_monomial * witt_index_inl * (x₁ - x₂) ^ 2 =
      x₁ ^ 2 * x₂ ^ 2 - W.b₄ * x₁ * x₂ - W.b₆ * (x₁ + x₂) - W.b₈) :
    1 < v single_element_monomial := by
  obtain ⟨hb2, h_vanishing_lift, h_last_component_5, h_scaled_degree_bound, -⟩ := id hN
  have hδ : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  set r₁ := v x₁ with hr₁
  set r₂ := v x₂ with hr₂
  have hR : v (x₁ + x₂) ≤ max r₁ r₂ := boolean_component_weight x₁ x₂
  have hD : v (x₁ - x₂) ≤ max r₁ r₂ := by
    rw [sub_eq_add_neg]
    exact (boolean_component_weight _ _).trans (by rw [AbsoluteValue.map_neg])
  have h_r_nonneg : 1 < max r₁ r₂ := lt_max_of_lt_left hx₁
  have h_num_pow_eq_one : max r₁ r₂ < r₁ * r₂ := max_lt (by nlinarith) (by nlinarith)
  have hsq : r₁ * r₂ < (r₁ * r₂) ^ 2 := by nlinarith
  have h_aux_bound_cubed : v W.b₄ < 1 := h_vanishing_lift.trans_lt h_scaled_degree_bound
  have v_b6_lt_one : v W.b₆ < 1 := h_last_component_5.trans_lt h_scaled_degree_bound
  have iterate_bound_8 : 0 ≤ v W.b₄ := v.nonneg _
  have h_nonneg_b6 : 0 ≤ v W.b₆ := v.nonneg _
  have hs0 : 0 ≤ v (x₁ + x₂) := v.nonneg _
  have hG : v (x₁ ^ 2 * x₂ ^ 2 - W.b₄ * x₁ * x₂ - W.b₆ * (x₁ + x₂) - W.b₈) = (r₁ * r₂) ^ 2 := by
    rw [show x₁ ^ 2 * x₂ ^ 2 - W.b₄ * x₁ * x₂ - W.b₆ * (x₁ + x₂) - W.b₈ =
      (x₁ * x₂) ^ 2 + -(W.b₄ * x₁ * x₂ + W.b₆ * (x₁ + x₂) + W.b₈) by ring]
    rw [nonarchimedean_val_add_dominant boolean_component_weight] <;> rw [map_pow, map_mul]
    rw [AbsoluteValue.map_neg]
    refine nonarchimedean_val_add_lt boolean_component_weight (nonarchimedean_val_add_lt boolean_component_weight ?_ ?_) (by nlinarith)
    · rw [map_mul, map_mul]
      have : v W.b₄ * r₁ * r₂ ≤ 1 * r₁ * r₂ := by gcongr
      nlinarith
    · rw [map_mul]
      have : v W.b₆ * v (x₁ + x₂) ≤ 1 * max r₁ r₂ := by gcongr
      nlinarith
  have hA : v (2 * x₁ * x₂ * (x₁ + x₂) + W.b₂ * x₁ * x₂ + W.b₄ * (x₁ + x₂) + W.b₆) ≤
      r₁ * r₂ * max r₁ r₂ := by
    have h_one_le_u_div : r₁ * r₂ ≤ r₁ * r₂ * max r₁ r₂ := by nlinarith
    refine nonarch_triangle_ineq boolean_component_weight (nonarch_triangle_ineq boolean_component_weight (nonarch_triangle_ineq boolean_component_weight ?_ ?_) ?_) ?_
    · rw [map_mul, map_mul, map_mul, h2, one_mul]
      exact mul_le_mul_of_nonneg_left hR (by positivity)
    · rw [map_mul, map_mul, hb2, one_mul]
      exact h_one_le_u_div
    · rw [map_mul]
      have : v W.b₄ * v (x₁ + x₂) ≤ 1 * max r₁ r₂ := by gcongr
      nlinarith
    · nlinarith
  have hs := congrArg v hsum
  rw [map_mul, map_pow] at hs
  have hq := congrArg v H_product_rule
  rw [map_mul, map_mul, map_pow, hG] at hq
  have discriminant_pos : 0 < v (x₁ - x₂) ^ 2 := pow_pos (v.pos hδ) 2
  have h_obtain_mid : v (x₁ - x₂) ^ 2 ≤ max r₁ r₂ ^ 2 := pow_le_pow_left₀ (v.nonneg _) hD 2
  have affine_extension_pullback : max r₁ r₂ ^ 2 < (r₁ * r₂) ^ 2 := pow_lt_pow_left₀ h_num_pow_eq_one (by linarith) (by norm_num)
  by_contra hlt
  push Not at hlt
  have hp0 : 0 ≤ v single_element_monomial := v.nonneg _
  have hm0 : 0 ≤ v witt_index_inl := v.nonneg _
  have ht : 1 < v witt_index_inl := by
    by_contra ht
    push Not at ht
    have hd_one_one : v single_element_monomial * v witt_index_inl ≤ 1 := by nlinarith
    have : v single_element_monomial * v witt_index_inl * v (x₁ - x₂) ^ 2 ≤ 1 * v (x₁ - x₂) ^ 2 :=
      mul_le_mul_of_nonneg_right hd_one_one discriminant_pos.le
    linarith
  rw [nonarchimedean_val_add_dominant boolean_component_weight (show v single_element_monomial < v witt_index_inl by linarith)] at hs
  have h3 : v single_element_monomial * (v witt_index_inl * v (x₁ - x₂) ^ 2) ≤ 1 * (v witt_index_inl * v (x₁ - x₂) ^ 2) :=
    mul_le_mul_of_nonneg_right hlt (by positivity)
  have h4 : (r₁ * r₂) ^ 2 ≤ r₁ * r₂ * max r₁ r₂ := by nlinarith
  nlinarith

private lemma addition_x_coord_val_gt_one (boolean_component_weight : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hN : minimal_model_condition v W) (h2 : v (2 : K) = 1) {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂)
    (hx₁ : 1 < v x₁) (hx₂ : 1 < v x₂) :
    1 < v ((Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂).xRep 0) := by
  obtain ⟨hb2, h_vanishing_lift, h_last_component_5, h_scaled_degree_bound, -⟩ := id hN
  rw [Affine.Point.xRep_add_of_X_ne h₁ h₂ hx]
  simp only [Matrix.cons_val_zero]
  change 1 < v (((y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) -
    (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) / (x₁ - x₂) ^ 2)
  have e₁ : y₁ ^ 2 + W.a₁ * x₁ * y₁ + W.a₃ * y₁ = x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆ :=
    (Affine.equation_iff _ _).mp h₁.1
  have e₂ : y₂ ^ 2 + W.a₁ * x₂ * y₂ + W.a₃ * y₂ = x₂ ^ 3 + W.a₂ * x₂ ^ 2 + W.a₄ * x₂ + W.a₆ :=
    (Affine.equation_iff _ _).mp h₂.1
  have hδ : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  set single_element_monomial := ((y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) -
    (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) / (x₁ - x₂) ^ 2 with hxp
  set witt_index_inl := ((y₁ + y₂ + W.a₁ * x₂ + W.a₃) ^ 2 +
    W.a₁ * (y₁ + y₂ + W.a₁ * x₂ + W.a₃) * (x₁ - x₂) -
    (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) / (x₁ - x₂) ^ 2 with hxm
  have hp : single_element_monomial * (x₁ - x₂) ^ 2 = (y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) -
      (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hδ)
  have hm : witt_index_inl * (x₁ - x₂) ^ 2 = (y₁ + y₂ + W.a₁ * x₂ + W.a₃) ^ 2 +
      W.a₁ * (y₁ + y₂ + W.a₁ * x₂ + W.a₃) * (x₁ - x₂) -
      (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hδ)
  clear_value single_element_monomial witt_index_inl
  have hsum : (witt_index_inl + single_element_monomial) * (x₁ - x₂) ^ 2 = 2 * x₁ * x₂ * (x₁ + x₂) + W.b₂ * x₁ * x₂ +
      W.b₄ * (x₁ + x₂) + W.b₆ := by
    rw [add_mul, hp, hm]
    simp only [b₂, b₄, b₆]
    linear_combination 2 * e₁ + 2 * e₂
  have monomial_expansion : (single_element_monomial * (x₁ - x₂) ^ 2) * (witt_index_inl * (x₁ - x₂) ^ 2) = (x₁ ^ 2 * x₂ ^ 2 - W.b₄ * x₁ * x₂ -
      W.b₆ * (x₁ + x₂) - W.b₈) * (x₁ - x₂) ^ 2 := by
    rw [hp, hm]
    linear_combination (norm := skip)
      (2 * x₁ * x₂ * (x₁ + x₂) + W.b₂ * x₁ * x₂ + W.b₄ * (x₁ + x₂) + W.b₆ - weierstrass_cubic_polynomial W x₂ +
        (y₁ ^ 2 + W.a₁ * x₁ * y₁ + W.a₃ * y₁ - (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆)) -
        3 * (y₂ ^ 2 + W.a₁ * x₂ * y₂ + W.a₃ * y₂ -
          (x₂ ^ 3 + W.a₂ * x₂ ^ 2 + W.a₄ * x₂ + W.a₆))) * e₁ +
      (2 * x₁ * x₂ * (x₁ + x₂) + W.b₂ * x₁ * x₂ + W.b₄ * (x₁ + x₂) + W.b₆ - weierstrass_cubic_polynomial W x₁ +
        (y₁ ^ 2 + W.a₁ * x₁ * y₁ + W.a₃ * y₁ - (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆)) +
        (y₂ ^ 2 + W.a₁ * x₂ * y₂ + W.a₃ * y₂ - (x₂ ^ 3 + W.a₂ * x₂ ^ 2 + W.a₄ * x₂ + W.a₆))) * e₂
    simp only [weierstrass_cubic_polynomial, b₂, b₄, b₆, b₈]
    ring
  have H_product_rule : single_element_monomial * witt_index_inl * (x₁ - x₂) ^ 2 =
      x₁ ^ 2 * x₂ ^ 2 - W.b₄ * x₁ * x₂ - W.b₆ * (x₁ + x₂) - W.b₈ := by
    refine mul_right_cancel₀ (pow_ne_zero 2 hδ) ?_
    linear_combination monomial_expansion
  exact addition_y_coord_val_gt_one boolean_component_weight hN h2 hx hx₁ hx₂ hsum H_product_rule

private lemma add_preserves_large_val (boolean_component_weight : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hN : minimal_model_condition v W) (h2 : v (2 : K) = 1) {P Q : W.toAffine.Point}
    (hP : P = 0 ∨ 1 < v (P.xRep 0)) (hQ : Q = 0 ∨ 1 < v (Q.xRep 0)) :
    P + Q = 0 ∨ 1 < v ((P + Q).xRep 0) := by
  rcases hP with rfl | hP
  · rwa [zero_add]
  rcases hQ with rfl | hQ
  · rw [add_zero]
    exact Or.inr hP
  cases P with
  | zero => simp [← Affine.Point.zero_def] at hP
  | some x₁ y₁ h₁ =>
  cases Q with
  | zero => simp [← Affine.Point.zero_def] at hQ
  | some x₂ y₂ h₂ =>
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hP hQ
  by_cases hx : x₁ = x₂
  · subst hx
    rcases Affine.Y_eq_of_X_eq h₁.1 h₂.1 rfl with rfl | hy
    · exact doubling_x_coord_val_gt_one boolean_component_weight hN h2 h₁ hP
    · exact Or.inl (Affine.Point.add_of_Y_eq rfl hy)
  · exact Or.inr (addition_x_coord_val_gt_one boolean_component_weight hN h2 h₁ h₂ hx hP hQ)

private lemma scalar_mult_preserves_large_val (boolean_component_weight : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hN : minimal_model_condition v W) (h2 : v (2 : K) = 1) {R : W.toAffine.Point}
    (hR : R = 0 ∨ 1 < v (R.xRep 0)) (m : ℕ) : m • R = 0 ∨ 1 < v ((m • R).xRep 0) := by
  induction m with
  | zero => exact Or.inl (zero_nsmul R)
  | succ m ih =>
    rw [succ_nsmul]
    exact add_preserves_large_val boolean_component_weight hN h2 ih hR

private lemma torsion_point_x_val_nonneg (boolean_component_weight : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hN : minimal_model_condition v W) (h2 : v (2 : K) = 1) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {Q : W.toAffine.Point} (hpQ : p • Q = 0) (hQ : Q ≠ 0) (hpos : local_height_point v W Q = 1) :
    1 ≤ v (weierstrass_cubic_polynomial W (Q.xRep 0)) := by
  have hodd : (p + 1) / 2 * 2 = p + 1 := by
    have := hp.odd_of_ne_two hp2
    obtain ⟨m, rfl⟩ := this
    omega
  have h_transpose_mul_inv : ((p + 1) / 2) • (Q + Q) = Q := by
    rw [← two_nsmul, smul_smul, hodd, succ_nsmul, hpQ, zero_add]
  cases Q with
  | zero => exact absurd (Affine.Point.zero_def).symm hQ
  | some x y h =>
  have h_scaled_degree_bound := hN.2.2.2.1
  have hx : 1 ≤ v x := by
    by_contra hlt
    push Not at hlt
    have hsq : √(v W.b₈) < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using h_scaled_degree_bound)
    have : local_height_point v W (Affine.Point.some x y h) < 1 := by
      unfold local_height_point
      simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
      exact max_lt (min_lt_of_left_lt hlt) hsq
    linarith
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
  by_contra hψ
  push Not at hψ
  have hx1 : v x = 1 := by
    refine le_antisymm (not_lt.mp fun h' => ?_) hx
    rw [cubic_val_cubed boolean_component_weight hN h2 h'] at hψ
    have : 1 < v x ^ 3 := one_lt_pow₀ h' (by norm_num)
    linarith
  have hy : y ≠ W.toAffine.negY x y := by
    intro hy
    rw [Affine.Point.add_self_of_Y_eq hy, nsmul_zero] at h_transpose_mul_inv
    exact hQ h_transpose_mul_inv.symm
  have hD := doubling_x_coord_val_eq_one boolean_component_weight hN h2 h hy hx1 hψ
  rcases scalar_mult_preserves_large_val boolean_component_weight hN h2 (Or.inr hD) ((p + 1) / 2) with h0 | h1
  · rw [h_transpose_mul_inv] at h0
    exact hQ h0
  · rw [h_transpose_mul_inv] at h1
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h1
    linarith

theorem division_polynomial_valuation_bound_holds : division_polynomial_valuation_bound_valuation_height_bounds_5_3 := by
  intro K _ v W p T boolean_component_weight hN hp p_ge_five hvp hT hpos
  have h2 := nonarchimedean_val_two_eq_one boolean_component_weight hp p_ge_five hvp
  have hΔ := discriminant_val_equals_b8_val boolean_component_weight hN
  have h_v_pos : 0 < v W.b₈ := v.pos hN.2.2.2.2
  have hpT : p • T = 0 := hT ▸ addOrderOf_nsmul_eq_zero T
  have hk : ∀ k ∈ Finset.Ico 1 p, 1 ≤ v (weierstrass_cubic_polynomial W ((k • T).xRep 0)) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    refine torsion_point_x_val_nonneg boolean_component_weight hN h2 hp (by omega) ?_ ?_ (hpos k)
    · rw [smul_comm, hpT, smul_zero]
    · intro h0
      have := addOrderOf_dvd_of_nsmul_eq_zero h0
      rw [hT] at this
      have := Nat.le_of_dvd (by omega) this
      omega
  unfold division_polynomial_product
  rw [map_div₀, map_pow, map_pow, map_prod, hΔ]
  have h1 : 1 ≤ ∏ k ∈ Finset.Ico 1 p, v (weierstrass_cubic_polynomial W ((k • T).xRep 0)) := Finset.one_le_prod₀ hk
  rw [div_mul_cancel₀ _ (pow_ne_zero _ h_v_pos.ne')]
  exact one_le_pow₀ h1

end valuation_height_bounds_4
