module

public import Proofs.torsion_valuation_height
public import Proofs.elliptic_addition_poly

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField WeierstrassCurve

section section_name_11

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (D : Γ)

private def scaled_val (k : ℕ) (a : K) : Γ := v a ^ 12 / D ^ k

private lemma scaled_val_mul (k l : ℕ) (a b : K) :
    scaled_val v D (k + l) (a * b) = scaled_val v D k a * scaled_val v D l b := by
  simp only [scaled_val, map_mul, mul_pow, pow_add, mul_div_mul_comm]

private lemma scaled_val_unit_invariant (k : ℕ) {u : K} (hu : v u = 1) (a : K) :
    scaled_val v D k (u * a) = scaled_val v D k a := by
  simp only [scaled_val, map_mul, hu, one_mul]

private lemma scaled_valuation_negation_invariance (k : ℕ) (a : K) : scaled_val v D k (-a) = scaled_val v D k a := by
  simp only [scaled_val, Valuation.map_neg]

private lemma scaled_val_monotone (k : ℕ) {a b : K} (h : v a ≤ v b) :
    scaled_val v D k a ≤ scaled_val v D k b := by
  simp only [scaled_val, div_eq_mul_inv]
  exact mul_le_mul_left (pow_le_pow_left' h 12) _

private lemma scaled_valuation_triangle_inequality (k : ℕ) (a b : K) :
    scaled_val v D k (a + b) ≤ max (scaled_val v D k a) (scaled_val v D k b) := by
  rcases le_max_iff.1 (v.map_add a b) with h | h
  · exact le_max_of_le_left (scaled_val_monotone v D k h)
  · exact le_max_of_le_right (scaled_val_monotone v D k h)

private lemma scaled_val_add_eq_max (k : ℕ) {a b : K} (h : scaled_val v D k b < scaled_val v D k a) :
    scaled_val v D k (a + b) = scaled_val v D k a := by
  have boolean_component_weight : v b < v a := not_le.mp fun hc => absurd (scaled_val_monotone v D k hc) (not_le.mpr h)
  rw [scaled_val, v.map_add_eq_of_lt_left boolean_component_weight, scaled_val]

private lemma scaled_val_add_le_one {k : ℕ} {a b : K} (ha : scaled_val v D k a ≤ 1)
    (hb : scaled_val v D k b ≤ 1) : scaled_val v D k (a + b) ≤ 1 :=
  (scaled_valuation_triangle_inequality v D k a b).trans (max_le ha hb)

private lemma scaled_val_add_lt_one {k : ℕ} {a b : K} (ha : scaled_val v D k a < 1)
    (hb : scaled_val v D k b < 1) : scaled_val v D k (a + b) < 1 :=
  (scaled_valuation_triangle_inequality v D k a b).trans_lt (max_lt ha hb)

private lemma sub_le_one {k : ℕ} {a b : K} (ha : scaled_val v D k a ≤ 1)
    (hb : scaled_val v D k b ≤ 1) : scaled_val v D k (a - b) ≤ 1 := by
  rw [sub_eq_add_neg]
  exact scaled_val_add_le_one v D ha (by rwa [scaled_valuation_negation_invariance])

private lemma sub_lt_one {k : ℕ} {a b : K} (ha : scaled_val v D k a < 1)
    (hb : scaled_val v D k b < 1) : scaled_val v D k (a - b) < 1 := by
  rw [sub_eq_add_neg]
  exact scaled_val_add_lt_one v D ha (by rwa [scaled_valuation_negation_invariance])

private lemma mul_le_one_x {k l : ℕ} {a b : K} (ha : scaled_val v D k a ≤ 1)
    (hb : scaled_val v D l b ≤ 1) : scaled_val v D (k + l) (a * b) ≤ 1 := by
  rw [scaled_val_mul]
  exact mul_le_one' ha hb

private lemma mul_lt_one_of_left_lt {k l : ℕ} {a b : K} (ha : scaled_val v D k a < 1)
    (hb : scaled_val v D l b ≤ 1) : scaled_val v D (k + l) (a * b) < 1 := by
  rw [scaled_val_mul]
  exact (mul_le_of_le_one_right' hb).trans_lt ha

private lemma product_lower_bound_valuation_height_bounds_5 {k l : ℕ} {a b c : K} (hc : c = a * b)
    (hc1 : ¬scaled_val v D (k + l) c < 1) (ha : scaled_val v D k a < 1) :
    1 < scaled_val v D l b := by
  by_contra hb
  rw [hc] at hc1
  exact hc1 (mul_lt_one_of_left_lt v D ha (not_lt.mp hb))

private lemma power_val_bound_le {n e m k : ℕ} (hn : n * e = 12) (hk : m * e = k)
    (hD : D ≠ 0) {a : K} (h : v (a ^ n) ≤ D ^ m) : scaled_val v D k a ≤ 1 := by
  rw [scaled_val, div_le_one₀ (pow_pos (zero_lt_iff.2 hD) _), ← hn, ← hk, pow_mul, pow_mul,
    ← map_pow]
  exact pow_le_pow_left' h e

private lemma power_val_bound_lt {n e m k : ℕ} (hn : n * e = 12) (hk : m * e = k)
    (he : e ≠ 0) (hD : D ≠ 0) {a : K} (h : v (a ^ n) < D ^ m) : scaled_val v D k a < 1 := by
  rw [scaled_val, div_lt_one₀ (pow_pos (zero_lt_iff.2 hD) _), ← hn, ← hk, pow_mul, pow_mul,
    ← map_pow]
  exact pow_lt_pow_left₀ h zero_le he

private lemma norm_gt_two_implies_val_bound (hD : D ≠ 0) {a : K} (h : 1 < scaled_val v D 2 a) :
    D < v (a ^ 6) := by
  by_contra hc
  have hle : v a ^ 12 ≤ D ^ 2 := by
    calc v a ^ 12 = v (a ^ 6) ^ 2 := by rw [map_pow, ← pow_mul]
      _ ≤ D ^ 2 := pow_le_pow_left' (not_lt.mp hc) 2
  exact (not_le.mpr h) ((div_le_one₀ (pow_pos (zero_lt_iff.2 hD) _)).2 hle)

private lemma val_eq_D_implies_norm_eq_one (hD : D ≠ 0) {a : K} (ha : v a = D) :
    scaled_val v D 12 a = 1 := by
  rw [scaled_val, ha]
  exact div_self (pow_ne_zero _ hD)

private lemma product_eq_one_in_with_zero {a b : Γ} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) :
    a = 1 := by
  refine le_antisymm ha (not_lt.mp fun hlt => ?_)
  have := (mul_le_of_le_one_right' hb (a := a)).trans_lt hlt
  rw [h] at this
  exact lt_irrefl _ this

private lemma val_two_three_power_product (global_presentation_existence_conjecture_trivial : v 2 = 1) (h_projection : v 3 = 1) (a b : ℕ) :
    v ((2 : K) ^ a * 3 ^ b) = 1 := by
  simp only [map_mul, map_pow, global_presentation_existence_conjecture_trivial, h_projection, one_pow, one_mul]

end section_name_11

section step_function_structure_matrix_step_filtration_foundations

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

private lemma weierstrass_transformed_equation {W : WeierstrassCurve K} {x y : K} (h : W.toAffine.Equation x y) :
    432 * (2 * y + W.a₁ * x + W.a₃) ^ 2 =
      (12 * x + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x + W.b₂) - 2 * W.c₆ := by
  rw [Affine.equation_iff] at h
  simp only [b₂, b₄, b₆, c₄, c₆]
  linear_combination 1728 * h

private lemma doubling_x_minus_c4_not_small (W : WeierstrassCurve K) (global_presentation_existence_conjecture_trivial : v 2 = 1)
    (h_projection : v 3 = 1) (hD : v W.Δ ≠ 0) (hc₄ : scaled_val v (v W.Δ) 4 W.c₄ ≤ 1)
    (c6_ne_zero : scaled_val v (v W.Δ) 6 W.c₆ ≤ 1) {X Y : K}
    (hXY : 432 * Y ^ 2 = X ^ 3 - 3 * W.c₄ * X - 2 * W.c₆) (hX : scaled_val v (v W.Δ) 2 X ≤ 1)
    (hY : scaled_val v (v W.Δ) 3 Y < 1) : ¬scaled_val v (v W.Δ) 4 (X * X - W.c₄) < 1 := by
  intro hg
  have fiber_product_construction : 3456 * W.Δ = (X * X - W.c₄) * (W.c₄ * (X * X) - W.c₆ * X - 2 * (W.c₄ * W.c₄)) -
      432 * (Y * Y * (W.c₄ * X - W.c₆)) := by
    linear_combination 2 * W.c_relation + (W.c₄ * X - W.c₆) * hXY
  have h2 : v (2 : K) = 1 := global_presentation_existence_conjecture_trivial
  have h_log_432 : v (432 : K) = 1 := by
    have := val_two_three_power_product v global_presentation_existence_conjecture_trivial h_projection 4 3
    norm_num at this
    exact this
  have h_log_bound_15 : v (3456 : K) = 1 := by
    have := val_two_three_power_product v global_presentation_existence_conjecture_trivial h_projection 7 3
    norm_num at this
    exact this
  have hh : scaled_val v (v W.Δ) 8
      (W.c₄ * (X * X) - W.c₆ * X - 2 * (W.c₄ * W.c₄)) ≤ 1 := by
    refine sub_le_one v _ (sub_le_one v _ ?_ ?_) ?_
    · exact mul_le_one_x v _ (k := 4) (l := 4) hc₄ (mul_le_one_x v _ hX hX)
    · exact mul_le_one_x v _ (k := 6) (l := 2) c6_ne_zero hX
    · rw [scaled_val_unit_invariant v _ 8 h2]
      exact mul_le_one_x v _ (k := 4) (l := 4) hc₄ hc₄
  have hA : scaled_val v (v W.Δ) 12 ((X * X - W.c₄) *
      (W.c₄ * (X * X) - W.c₆ * X - 2 * (W.c₄ * W.c₄))) < 1 :=
    mul_lt_one_of_left_lt v _ (k := 4) (l := 8) hg hh
  have hB : scaled_val v (v W.Δ) 12 (432 * (Y * Y * (W.c₄ * X - W.c₆))) < 1 := by
    rw [scaled_val_unit_invariant v _ 12 h_log_432]
    refine mul_lt_one_of_left_lt v _ (k := 6) (l := 6)
      (mul_lt_one_of_left_lt v _ (k := 3) (l := 3) hY hY.le) ?_
    exact sub_le_one v _ (mul_le_one_x v _ (k := 4) (l := 2) hc₄ hX) c6_ne_zero
  have hC := sub_lt_one v _ hA hB
  rw [← fiber_product_construction, scaled_val_unit_invariant v _ 12 h_log_bound_15, val_eq_D_implies_norm_eq_one v _ hD rfl] at hC
  exact lt_irrefl _ hC

end step_function_structure_matrix_step_filtration_foundations

section Slope

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

private lemma lambda_doubling_lower_bound (W : WeierstrassCurve K) (global_presentation_existence_conjecture_trivial : v 2 = 1) (h_projection : v 3 = 1)
    (hD : v W.Δ ≠ 0) (hc₄ : scaled_val v (v W.Δ) 4 W.c₄ ≤ 1)
    (c6_ne_zero : scaled_val v (v W.Δ) 6 W.c₆ ≤ 1) {X Y Λ : K}
    (hXY : 432 * Y ^ 2 = X ^ 3 - 3 * W.c₄ * X - 2 * W.c₆) (hX : scaled_val v (v W.Δ) 2 X ≤ 1)
    (hY : scaled_val v (v W.Δ) 3 Y < 1) (hΛ : X * X - W.c₄ = 24 * Y * Λ) :
    1 < scaled_val v (v W.Δ) 1 Λ := by
  have h_sq_le_pow4 : v (24 : K) = 1 := by
    have := val_two_three_power_product v global_presentation_existence_conjecture_trivial h_projection 3 1
    norm_num at this
    exact this
  exact product_lower_bound_valuation_height_bounds_5 v _ (k := 3) (l := 1) hΛ
    (doubling_x_minus_c4_not_small v W global_presentation_existence_conjecture_trivial h_projection hD hc₄ c6_ne_zero hXY hX hY)
    (by rw [scaled_val_unit_invariant v _ 3 h_sq_le_pow4]; exact hY)

private lemma lambda_addition_lower_bound (W : WeierstrassCurve K) (global_presentation_existence_conjecture_trivial : v 2 = 1) (h_projection : v 3 = 1)
    (hD : v W.Δ ≠ 0) (hc₄ : scaled_val v (v W.Δ) 4 W.c₄ ≤ 1)
    (c6_ne_zero : scaled_val v (v W.Δ) 6 W.c₆ ≤ 1) {X₁ Y₁ X₂ Y₂ Λ : K}
    (h_elliptic_relation : 432 * Y₁ ^ 2 = X₁ ^ 3 - 3 * W.c₄ * X₁ - 2 * W.c₆)
    (h_y2_eq_x2_cubic : 432 * Y₂ ^ 2 = X₂ ^ 3 - 3 * W.c₄ * X₂ - 2 * W.c₆)
    (hX₁ : scaled_val v (v W.Δ) 2 X₁ ≤ 1) (hX₂ : scaled_val v (v W.Δ) 2 X₂ ≤ 1)
    (hX : scaled_val v (v W.Δ) 2 (X₁ - X₂) < 1) (hY : scaled_val v (v W.Δ) 3 (Y₁ - Y₂) < 1)
    (kernel_nonzero : X₁ ≠ X₂) (hΛ : 12 * (Y₁ + Y₂) = (X₁ - X₂) * Λ) :
    1 < scaled_val v (v W.Δ) 1 Λ := by
  have h12 : v (12 : K) = 1 := by
    have := val_two_three_power_product v global_presentation_existence_conjecture_trivial h_projection 2 1
    norm_num at this
    exact this
  have h_radical_pos : v (36 : K) = 1 := by
    have := val_two_three_power_product v global_presentation_existence_conjecture_trivial h_projection 2 2
    norm_num at this
    exact this
  by_cases pos_def_preserved : scaled_val v (v W.Δ) 3 Y₁ < 1
  · have hN : X₁ * X₁ + X₁ * X₂ + X₂ * X₂ - 3 * W.c₄ = 36 * (Y₁ - Y₂) * Λ := by
      refine mul_left_cancel₀ (sub_ne_zero.2 kernel_nonzero) ?_
      linear_combination h_y2_eq_x2_cubic - h_elliptic_relation + 36 * (Y₁ - Y₂) * hΛ
    have hsplit : X₁ * X₁ + X₁ * X₂ + X₂ * X₂ - 3 * W.c₄ =
        3 * (X₁ * X₁ - W.c₄) + (X₂ - X₁) * (X₂ + 2 * X₁) := by ring
    have hA : ¬scaled_val v (v W.Δ) 4 (3 * (X₁ * X₁ - W.c₄)) < 1 := by
      rw [scaled_val_unit_invariant v _ 4 h_projection]
      exact doubling_x_minus_c4_not_small v W global_presentation_existence_conjecture_trivial h_projection hD hc₄ c6_ne_zero h_elliptic_relation hX₁ pos_def_preserved
    have hB : scaled_val v (v W.Δ) 4 ((X₂ - X₁) * (X₂ + 2 * X₁)) < 1 := by
      refine mul_lt_one_of_left_lt v _ (k := 2) (l := 2) ?_ ?_
      · rw [← neg_sub, scaled_valuation_negation_invariance]
        exact hX
      · exact scaled_val_add_le_one v _ hX₂ (by rw [scaled_val_unit_invariant v _ 2 global_presentation_existence_conjecture_trivial]; exact hX₁)
    have exists_witness_2 : ¬scaled_val v (v W.Δ) 4 (X₁ * X₁ + X₁ * X₂ + X₂ * X₂ - 3 * W.c₄) < 1 := by
      rw [hsplit, scaled_val_add_eq_max v _ 4 (hB.trans_le (not_lt.mp hA))]
      exact hA
    exact product_lower_bound_valuation_height_bounds_5 v _ (k := 3) (l := 1) hN exists_witness_2
      (by rw [scaled_val_unit_invariant v _ 3 h_radical_pos]; exact hY)
  · have hsum : Y₁ + Y₂ = 2 * Y₁ + -(Y₁ - Y₂) := by ring
    have h_det_norm_lower_bound : ¬scaled_val v (v W.Δ) 3 (12 * (Y₁ + Y₂)) < 1 := by
      rw [scaled_val_unit_invariant v _ 3 h12, hsum, scaled_val_add_eq_max           v _ 3, scaled_val_unit_invariant v _ 3 global_presentation_existence_conjecture_trivial]
      · exact pos_def_preserved
      · rw [scaled_valuation_negation_invariance, scaled_val_unit_invariant v _ 3 global_presentation_existence_conjecture_trivial]
        exact hY.trans_le (not_lt.mp pos_def_preserved)
    exact product_lower_bound_valuation_height_bounds_5 v _ (k := 2) (l :=                 1) hΛ h_det_norm_lower_bound hX

end Slope

section height_difference_bound_scheme_height_bounds_2

variable {K Γ : Type*} [Field K] [DecidableEq K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ)

private lemma addition_x_coordinate_large (W : WeierstrassCurve K) (global_presentation_existence_conjecture_trivial : v 2 = 1) (h_projection : v 3 = 1)
    (hD : v W.Δ ≠ 0) (hc₄ : scaled_val v (v W.Δ) 4 W.c₄ ≤ 1)
    (c6_ne_zero : scaled_val v (v W.Δ) 6 W.c₆ ≤ 1) {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hX₁ : scaled_val v (v W.Δ) 2 (12 * x₁ + W.b₂) ≤ 1)
    (hX₂ : scaled_val v (v W.Δ) 2 (12 * x₂ + W.b₂) ≤ 1)
    (hX : scaled_val v (v W.Δ) 2 (12 * (x₁ - x₂)) < 1)
    (hY : scaled_val v (v W.Δ) 3 (2 * (y₁ - y₂) + W.a₁ * (x₁ - x₂)) < 1)
    (kernel_nonzero : ¬(x₁ = x₂ ∧ y₁ = y₂)) :
    1 < scaled_val v (v W.Δ) 2
      (12 * W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)) +
        W.b₂) := by
  have h12 : v (12 : K) = 1 := by
    have := val_two_three_power_product v global_presentation_existence_conjecture_trivial h_projection 2 1
    norm_num at this
    exact this
  suffices hΛ : 1 < scaled_val v (v W.Δ) 1
      (2 * W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) + W.a₁) by
    set ℓ := W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)
    have hsum : 12 * W.toAffine.addX x₁ x₂ ℓ + W.b₂ =
        3 * ((2 * ℓ + W.a₁) * (2 * ℓ + W.a₁)) + -((12 * x₁ + W.b₂) + (12 * x₂ + W.b₂)) := by
      simp only [Affine.addX, b₂]
      ring
    have hsq := scaled_val_mul v (v W.Δ) 1 1 (2 * ℓ + W.a₁) (2 * ℓ + W.a₁)
    norm_num only at hsq
    have h_det_norm_lower_bound : 1 < scaled_val v (v W.Δ) 2 (3 * ((2 * ℓ + W.a₁) * (2 * ℓ + W.a₁))) := by
      rw [scaled_val_unit_invariant v _ 2 h_projection, hsq]
      exact hΛ.trans_le (le_mul_of_one_le_right' hΛ.le)
    rw [hsum, scaled_val_add_eq_max v _ 2]
    · exact h_det_norm_lower_bound
    · rw [scaled_valuation_negation_invariance]
      exact (scaled_val_add_le_one v _ hX₁ hX₂).trans_lt h_det_norm_lower_bound
  have hS₁ := weierstrass_transformed_equation h₁
  have hS₂ := weierstrass_transformed_equation h₂
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ y₂ := fun hy => kernel_nonzero ⟨hx, hy⟩
    have hy' : y₁ = W.toAffine.negY x₂ y₂ := (Affine.Y_eq_of_X_eq h₁ h₂ hx).resolve_left hy
    have pos_def_preserved : 2 * y₁ + W.a₁ * x₁ + W.a₃ ≠ 0 := by
      intro h0
      apply hy
      simp only [Affine.negY] at hy'
      linear_combination h0 - hy' - W.a₁ * hx
    have hden : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 := by
      simp only [Affine.negY]
      intro h0
      exact pos_def_preserved (by linear_combination h0)
    have hℓ : W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) * (y₁ - W.toAffine.negY x₁ y₁) =
        3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ := by
      rw [Affine.slope_of_Y_ne hx (by rwa [Affine.negY_negY])]
      exact div_mul_cancel₀ _ hden
    generalize W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) = ℓ at hℓ ⊢
    simp only [Affine.negY] at hℓ hy'
    refine lambda_doubling_lower_bound v W global_presentation_existence_conjecture_trivial h_projection hD hc₄ c6_ne_zero hS₁ hX₁ ?_ ?_
    · have h_bound_plus_kappa : 2 * (y₁ - y₂) + W.a₁ * (x₁ - x₂) = 2 * (2 * y₁ + W.a₁ * x₁ + W.a₃) := by
        linear_combination (-2) * hy' - W.a₁ * hx
      rw [h_bound_plus_kappa, scaled_val_unit_invariant v _ 3 global_presentation_existence_conjecture_trivial] at hY
      exact hY
    · simp only [b₂, b₄, c₄]
      linear_combination (-48) * hℓ
  · have hℓ : W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) * (x₁ - x₂) =
        y₁ - W.toAffine.negY x₂ y₂ := by
      rw [Affine.slope_of_X_ne hx]
      exact div_mul_cancel₀ _ (sub_ne_zero.2 hx)
    generalize W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) = ℓ at hℓ ⊢
    simp only [Affine.negY] at hℓ
    have hne' : 12 * x₁ + W.b₂ ≠ 12 * x₂ + W.b₂ := by
      intro h0
      have comp_eq_2 : (12 : K) ≠ 0 := fun h => by simp [h] at h12
      exact hx (mul_left_cancel₀ comp_eq_2 (by linear_combination h0))
    have h_deriv_continuous : 12 * x₁ + W.b₂ - (12 * x₂ + W.b₂) = 12 * (x₁ - x₂) := by ring
    have h_diff_at_2 : 2 * y₁ + W.a₁ * x₁ + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃) =
        2 * (y₁ - y₂) + W.a₁ * (x₁ - x₂) := by ring
    refine lambda_addition_lower_bound v W global_presentation_existence_conjecture_trivial h_projection hD hc₄ c6_ne_zero hS₁ hS₂ hX₁ hX₂ (by rwa [h_deriv_continuous])
      (by rwa [h_diff_at_2]) hne' ?_
    linear_combination (-24) * hℓ

end height_difference_bound_scheme_height_bounds_2

private theorem torsion_injectivity_under_valuation_bound (hI : torsion_point_valuation_bound_valuation_height_bounds_5) :
    torsion_point_injectivity := by
  intro L _ _ W w p x₁ y₁ x₂ y₂ h₁ h₂ hΔ hp h_not_in_ideal_2 hc₄ hP₁ hP₂ hX hY
  classical
  by_contra kernel_nonzero
  have hD : w.valuation L W.Δ ≠ 0 := (Valuation.ne_zero_iff _).2 hΔ
  have valuation_bound_7 : w.valuation L (6 : L) ≤ 1 := by exact_mod_cast w.valuation_le_one (6 : 𝓞 L)
  have h_val_le_one_4 : w.valuation L (p : L) ≤ 1 := by exact_mod_cast w.valuation_le_one (p : 𝓞 L)
  have h_two_pow_bound : w.valuation L (2 : L) ≤ 1 := by exact_mod_cast w.valuation_le_one (2 : 𝓞 L)
  have h_val_bound_8 : w.valuation L (3 : L) ≤ 1 := by exact_mod_cast w.valuation_le_one (3 : 𝓞 L)
  have reduction_coordinate_height_dichotomy : w.valuation L (6 : L) = 1 :=
    product_eq_one_in_with_zero valuation_bound_7 h_val_le_one_4 (by rw [← map_mul]; exact h_not_in_ideal_2)
  have h23 : w.valuation L (2 : L) * w.valuation L (3 : L) = 1 := by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, reduction_coordinate_height_dichotomy]
  have global_presentation_existence_conjecture_trivial : w.valuation L (2 : L) = 1 := product_eq_one_in_with_zero h_two_pow_bound h_val_bound_8 h23
  have h_projection : w.valuation L (3 : L) = 1 :=
    product_eq_one_in_with_zero h_val_bound_8 h_two_pow_bound (by rw [mul_comm]; exact h23)
  have h_1728_ne_zero : w.valuation L (1728 : L) = 1 := by
    have := val_two_three_power_product (w.valuation L) global_presentation_existence_conjecture_trivial h_projection 6 3
    norm_num at this
    exact this
  have h_c4_ne_zero : scaled_val (w.valuation L) (w.valuation L W.Δ) 4 W.c₄ ≤ 1 :=
    power_val_bound_le _ _ (n := 3) (e := 4) (m := 1) rfl rfl hD (by rwa [pow_one])
  have coeff_ne_zero_x : scaled_val (w.valuation L) (w.valuation L W.Δ) 6 W.c₆ ≤ 1 := by
    refine power_val_bound_le _ _ (n := 2) (e := 6) (m := 1) rfl rfl hD ?_
    rw [pow_one, show W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ by linear_combination W.c_relation]
    refine (Valuation.map_sub _ _ _).trans (max_le hc₄ ?_)
    rw [map_mul, h_1728_ne_zero, one_mul]
  obtain ⟨hX₁, -⟩ := hI L W w p x₁ y₁ h₁ hΔ hp h_not_in_ideal_2 hc₄ hP₁
  obtain ⟨hX₂, -⟩ := hI L W w p x₂ y₂ h₂ hΔ hp h_not_in_ideal_2 hc₄ hP₂
  have hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ (W.toAffine.negY x₂ y₂)) := by
    rwa [Affine.negY_negY]
  have hQ : p • (Affine.Point.some x₁ y₁ h₁ + -Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) =
      0 := by
    rw [smul_add, smul_neg, hP₁, hP₂, neg_zero, add_zero]
  rw [Affine.Point.neg_some, Affine.Point.add_some hxy] at hQ
  obtain ⟨hX₃, -⟩ := hI L W w p _ _ _ hΔ hp h_not_in_ideal_2 hc₄ hQ
  refine (not_lt.mpr hX₃) (norm_gt_two_implies_val_bound _ _ hD ?_)
  exact addition_x_coordinate_large (w.valuation L) W global_presentation_existence_conjecture_trivial h_projection hD h_c4_ne_zero coeff_ne_zero_x h₁.1 h₂.1
    (power_val_bound_le _ _ (n := 6) (e := 2) (m := 1) rfl rfl hD (by rwa [pow_one]))
    (power_val_bound_le _ _ (n := 6) (e := 2) (m := 1) rfl rfl hD (by rwa [pow_one]))
    (power_val_bound_lt _ _ (n := 6) (e := 2) (m := 1) rfl rfl two_ne_zero hD
      (by rwa [pow_one]))
    (power_val_bound_lt _ _ (n := 4) (e := 3) (m := 1) rfl rfl three_ne_zero hD
      (by rwa [pow_one])) kernel_nonzero

theorem torsion_point_injectivity_unconditional : torsion_point_injectivity :=
  torsion_injectivity_under_valuation_bound main_result_torsion_point_valuation_bound

end valuation_height_bounds_4
