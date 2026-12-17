module

public import Proofs.lang_height_conjecture

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : WeierstrassCurve.VariableChange F)

private def shifted_polynomial_valuation_height_bounds_5 (x : F) : F :=
  ((C.u⁻¹ : Fˣ) : F) ^ 2 * (x - C.r)

private def scaled_y_transform (x y : F) : F :=
  ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y - C.s * (x - C.r) - C.t)

private lemma scaled_polynomial_eval_valuation_height_bounds_5 (x y : F) :
    (C • W).toAffine.polynomial.evalEval (shifted_polynomial_valuation_height_bounds_5 C x) (scaled_y_transform C x y) =
      ((C.u⁻¹ : Fˣ) : F) ^ 6 * W.toAffine.polynomial.evalEval x y := by
  rw [Affine.evalEval_polynomial, Affine.evalEval_polynomial]
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, shifted_polynomial_valuation_height_bounds_5, scaled_y_transform]
  ring

private lemma scaled_polynomialX_eval (x y : F) :
    (C • W).toAffine.polynomialX.evalEval (shifted_polynomial_valuation_height_bounds_5 C x) (scaled_y_transform C x y) =
      ((C.u⁻¹ : Fˣ) : F) ^ 4 * (W.toAffine.polynomialX.evalEval x y +
        C.s * W.toAffine.polynomialY.evalEval x y) := by
  rw [Affine.evalEval_polynomialX, Affine.evalEval_polynomialX, Affine.evalEval_polynomialY]
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₄,
    shifted_polynomial_valuation_height_bounds_5, scaled_y_transform]
  ring

private lemma scaled_polynomialY_eval (x y : F) :
    (C • W).toAffine.polynomialY.evalEval (shifted_polynomial_valuation_height_bounds_5 C x) (scaled_y_transform C x y) =
      ((C.u⁻¹ : Fˣ) : F) ^ 3 * W.toAffine.polynomialY.evalEval x y := by
  rw [Affine.evalEval_polynomialY, Affine.evalEval_polynomialY]
  simp only [variableChange_a₁, variableChange_a₃, shifted_polynomial_valuation_height_bounds_5, scaled_y_transform]
  ring

private lemma scaled_equation_iff (x y : F) :
    (C • W).toAffine.Equation (shifted_polynomial_valuation_height_bounds_5 C x) (scaled_y_transform C x y) ↔
      W.toAffine.Equation x y := by
  rw [Affine.Equation, Affine.Equation, scaled_polynomial_eval_valuation_height_bounds_5, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (Units.ne_zero _))]

private lemma scaled_nonsingular_iff (x y : F) :
    (C • W).toAffine.Nonsingular (shifted_polynomial_valuation_height_bounds_5 C x) (scaled_y_transform C x y) ↔
      W.toAffine.Nonsingular x y := by
  have boolean_component_weight : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  rw [Affine.Nonsingular, Affine.Nonsingular, scaled_equation_iff,
    scaled_polynomialX_eval, scaled_polynomialY_eval]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hc
    rcases h with h | h <;> apply h <;> simp [hc.1, hc.2]
  · by_cases hY : W.toAffine.polynomialY.evalEval x y = 0
    · left
      rw [hY, mul_zero, add_zero]
      exact mul_ne_zero (pow_ne_zero _ boolean_component_weight) (h.resolve_right (not_not.mpr hY))
    · exact Or.inr (mul_ne_zero (pow_ne_zero _ boolean_component_weight) hY)

private lemma scaled_x_injective {x₁ x₂ : F}
    (h : shifted_polynomial_valuation_height_bounds_5 C x₁ = shifted_polynomial_valuation_height_bounds_5 C x₂) : x₁ = x₂ := by
  have := mul_left_cancel₀ (pow_ne_zero 2 (Units.ne_zero C.u⁻¹)) h
  linear_combination this

private lemma scaled_y_injective {x y₁ y₂ : F}
    (h : scaled_y_transform C x y₁ = scaled_y_transform C x y₂) : y₁ = y₂ := by
  have := mul_left_cancel₀ (pow_ne_zero 3 (Units.ne_zero C.u⁻¹)) h
  linear_combination this

private lemma scaled_negY_commutes (x y : F) :
    (C • W).toAffine.negY (shifted_polynomial_valuation_height_bounds_5 C x) (scaled_y_transform C x y) =
      scaled_y_transform C x (W.toAffine.negY x y) := by
  simp only [Affine.negY, variableChange_a₁, variableChange_a₃, shifted_polynomial_valuation_height_bounds_5, scaled_y_transform]
  ring

private lemma scaled_slope_formula [DecidableEq F] {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (C • W).toAffine.slope (shifted_polynomial_valuation_height_bounds_5 C x₁) (shifted_polynomial_valuation_height_bounds_5 C x₂)
        (scaled_y_transform C x₁ y₁) (scaled_y_transform C x₂ y₂) =
      ((C.u⁻¹ : Fˣ) : F) * (W.toAffine.slope x₁ x₂ y₁ y₂ - C.s) := by
  have boolean_component_weight : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun hy ↦ hxy ⟨hx, hy⟩
    obtain rfl := Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
    subst hx
    have hy' : scaled_y_transform C x₁ y₁ ≠
        (C • W).toAffine.negY (shifted_polynomial_valuation_height_bounds_5 C x₁) (scaled_y_transform C x₁ y₁) := by
      rw [scaled_negY_commutes]
      exact fun h ↦ hy (scaled_y_injective C h)
    have hd : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    rw [Affine.slope_of_Y_ne rfl hy', Affine.slope_of_Y_ne rfl hy, scaled_negY_commutes]
    have hden : scaled_y_transform C x₁ y₁ - scaled_y_transform C x₁ (W.toAffine.negY x₁ y₁) =
        ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y₁ - W.toAffine.negY x₁ y₁) := by
      simp only [scaled_y_transform]
      ring
    have hnum : 3 * shifted_polynomial_valuation_height_bounds_5 C x₁ ^ 2 + 2 * (C • W).toAffine.a₂ * shifted_polynomial_valuation_height_bounds_5 C x₁ +
        (C • W).toAffine.a₄ - (C • W).toAffine.a₁ * scaled_y_transform C x₁ y₁ =
        ((C.u⁻¹ : Fˣ) : F) ^ 4 * (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ -
          C.s * (y₁ - W.toAffine.negY x₁ y₁)) := by
      simp only [Affine.negY, variableChange_a₁, variableChange_a₂, variableChange_a₄,
        shifted_polynomial_valuation_height_bounds_5, scaled_y_transform]
      ring
    rw [hden, hnum]
    field_simp
  · have hx' : shifted_polynomial_valuation_height_bounds_5 C x₁ ≠ shifted_polynomial_valuation_height_bounds_5 C x₂ :=
      fun h ↦ hx (scaled_x_injective C h)
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    have hden : shifted_polynomial_valuation_height_bounds_5 C x₁ - shifted_polynomial_valuation_height_bounds_5 C x₂ =
        ((C.u⁻¹ : Fˣ) : F) ^ 2 * (x₁ - x₂) := by
      simp only [shifted_polynomial_valuation_height_bounds_5]
      ring
    have hnum : scaled_y_transform C x₁ y₁ - scaled_y_transform C x₂ y₂ =
        ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y₁ - y₂ - C.s * (x₁ - x₂)) := by
      simp only [scaled_y_transform]
      ring
    rw [hden, hnum]
    field_simp

private lemma scaled_addX_commutes (x₁ x₂ ℓ : F) :
    (C • W).toAffine.addX (shifted_polynomial_valuation_height_bounds_5 C x₁) (shifted_polynomial_valuation_height_bounds_5 C x₂)
        (((C.u⁻¹ : Fˣ) : F) * (ℓ - C.s)) =
      shifted_polynomial_valuation_height_bounds_5 C (W.toAffine.addX x₁ x₂ ℓ) := by
  simp only [Affine.addX, variableChange_a₁, variableChange_a₂, shifted_polynomial_valuation_height_bounds_5]
  ring

private lemma scaled_addY_commutes (x₁ x₂ y₁ ℓ : F) :
    (C • W).toAffine.addY (shifted_polynomial_valuation_height_bounds_5 C x₁) (shifted_polynomial_valuation_height_bounds_5 C x₂)
        (scaled_y_transform C x₁ y₁) (((C.u⁻¹ : Fˣ) : F) * (ℓ - C.s)) =
      scaled_y_transform C (W.toAffine.addX x₁ x₂ ℓ) (W.toAffine.addY x₁ x₂ y₁ ℓ) := by
  simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, variableChange_a₁,
    variableChange_a₂, variableChange_a₃, shifted_polynomial_valuation_height_bounds_5, scaled_y_transform]
  ring

private def scaled_point_embedding : W.toAffine.Point → (C • W).toAffine.Point
  | .zero => .zero
  | .some x y h => .some _ _ ((scaled_nonsingular_iff W C x y).mpr h)

private lemma scaled_point_embedding_additive [DecidableEq F] (P Q : W.toAffine.Point) :
    scaled_point_embedding W C (P + Q) = scaled_point_embedding W C P + scaled_point_embedding W C Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rfl
  · rfl
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · show scaled_point_embedding W C (_ + _) = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    refine (Affine.Point.add_of_Y_eq (congrArg (shifted_polynomial_valuation_height_bounds_5 C) hxy.1) ?_).symm
    rw [scaled_negY_commutes, hxy.2, hxy.1]
  · have hxy' : ¬(shifted_polynomial_valuation_height_bounds_5 C x₁ = shifted_polynomial_valuation_height_bounds_5 C x₂ ∧ scaled_y_transform C x₁ y₁ =
        (C • W).toAffine.negY (shifted_polynomial_valuation_height_bounds_5 C x₂) (scaled_y_transform C x₂ y₂)) := by
      rintro ⟨hx, hy⟩
      obtain rfl := scaled_x_injective C hx
      rw [scaled_negY_commutes] at hy
      exact hxy ⟨rfl, scaled_y_injective C hy⟩
    show scaled_point_embedding W C (_ + _) = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_some hxy, Affine.Point.add_some hxy']
    show Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq, scaled_slope_formula W C h₁.1 h₂.1 hxy, scaled_addX_commutes,
      scaled_addY_commutes]
    exact ⟨rfl, rfl⟩

private def scaled_point_add_hom [DecidableEq F] :
    W.toAffine.Point →+ (C • W).toAffine.Point where
  toFun := scaled_point_embedding W C
  map_zero' := rfl
  map_add' := scaled_point_embedding_additive W C

private lemma scaled_point_embedding_injective :
    Function.Injective (scaled_point_embedding W C) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · exact absurd h.symm (Affine.Point.some_ne_zero _)
  · exact absurd h (Affine.Point.some_ne_zero _)
  · have h' : Affine.Point.some _ _ _ = Affine.Point.some _ _ _ := h
    rw [Affine.Point.some.injEq] at h'
    obtain rfl := scaled_x_injective C h'.1
    obtain rfl := scaled_y_injective C h'.2
    rfl

private lemma surjective_map_composition :
    Function.Surjective (scaled_point_embedding W C) := by
  rintro (_ | ⟨x', y', h'⟩)
  · exact ⟨.zero, rfl⟩
  have hvu : ((C.u⁻¹ : Fˣ) : F) * C.u = 1 := Units.inv_mul C.u
  have hX : shifted_polynomial_valuation_height_bounds_5 C ((C.u : F) ^ 2 * x' + C.r) = x' := by
    simp only [shifted_polynomial_valuation_height_bounds_5]
    linear_combination (((C.u⁻¹ : Fˣ) : F) * C.u + 1) * x' * hvu
  have hY : scaled_y_transform C ((C.u : F) ^ 2 * x' + C.r)
      ((C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t) = y' := by
    simp only [scaled_y_transform]
    linear_combination (((C.u⁻¹ : Fˣ) : F) ^ 2 * (C.u : F) ^ 2 +
      ((C.u⁻¹ : Fˣ) : F) * C.u + 1) * y' * hvu
  refine ⟨.some _ _ ((scaled_nonsingular_iff W C _ _).mp (by rw [hX, hY]; exact h')), ?_⟩
  show Affine.Point.some _ _ _ = Affine.Point.some _ _ _
  rw [Affine.Point.some.injEq]
  exact ⟨hX, hY⟩

theorem variable_change_additive_map_valuation_height_bounds_5_2 : variable_change_additive_map_valuation_height_bounds_5_3 := by
  intro W C
  refine ⟨AddEquiv.ofBijective (scaled_point_add_hom W C)
    ⟨scaled_point_embedding_injective W C, surjective_map_composition W C⟩,
    ((C.u⁻¹ : ℚˣ) : ℚ) ^ 2, -(((C.u⁻¹ : ℚˣ) : ℚ) ^ 2 * C.r),
    pow_ne_zero _ (Units.ne_zero _), fun x y h ↦ ?_⟩
  have hx : shifted_polynomial_valuation_height_bounds_5 C x =
      ((C.u⁻¹ : ℚˣ) : ℚ) ^ 2 * x + -(((C.u⁻¹ : ℚˣ) : ℚ) ^ 2 * C.r) := by
    simp only [shifted_polynomial_valuation_height_bounds_5]
    ring
  refine ⟨scaled_y_transform C x y, hx ▸ (scaled_nonsingular_iff W C x y).mpr h, ?_⟩
  show Affine.Point.some _ _ _ = Affine.Point.some _ _ _
  rw [Affine.Point.some.injEq]
  exact ⟨hx, rfl⟩

end valuation_height_bounds_4
