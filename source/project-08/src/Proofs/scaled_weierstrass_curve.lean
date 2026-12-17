module

public import Proofs.weierstrass_height_bounds_2

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve

section Change

variable {F : Type} [Field F] (W : WeierstrassCurve F) (C : WeierstrassCurve.VariableChange F)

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

open Classical in
private lemma variable_change_map_additive [DecidableEq F] (P Q : W.toAffine.Point) :
    scaled_point_embedding W C (P + Q) = scaled_point_embedding W C P + scaled_point_embedding W C Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rfl
  · rfl
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · change scaled_point_embedding W C (_ + _) = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    refine (Affine.Point.add_of_Y_eq (congrArg (shifted_polynomial_valuation_height_bounds_5 C) hxy.1) ?_).symm
    rw [scaled_negY_commutes, hxy.2, hxy.1]
  · have hxy' : ¬(shifted_polynomial_valuation_height_bounds_5 C x₁ = shifted_polynomial_valuation_height_bounds_5 C x₂ ∧ scaled_y_transform C x₁ y₁ =
        (C • W).toAffine.negY (shifted_polynomial_valuation_height_bounds_5 C x₂) (scaled_y_transform C x₂ y₂)) := by
      rintro ⟨hx, hy⟩
      obtain rfl := scaled_x_injective C hx
      rw [scaled_negY_commutes] at hy
      exact hxy ⟨rfl, scaled_y_injective C hy⟩
    change scaled_point_embedding W C (_ + _) = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_some hxy, Affine.Point.add_some hxy']
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq, scaled_slope_formula W C h₁.1 h₂.1 hxy, scaled_addX_commutes,
      scaled_addY_commutes]
    exact ⟨rfl, rfl⟩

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

private lemma variable_change_map_surjective :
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
  change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
  rw [Affine.Point.some.injEq]
  exact ⟨hX, hY⟩


variable {W C}

private def place_at_index {E : WeierstrassCurve F} (h : C • W = E) :
    W.toAffine.Point → E.toAffine.Point
  | .zero => .zero
  | .some x y hn => .some (shifted_polynomial_valuation_height_bounds_5 C x) (scaled_y_transform C x y)
      (h ▸ (scaled_nonsingular_iff W C x y).mpr hn)

private lemma variable_change_point_equiv_eq (P : W.toAffine.Point) :
    place_at_index (rfl : C • W = C • W) P = scaled_point_embedding W C P := by
  cases P <;> rfl

open Classical in
private lemma variable_change_point_additive {E : WeierstrassCurve F} (h : C • W = E)
    (P Q : W.toAffine.Point) : place_at_index h (P + Q) = place_at_index h P + place_at_index h Q := by
  subst h
  simp only [variable_change_point_equiv_eq]
  exact variable_change_map_additive W C P Q

private lemma variable_change_point_bijective {E : WeierstrassCurve F} (h : C • W = E) :
    Function.Bijective (place_at_index h) := by
  subst h
  have he : place_at_index (rfl : C • W = C • W) = scaled_point_embedding W C := funext variable_change_point_equiv_eq
  rw [he]
  exact ⟨scaled_point_embedding_injective W C, variable_change_map_surjective W C⟩

open Classical in
private noncomputable def variable_change_add_equiv {E : WeierstrassCurve F} (h : C • W = E) :
    W.toAffine.Point ≃+ E.toAffine.Point :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (place_at_index h) (variable_change_point_additive h)) (variable_change_point_bijective h)

private lemma variable_change_x_coord {E : WeierstrassCurve F} (h : C • W = E) (P : W.toAffine.Point)
    (hP : P ≠ 0) : (place_at_index h P).xRep 0 = shifted_polynomial_valuation_height_bounds_5 C (P.xRep 0) := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y hn => rfl

private lemma discriminant_x_scaling {E : WeierstrassCurve F} (h : C • W = E) (x : F) :
    weierstrass_cubic_polynomial E (shifted_polynomial_valuation_height_bounds_5 C x) = ((C.u⁻¹ : Fˣ) : F) ^ 6 * weierstrass_cubic_polynomial W x := by
  subst h
  simp only [weierstrass_cubic_polynomial, variableChange_b₂, variableChange_b₄, variableChange_b₆, shifted_polynomial_valuation_height_bounds_5]
  ring

private lemma discriminant_scales_by_u12 {E : WeierstrassCurve F} (h : C • W = E) :
    E.Δ = ((C.u⁻¹ : Fˣ) : F) ^ 12 * W.Δ := by
  subst h
  exact variableChange_Δ W C

open Classical in
private lemma weierstrass_height_invariant {E : WeierstrassCurve F} (h : C • W = E)
    (p : ℕ) (T : W.toAffine.Point) (hT : addOrderOf T = p) :
    division_polynomial_product E p (place_at_index h T) = division_polynomial_product W p T := by
  have boolean_component_weight : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have hk : ∀ k ∈ Finset.Ico 1 p, weierstrass_cubic_polynomial E ((k • place_at_index h T).xRep 0) =
      ((C.u⁻¹ : Fˣ) : F) ^ 6 * weierstrass_cubic_polynomial W ((k • T).xRep 0) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have kernel_nonzero : k • T ≠ 0 := fun h0 ↦ by
      have := addOrderOf_le_of_nsmul_eq_zero (by omega) h0
      omega
    have hmul : k • place_at_index h T = place_at_index h (k • T) :=
      (map_nsmul (variable_change_add_equiv h) k T).symm
    rw [hmul, variable_change_x_coord h _ kernel_nonzero, discriminant_x_scaling h]
  unfold division_polynomial_product
  rw [Finset.prod_congr rfl hk, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico,
    discriminant_scales_by_u12 h, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  have h12 : ((C.u⁻¹ : Fˣ) : F) ^ (6 * ((p - 1) * 2)) = ((C.u⁻¹ : Fˣ) : F) ^ (12 * (p - 1)) := by
    ring_nf
  rw [h12, mul_div_mul_left _ _ (pow_ne_zero _ boolean_component_weight)]


private lemma variable_change_unique_up_to_sign {E : WeierstrassCurve F} {C' : VariableChange F}
    (h : C • W = E) (h' : C' • W = E) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hc₄ : W.c₄ ≠ 0) (c6_ne_zero : W.c₆ ≠ 0) :
    (∀ P, place_at_index h' P = place_at_index h P) ∨ ∀ P, place_at_index h' P = -place_at_index h P := by
  subst h
  have boolean_component_weight : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have bounded_rational_projection_from_linear_map := congrArg WeierstrassCurve.c₄ h'
  have nonzero_weight_existence_main_implication_chains_2 := congrArg WeierstrassCurve.c₆ h'
  have e1 := congrArg WeierstrassCurve.a₁ h'
  have e2 := congrArg WeierstrassCurve.a₂ h'
  have eval_rename_sum_inr_eq_aeval_map := congrArg WeierstrassCurve.a₃ h'
  rw [variableChange_c₄, variableChange_c₄] at bounded_rational_projection_from_linear_map
  rw [variableChange_c₆, variableChange_c₆] at nonzero_weight_existence_main_implication_chains_2
  rw [variableChange_a₁, variableChange_a₁] at e1
  rw [variableChange_a₂, variableChange_a₂] at e2
  rw [variableChange_a₃, variableChange_a₃] at eval_rename_sum_inr_eq_aeval_map
  have pair_four_eq_and := mul_right_cancel₀ hc₄ bounded_rational_projection_from_linear_map
  have G_property_6 := mul_right_cancel₀ c6_ne_zero nonzero_weight_existence_main_implication_chains_2
  have f2 : ((C.u⁻¹ : Fˣ) : F) ^ 4 *
      (((C'.u⁻¹ : Fˣ) : F) ^ 2 - ((C.u⁻¹ : Fˣ) : F) ^ 2) = 0 := by
    linear_combination G_property_6 - ((C'.u⁻¹ : Fˣ) : F) ^ 2 * pair_four_eq_and
  have hsq : (((C'.u⁻¹ : Fˣ) : F) - ((C.u⁻¹ : Fˣ) : F)) *
      (((C'.u⁻¹ : Fˣ) : F) + ((C.u⁻¹ : Fˣ) : F)) = 0 := by
    linear_combination (mul_eq_zero.mp f2).resolve_left (pow_ne_zero 4 boolean_component_weight)
  rcases mul_eq_zero.mp hsq with hm | hp
  · left
    have h_mul_self_sqrt : ((C'.u⁻¹ : Fˣ) : F) = ((C.u⁻¹ : Fˣ) : F) := sub_eq_zero.mp hm
    rw [h_mul_self_sqrt] at e1 e2 eval_rename_sum_inr_eq_aeval_map
    have hs : C'.s = C.s := by
      have : ((C.u⁻¹ : Fˣ) : F) * (2 * (C'.s - C.s)) = 0 := by linear_combination e1
      simpa [boolean_component_weight, h2, sub_eq_zero] using this
    rw [hs] at e2
    have hr : C'.r = C.r := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 2 * (3 * (C'.r - C.r)) = 0 := by linear_combination e2
      simpa [boolean_component_weight, h3, sub_eq_zero] using this
    rw [hr] at eval_rename_sum_inr_eq_aeval_map
    have ht : C'.t = C.t := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 3 * (2 * (C'.t - C.t)) = 0 := by linear_combination eval_rename_sum_inr_eq_aeval_map
      simpa [boolean_component_weight, h2, sub_eq_zero] using this
    intro P
    cases P with
    | zero => rfl
    | some x y hn =>
      change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
      rw [Affine.Point.some.injEq]
      simp only [shifted_polynomial_valuation_height_bounds_5, scaled_y_transform]
      rw [h_mul_self_sqrt, hs, hr, ht]
      exact ⟨rfl, rfl⟩
  · right
    have v_none_eq_x : ((C'.u⁻¹ : Fˣ) : F) = -((C.u⁻¹ : Fˣ) : F) := eq_neg_of_add_eq_zero_left hp
    rw [v_none_eq_x] at e1 e2 eval_rename_sum_inr_eq_aeval_map
    have hs : C'.s + C.s + W.a₁ = 0 := by
      have : ((C.u⁻¹ : Fˣ) : F) * (2 * (C'.s + C.s + W.a₁)) = 0 := by linear_combination -e1
      simpa [boolean_component_weight, h2] using this
    have hr : C'.r = C.r := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 2 * (3 * (C'.r - C.r)) = 0 := by
        linear_combination e2 + ((C.u⁻¹ : Fˣ) : F) ^ 2 * (C'.s - C.s) * hs
      simpa [boolean_component_weight, h3, sub_eq_zero] using this
    rw [hr] at eval_rename_sum_inr_eq_aeval_map
    have ht : C'.t + C.t + W.a₃ + C.r * W.a₁ = 0 := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 3 * (2 * (C'.t + C.t + W.a₃ + C.r * W.a₁)) = 0 := by
        linear_combination -eval_rename_sum_inr_eq_aeval_map
      simpa [boolean_component_weight, h2] using this
    intro P
    cases P with
    | zero => rfl
    | some x y hn =>
      change Affine.Point.some _ _ _ = -Affine.Point.some _ _ _
      rw [Affine.Point.neg_some, Affine.Point.some.injEq, scaled_negY_commutes]
      simp only [shifted_polynomial_valuation_height_bounds_5, scaled_y_transform, Affine.negY]
      rw [v_none_eq_x, hr]
      constructor
      · ring
      · linear_combination ((C.u⁻¹ : Fˣ) : F) ^ 3 * (x - C.r) * hs +
          ((C.u⁻¹ : Fˣ) : F) ^ 3 * ht

end Change

private lemma j_curve_discriminant_formula {K : Type} [Field K] (j : K) (h : j - 1728 ≠ 0) :
    (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 j).Δ = j ^ 2 / (j - 1728) ^ 3 := by
  simp only [weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  field_simp
  ring

private lemma j_curve_c4_formula {K : Type} [Field K] (j : K) (h : j - 1728 ≠ 0) :
    (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 j).c₄ = j / (j - 1728) := by
  simp only [weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  field_simp
  ring

section Galois

variable {F : Type} [Field F]

private lemma base_change_eq_map_valuation_height_bounds_5 (V : WeierstrassCurve F) :
    V.baseChange (AlgebraicClosure F) = V.map (algebraMap F (AlgebraicClosure F)) := rfl

private lemma variable_change_commutes_with_galois {W N : WeierstrassCurve F} {C : VariableChange (AlgebraicClosure F)}
    (h : C • W.baseChange (AlgebraicClosure F) = N.baseChange (AlgebraicClosure F))
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    C.map ((σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) :
      AlgebraicClosure F →+* AlgebraicClosure F) • W.baseChange (AlgebraicClosure F) =
        N.baseChange (AlgebraicClosure F) := by
  rw [← map_baseChange W (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F), map_variableChange,
    h, map_baseChange]

private lemma galois_torsion_point_compat {W N : WeierstrassCurve F}
    {C : VariableChange (AlgebraicClosure F)}
    (h : C • W.baseChange (AlgebraicClosure F) = N.baseChange (AlgebraicClosure F))
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : weierstrass_points_algebraic_closure W) :
    galois_action_on_weierstrass_points N σ (place_at_index h P) = place_at_index (variable_change_commutes_with_galois h σ) (galois_action_on_weierstrass_points W σ P) := by
  cases P with
  | zero => rfl
  | some x y hn =>
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    simp [shifted_polynomial_valuation_height_bounds_5, scaled_y_transform, VariableChange.map]

end Galois

theorem j_invariant_reduction_property_valuation_height_bounds_5_3 : j_invariant_reduction_property_valuation_height_bounds_5_2 := by
  classical
  intro F _ _ W hΔ hj0 hj1
  have hd : j_invariant_variant W - 1728 ≠ 0 := sub_ne_zero.mpr hj1
  have h_scale : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 (j_invariant_variant W)).Δ ≠ 0 := by
    rw [j_curve_discriminant_formula _ hd]
    exact div_ne_zero (pow_ne_zero 2 hj0) (pow_ne_zero 3 hd)
  have h_witness_17 : j_invariant_variant (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 (j_invariant_variant W)) = j_invariant_variant W := by
    change (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 (j_invariant_variant W)).c₄ ^ 3 / (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 (j_invariant_variant W)).Δ = j_invariant_variant W
    rw [j_curve_c4_formula _ hd, j_curve_discriminant_formula _ hd]
    field_simp
  refine ⟨h_scale, h_witness_17, ?_⟩
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  have h_c_sq_bound : W.c₄ ≠ 0 := fun h ↦ hj0 (by simp [j_invariant_variant, h])
  have h_c6_eq : W.c₆ ≠ 0 := fun h ↦ hj1 (by
    have hr := W.c_relation
    rw [h] at hr
    unfold j_invariant_variant
    field_simp
    linear_combination -hr)
  have : (W.baseChange (AlgebraicClosure F)).IsElliptic :=
    ⟨by rw [base_change_eq_map_valuation_height_bounds_5, map_Δ]; exact ((map_ne_zero _).mpr hΔ).isUnit⟩
  have : ((weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 (j_invariant_variant W)).baseChange (AlgebraicClosure F)).IsElliptic :=
    ⟨by rw [base_change_eq_map_valuation_height_bounds_5, map_Δ]; exact ((map_ne_zero _).mpr h_scale).isUnit⟩
  have j_not_in_k : (W.baseChange (AlgebraicClosure F)).j =
      ((weierstrass_curve_from_j_invariant_valuation_height_bounds_5_3 (j_invariant_variant W)).baseChange (AlgebraicClosure F)).j := by
    have key : ∀ V : WeierstrassCurve F, ∀ _ : (V.baseChange (AlgebraicClosure F)).IsElliptic,
        (V.baseChange (AlgebraicClosure F)).j = algebraMap F (AlgebraicClosure F) (j_invariant_variant V) := by
      intro V _
      simp only [WeierstrassCurve.j, Units.val_inv_eq_inv_val, coe_Δ']
      rw [base_change_eq_map_valuation_height_bounds_5, map_Δ, map_c₄, j_invariant_variant, div_eq_inv_mul, map_mul, map_inv₀, map_pow]
    rw [key W inferInstance, key _ inferInstance, h_witness_17]
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq _ _ j_not_in_k
  have h_c4_ne_zero_2 : (W.baseChange (AlgebraicClosure F)).c₄ ≠ 0 := by
    rw [base_change_eq_map_valuation_height_bounds_5, map_c₄]; exact (map_ne_zero _).mpr h_c_sq_bound
  have h_c6_ne_zero_2 : (W.baseChange (AlgebraicClosure F)).c₆ ≠ 0 := by
    rw [base_change_eq_map_valuation_height_bounds_5, map_c₆]; exact (map_ne_zero _).mpr h_c6_eq
  refine ⟨variable_change_add_equiv hC, fun σ ↦ ?_, fun p T hT ↦ (weierstrass_height_invariant hC p T hT).symm⟩
  rcases variable_change_unique_up_to_sign hC (variable_change_commutes_with_galois hC σ) two_ne_zero three_ne_zero h_c4_ne_zero_2 h_c6_ne_zero_2
    with hs | hs
  · refine ⟨1, Or.inl rfl, fun P ↦ ?_⟩
    rw [one_smul]
    change place_at_index hC (galois_action_on_weierstrass_points W σ P) = galois_action_on_weierstrass_points _ σ (place_at_index hC P)
    rw [galois_torsion_point_compat hC σ, hs]
  · refine ⟨-1, Or.inr rfl, fun P ↦ ?_⟩
    rw [neg_one_zsmul]
    change place_at_index hC (galois_action_on_weierstrass_points W σ P) = -galois_action_on_weierstrass_points _ σ (place_at_index hC P)
    rw [galois_torsion_point_compat hC σ, hs, neg_neg]

end valuation_height_bounds_4
