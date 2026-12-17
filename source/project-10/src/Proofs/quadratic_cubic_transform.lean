module
public import Proofs.weierstrass_torsion_height

public section

namespace valuation_height_bounds_4

open WeierstrassCurve Affine

variable {K : Type*} [Field K] (W : WeierstrassCurve K) (C : VariableChange K)

private def quadratic_transform (x : K) : K :=
  (C.u : K) ^ 2 * x + C.r

private def cubic_transform (x y : K) : K :=
  (C.u : K) ^ 3 * y + (C.u : K) ^ 2 * C.s * x + C.t

private lemma quadratic_transform_injective {x₁ x₂ : K} : quadratic_transform C x₁ = quadratic_transform C x₂ ↔ x₁ = x₂ := by
  simp [quadratic_transform]

private lemma transform_y_injective {x y₁ y₂ : K} : cubic_transform C x y₁ = cubic_transform C x y₂ ↔ y₁ = y₂ := by
  simp [cubic_transform]

private lemma equation_equiv_under_scaling (x y : K) :
    W.toAffine.Equation (quadratic_transform C x) (cubic_transform C x y) ↔ (C • W).toAffine.Equation x y := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  rw [equation_iff', equation_iff']
  convert (mul_eq_zero_iff_left (pow_ne_zero 6 hu)) using 2
  simp only [quadratic_transform, cubic_transform, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma nonsingular_equiv_under_scaling (x y : K) :
    W.toAffine.Nonsingular (quadratic_transform C x) (cubic_transform C x y) ↔ (C • W).toAffine.Nonsingular x y := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  have hY : 2 * cubic_transform C x y + W.a₁ * quadratic_transform C x + W.a₃ =
      (C.u : K) ^ 3 * (2 * y + (C • W).toAffine.a₁ * x + (C • W).toAffine.a₃) := by
    simp only [quadratic_transform, cubic_transform, variableChange_a₁, variableChange_a₃, Units.val_inv_eq_inv_val]
    field_simp
    ring
  have hX : W.a₁ * cubic_transform C x y - (3 * quadratic_transform C x ^ 2 + 2 * W.a₂ * quadratic_transform C x + W.a₄) =
      (C.u : K) ^ 4 * ((C • W).toAffine.a₁ * y -
        (3 * x ^ 2 + 2 * (C • W).toAffine.a₂ * x + (C • W).toAffine.a₄)) -
        C.s * (C.u : K) ^ 3 * (2 * y + (C • W).toAffine.a₁ * x + (C • W).toAffine.a₃) := by
    simp only [quadratic_transform, cubic_transform, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, Units.val_inv_eq_inv_val]
    field_simp
    ring
  rw [nonsingular_iff', nonsingular_iff', equation_equiv_under_scaling, hX, hY]
  refine and_congr_right' ?_
  simp only [ne_eq, ← not_and_or, not_iff_not]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hB := (mul_eq_zero.1 h₂).resolve_left (pow_ne_zero 3 hu)
    rw [hB, mul_zero, sub_zero] at h₁
    exact ⟨(mul_eq_zero.1 h₁).resolve_left (pow_ne_zero 4 hu), hB⟩
  · rintro ⟨h₁, h₂⟩
    simp [h₁, h₂]

private lemma negY_commutes_with_transform (x y : K) :
    W.toAffine.negY (quadratic_transform C x) (cubic_transform C x y) = cubic_transform C x ((C • W).toAffine.negY x y) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [negY, quadratic_transform, cubic_transform, variableChange_a₁, variableChange_a₃,
    Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma slope_transform_formula [DecidableEq K] {x₁ x₂ y₁ y₂ : K} (h₁ : (C • W).toAffine.Equation x₁ y₁)
    (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope (quadratic_transform C x₁) (quadratic_transform C x₂) (cubic_transform C x₁ y₁) (cubic_transform C x₂ y₂) =
      C.u * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ (C • W).toAffine.negY x₂ y₂ := fun hy ↦ hxy ⟨hx, hy⟩
    obtain rfl := hx
    obtain rfl := Y_eq_of_Y_ne h₁ h₂ rfl hy
    have hd : y₁ - (C • W).toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.2 hy
    have hD : cubic_transform C x₁ y₁ - cubic_transform C x₁ ((C • W).toAffine.negY x₁ y₁) =
        (C.u : K) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁) := by
      simp only [cubic_transform]
      ring
    rw [slope_of_Y_ne rfl (by rwa [negY_commutes_with_transform, Ne, transform_y_injective]), slope_of_Y_ne rfl hy,
      negY_commutes_with_transform, hD, mul_div_assoc', div_add' _ _ _ hd,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 hu) hd) hd]
    simp only [negY, quadratic_transform, cubic_transform, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, Units.val_inv_eq_inv_val]
    field_simp
    ring
  · have hX : quadratic_transform C x₁ ≠ quadratic_transform C x₂ := by rwa [Ne, quadratic_transform_injective]
    have hsub : quadratic_transform C x₁ - quadratic_transform C x₂ = (C.u : K) ^ 2 * (x₁ - x₂) := by
      simp only [quadratic_transform]
      ring
    have := sub_ne_zero.2 hx
    rw [slope_of_X_ne hX, slope_of_X_ne hx, hsub]
    simp only [cubic_transform]
    field_simp
    ring

private lemma addX_commutes_with_transform (x₁ x₂ ℓ : K) :
    W.toAffine.addX (quadratic_transform C x₁) (quadratic_transform C x₂) (C.u * ℓ + C.s) =
      quadratic_transform C ((C • W).toAffine.addX x₁ x₂ ℓ) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [addX, quadratic_transform, variableChange_a₁, variableChange_a₂, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma addY_commutes_with_transform (x₁ x₂ y₁ ℓ : K) :
    W.toAffine.addY (quadratic_transform C x₁) (quadratic_transform C x₂) (cubic_transform C x₁ y₁) (C.u * ℓ + C.s) =
      cubic_transform C ((C • W).toAffine.addX x₁ x₂ ℓ) ((C • W).toAffine.addY x₁ x₂ y₁ ℓ) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [addY, negAddY, negY, addX, quadratic_transform, cubic_transform, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, Units.val_inv_eq_inv_val]
  field_simp
  ring

private def point_map_of_scaled_to_unscaled : (C • W).toAffine.Point → W.toAffine.Point
  | 0 => 0
  | .some x y h => .some (quadratic_transform C x) (cubic_transform C x y) ((nonsingular_equiv_under_scaling W C x y).2 h)

private def point_map_additive [DecidableEq K] : (C • W).toAffine.Point →+ W.toAffine.Point where
  toFun := point_map_of_scaled_to_unscaled W C
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
    · obtain ⟨rfl, rfl⟩ := hxy
      rw [Point.add_of_Y_eq rfl rfl]
      exact (Point.add_of_Y_eq rfl (negY_commutes_with_transform W C x₁ y₂).symm).symm
    · have hxy' : ¬(quadratic_transform C x₁ = quadratic_transform C x₂ ∧
          cubic_transform C x₁ y₁ = W.toAffine.negY (quadratic_transform C x₂) (cubic_transform C x₂ y₂)) := by
        rintro ⟨hX, hY⟩
        rw [quadratic_transform_injective] at hX
        subst hX
        rw [negY_commutes_with_transform, transform_y_injective] at hY
        exact hxy ⟨rfl, hY⟩
      rw [Point.add_some hxy]
      simp only [point_map_of_scaled_to_unscaled]
      rw [Point.add_some hxy']
      simp only [slope_transform_formula W C h₁.1 h₂.1 hxy, addX_commutes_with_transform, addY_commutes_with_transform]

private lemma point_map_injective_valuation_height_bounds_5_2 : Function.Injective (point_map_of_scaled_to_unscaled W C) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  any_goals contradiction
  · rfl
  · simp only [point_map_of_scaled_to_unscaled, Point.some.injEq, quadratic_transform_injective] at h
    obtain ⟨rfl, h⟩ := h
    rw [transform_y_injective] at h
    subst h
    rfl

private lemma point_map_surjective : Function.Surjective (point_map_of_scaled_to_unscaled W C) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, rfl⟩
  set x' := (x - C.r) / (C.u : K) ^ 2
  set y' := (y - C.s * (x - C.r) - C.t) / (C.u : K) ^ 3
  have hX : quadratic_transform C x' = x := by
    simp only [quadratic_transform, x']
    field_simp
    ring
  have hY : cubic_transform C x' y' = y := by
    simp only [cubic_transform, x', y']
    field_simp
    ring
  refine ⟨.some x' y' ((nonsingular_equiv_under_scaling W C x' y').1 (by rwa [hX, hY])), ?_⟩
  simp only [point_map_of_scaled_to_unscaled, Point.some.injEq]
  exact ⟨hX, hY⟩

theorem scaled_affine_isomorphism : variable_change_x_scaling := by
  intro K _ W C
  classical
  refine ⟨AddEquiv.ofBijective (point_map_additive W C) ⟨point_map_injective_valuation_height_bounds_5_2 W C, point_map_surjective W C⟩, ?_⟩
  rintro (_ | ⟨x, y, h⟩) hP
  · exact absurd rfl hP
  · rfl

end valuation_height_bounds_4
