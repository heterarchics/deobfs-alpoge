module

public import Proofs.formal_group_weierstrass

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_inflection_points

open WeierstrassCurve Polynomial

open scoped Classical

section weighted_log_integral_bound

variable {L : Type*} [Field L]

structure is_inflection_point (E : WeierstrassCurve L) (x₀ y₀ : L) : Prop where
  eqn : y₀ ^ 2 + E.a₁ * x₀ * y₀ + E.a₃ * y₀ = x₀ ^ 3 + E.a₂ * x₀ ^ 2 + E.a₄ * x₀ + E.a₆
  dX : E.a₁ * y₀ = 3 * x₀ ^ 2 + 2 * E.a₂ * x₀ + E.a₄
  imaginary_part_det : 2 * y₀ + E.a₁ * x₀ + E.a₃ = 0

variable {E : WeierstrassCurve L} {x₀ y₀ : L}

lemma affine_eq_shifted_at_inflection (h : is_inflection_point E x₀ y₀) (x y : L) :
    E.toAffine.Equation x y ↔ (y - y₀) ^ 2 + E.a₁ * (x - x₀) * (y - y₀) -
      (E.a₂ + 3 * x₀) * (x - x₀) ^ 2 = (x - x₀) ^ 3 := by
  rw [Affine.equation_iff]
  constructor <;> intro hxy
  · linear_combination hxy - h.eqn - (x - x₀) * h.dX - (y - y₀) * h.imaginary_part_det
  · linear_combination hxy + h.eqn + (x - x₀) * h.dX + (y - y₀) * h.imaginary_part_det

lemma inflection_not_nonsingular (h : is_inflection_point E x₀ y₀) {x y : L}
    (hn : E.toAffine.Nonsingular x y) : ¬(x = x₀ ∧ y = y₀) := by
  rintro ⟨rfl, rfl⟩
  rcases ((Affine.nonsingular_iff' _ _).1 hn).2 with h1 | h1
  · exact h1 (by linear_combination h.dX)
  · exact h1 h.imaginary_part_det

lemma inflection_x_differs_from_nonsingular (h : is_inflection_point E x₀ y₀) {x y : L}
    (hn : E.toAffine.Nonsingular x y) : x - x₀ ≠ 0 := by
  intro hu
  have hs := (affine_eq_shifted_at_inflection h x y).1 hn.1
  have boolean_component_weight : (y - y₀) ^ 2 = 0 := by rw [hu] at hs; linear_combination hs
  exact inflection_not_nonsingular h hn
    ⟨sub_eq_zero.1 hu, sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 boolean_component_weight)⟩

def tangent_line_residual (x₀ y₀ γ x y : L) : L := (y - y₀) - γ * (x - x₀)

lemma tangent_residual_negation_symmetry (h : is_inflection_point E x₀ y₀) {α β : L} (hsum : α + β = -E.a₁)
    (x y : L) : tangent_line_residual x₀ y₀ α x (E.toAffine.negY x y) = -tangent_line_residual x₀ y₀ β x y := by
  simp only [tangent_line_residual, Affine.negY]
  linear_combination -h.imaginary_part_det - (x - x₀) * hsum

lemma tangent_residual_product_cubic (h : is_inflection_point E x₀ y₀) {α β : L} (hsum : α + β = -E.a₁)
    (H_product_rule : α * β = -(E.a₂ + 3 * x₀)) {x y : L} (hxy : E.toAffine.Equation x y) :
    tangent_line_residual x₀ y₀ α x y * tangent_line_residual x₀ y₀ β x y = (x - x₀) ^ 3 := by
  have hs := (affine_eq_shifted_at_inflection h x y).1 hxy
  simp only [tangent_line_residual]
  linear_combination hs - (x - x₀) * (y - y₀) * hsum + (x - x₀) ^ 2 * H_product_rule

lemma tangent_residuals_nonzero (h : is_inflection_point E x₀ y₀) {α β : L} (hsum : α + β = -E.a₁)
    (H_product_rule : α * β = -(E.a₂ + 3 * x₀)) {x y : L} (hn : E.toAffine.Nonsingular x y) :
    tangent_line_residual x₀ y₀ α x y ≠ 0 ∧ tangent_line_residual x₀ y₀ β x y ≠ 0 := by
  have hm := tangent_residual_product_cubic h hsum H_product_rule hn.1
  have hu := inflection_x_differs_from_nonsingular h hn
  have h3 : (x - x₀) ^ 3 ≠ 0 := pow_ne_zero 3 hu
  rw [← hm] at h3
  exact ⟨left_ne_zero_of_mul h3, right_ne_zero_of_mul h3⟩

lemma chord_slope_factorization (h : is_inflection_point E x₀ y₀) {x₁ y₁ x₂ y₂ ℓ : L}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂)) (hℓ : ℓ = E.toAffine.slope x₁ x₂ y₁ y₂) :
    y₂ - y₀ = ℓ * (x₂ - x₀) + (y₁ - y₀ - ℓ * (x₁ - x₀)) ∧
    (x₁ - x₀) * (x₂ - x₀) + (x₁ - x₀) * (E.toAffine.addX x₁ x₂ ℓ - x₀) +
        (x₂ - x₀) * (E.toAffine.addX x₁ x₂ ℓ - x₀) =
      -(y₁ - y₀ - ℓ * (x₁ - x₀)) * (2 * ℓ + E.a₁) ∧
    (x₁ - x₀) * (x₂ - x₀) * (E.toAffine.addX x₁ x₂ ℓ - x₀) = (y₁ - y₀ - ℓ * (x₁ - x₀)) ^ 2 := by
  have H := Affine.addPolynomial_slope h₁ h₂ hxy
  rw [← hℓ] at H
  have H0 := congrArg (Polynomial.eval x₀) H
  have H1 := congrArg (Polynomial.eval (x₀ + 1)) H
  simp only [Affine.addPolynomial, Affine.linePolynomial, Affine.polynomial, eval_neg, eval_mul,
    eval_sub, eval_add, eval_pow, eval_C, eval_X, Affine.addX] at H0 H1
  simp only [Affine.addX]
  refine ⟨?_, ?_, ?_⟩
  · by_cases hx : x₁ = x₂
    · have hy : y₁ ≠ E.toAffine.negY x₂ y₂ := fun hy => hxy ⟨hx, hy⟩
      have := Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
      subst hx this
      ring
    · rw [hℓ, Affine.slope_of_X_ne hx]
      have hx' : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
      field_simp
      ring
  · linear_combination H1 - H0 - h.dX - ℓ * h.imaginary_part_det
  · linear_combination -H0 + h.eqn + (y₁ - y₀ - ℓ * (x₁ - x₀)) * h.imaginary_part_det

lemma triple_tangent_residual_product (h : is_inflection_point E x₀ y₀) {x₁ y₁ x₂ y₂ ℓ γ : L}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂)) (hℓ : ℓ = E.toAffine.slope x₁ x₂ y₁ y₂)
    (hγ : γ ^ 2 + E.a₁ * γ - (E.a₂ + 3 * x₀) = 0) :
    tangent_line_residual x₀ y₀ γ x₁ y₁ * tangent_line_residual x₀ y₀ γ x₂ y₂ *
        tangent_line_residual x₀ y₀ γ (E.toAffine.addX x₁ x₂ ℓ) (E.toAffine.negAddY x₁ x₂ y₁ ℓ) =
      (y₁ - y₀ - ℓ * (x₁ - x₀)) ^ 3 := by
  obtain ⟨linear_le_tower, e2_intertwining, h_ratio_bound_2⟩ := chord_slope_factorization h h₁ h₂ hxy hℓ
  simp only [tangent_line_residual, Affine.negAddY, Affine.addX] at *
  linear_combination
    ((y₁ - y₀ - γ * (x₁ - x₀)) * (ℓ * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₁) + y₁ - y₀ -
      γ * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₀))) * linear_le_tower +
    (ℓ - γ) ^ 3 * h_ratio_bound_2 + (ℓ - γ) ^ 2 * (y₁ - y₀ - ℓ * (x₁ - x₀)) * e2_intertwining +
    (ℓ - γ) * (y₁ - y₀ - ℓ * (x₁ - x₀)) ^ 2 * hγ

lemma double_root_symmetric_identity (h : is_inflection_point E x₀ y₀) {x₁ y₁ x₂ y₂ ℓ α : L}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂)) (hℓ : ℓ = E.toAffine.slope x₁ x₂ y₁ y₂)
    (hsum : α + α = -E.a₁) (H_product_rule : α * α = -(E.a₂ + 3 * x₀)) :
    (x₁ - x₀) * tangent_line_residual x₀ y₀ α x₂ y₂ *
        tangent_line_residual x₀ y₀ α (E.toAffine.addX x₁ x₂ ℓ) (E.toAffine.negAddY x₁ x₂ y₁ ℓ) +
      (x₂ - x₀) * tangent_line_residual x₀ y₀ α x₁ y₁ *
        tangent_line_residual x₀ y₀ α (E.toAffine.addX x₁ x₂ ℓ) (E.toAffine.negAddY x₁ x₂ y₁ ℓ) +
      (E.toAffine.addX x₁ x₂ ℓ - x₀) * tangent_line_residual x₀ y₀ α x₁ y₁ * tangent_line_residual x₀ y₀ α x₂ y₂ =
    0 := by
  obtain ⟨linear_le_tower, e2_intertwining, h_ratio_bound_2⟩ := chord_slope_factorization h h₁ h₂ hxy hℓ
  simp only [tangent_line_residual, Affine.negAddY, Affine.addX] at *
  linear_combination
    ((x₁ - x₀) * (ℓ * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₁) + y₁ - y₀ -
      α * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₀)) +
      (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₀) * (y₁ - y₀ - α * (x₁ - x₀))) * linear_le_tower +
    3 * (ℓ - α) ^ 2 * h_ratio_bound_2 + 2 * (ℓ - α) * (y₁ - y₀ - ℓ * (x₁ - x₀)) * e2_intertwining +
    (y₁ - y₀ - ℓ * (x₁ - x₀)) ^ 2 * ((2 * α - ℓ) * hsum - H_product_rule)

end weighted_log_integral_bound

section section_start_14

variable {L : Type*} [Field L] {E : WeierstrassCurve L} {x₀ y₀ α β : L}

noncomputable def ratio_function_on_points (x₀ y₀ α β : L) : E.toAffine.Point → L
  | .zero => 1
  | .some x y _ => tangent_line_residual x₀ y₀ α x y / tangent_line_residual x₀ y₀ β x y

noncomputable def eisSummand4_limit_value (x₀ y₀ α : L) : E.toAffine.Point → L
  | .zero => 0
  | .some x y _ => (x - x₀) / tangent_line_residual x₀ y₀ α x y

lemma ratio_function_nonzero (h : is_inflection_point E x₀ y₀) (hsum : α + β = -E.a₁)
    (H_product_rule : α * β = -(E.a₂ + 3 * x₀)) (P : E.toAffine.Point) : ratio_function_on_points x₀ y₀ α β P ≠ 0 := by
  rcases P with _ | ⟨x, y, hn⟩
  · exact one_ne_zero
  · exact div_ne_zero (tangent_residuals_nonzero h hsum H_product_rule hn).1
      (tangent_residuals_nonzero h hsum H_product_rule hn).2

lemma ratio_function_multiplicative (h : is_inflection_point E x₀ y₀) (hsum : α + β = -E.a₁)
    (H_product_rule : α * β = -(E.a₂ + 3 * x₀)) (P Q : E.toAffine.Point) :
    ratio_function_on_points x₀ y₀ α β (P + Q) = ratio_function_on_points x₀ y₀ α β P * ratio_function_on_points x₀ y₀ α β Q := by
  have hα : α ^ 2 + E.a₁ * α - (E.a₂ + 3 * x₀) = 0 := by linear_combination α * hsum - H_product_rule
  have hβ : β ^ 2 + E.a₁ * β - (E.a₂ + 3 * x₀) = 0 := by linear_combination β * hsum - H_product_rule
  have hsum' : β + α = -E.a₁ := by linear_combination hsum
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact (one_mul _).symm
  · exact (one_mul _).symm
  · exact (mul_one _).symm
  · obtain ⟨hα₂, h_remaining_10⟩ := tangent_residuals_nonzero h hsum H_product_rule h₂
    by_cases hxy : x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂
    · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
      obtain ⟨rfl, rfl⟩ := hxy
      show (1 : L) = _
      simp only [ratio_function_on_points]
      rw [tangent_residual_negation_symmetry h hsum, tangent_residual_negation_symmetry h hsum']
      field_simp
    · rw [Affine.Point.add_some hxy]
      simp only [ratio_function_on_points]
      obtain ⟨hα₁, hβ₁⟩ := tangent_residuals_nonzero h hsum H_product_rule h₁
      obtain ⟨hα₃, h_residual_nonzero⟩ := tangent_residuals_nonzero h hsum H_product_rule (Affine.nonsingular_add h₁ h₂ hxy)
      have hA := triple_tangent_residual_product h h₁.1 h₂.1 hxy rfl hα
      have hB := triple_tangent_residual_product h h₁.1 h₂.1 hxy rfl hβ
      simp only [Affine.addY] at hα₃ h_residual_nonzero ⊢
      rw [tangent_residual_negation_symmetry h hsum] at hα₃ ⊢
      rw [tangent_residual_negation_symmetry h hsum'] at h_residual_nonzero ⊢
      rw [div_mul_div_comm, div_eq_div_iff h_residual_nonzero (mul_ne_zero hβ₁ h_remaining_10)]
      linear_combination hA - hB

lemma additive_map_add (h : is_inflection_point E x₀ y₀) (hsum : α + α = -E.a₁)
    (H_product_rule : α * α = -(E.a₂ + 3 * x₀)) (P Q : E.toAffine.Point) :
    eisSummand4_limit_value x₀ y₀ α (P + Q) = eisSummand4_limit_value x₀ y₀ α P + eisSummand4_limit_value x₀ y₀ α Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact (zero_add _).symm
  · exact (zero_add _).symm
  · exact (add_zero _).symm
  · obtain ⟨hα₂, -⟩ := tangent_residuals_nonzero h hsum H_product_rule h₂
    by_cases hxy : x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂
    · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
      obtain ⟨rfl, rfl⟩ := hxy
      show (0 : L) = _
      simp only [eisSummand4_limit_value]
      rw [tangent_residual_negation_symmetry h hsum, div_neg, neg_add_cancel]
    · rw [Affine.Point.add_some hxy]
      simp only [eisSummand4_limit_value]
      obtain ⟨hα₁, -⟩ := tangent_residuals_nonzero h hsum H_product_rule h₁
      obtain ⟨hα₃, -⟩ := tangent_residuals_nonzero h hsum H_product_rule (Affine.nonsingular_add h₁ h₂ hxy)
      have hS := double_root_symmetric_identity h h₁.1 h₂.1 hxy rfl hsum H_product_rule
      simp only [Affine.addY] at hα₃ ⊢
      rw [tangent_residual_negation_symmetry h hsum] at hα₃ ⊢
      rw [div_add_div _ _ hα₁ hα₂, div_eq_div_iff hα₃ (mul_ne_zero hα₁ hα₂)]
      linear_combination hS

noncomputable def affine_to_units_additive_hom (h : is_inflection_point E x₀ y₀) (hsum : α + β = -E.a₁)
    (H_product_rule : α * β = -(E.a₂ + 3 * x₀)) : E.toAffine.Point →+ Additive Lˣ where
  toFun P := Additive.ofMul (Units.mk0 (ratio_function_on_points x₀ y₀ α β P) (ratio_function_nonzero h hsum H_product_rule P))
  map_zero' := by
    show Additive.ofMul _ = Additive.ofMul 1
    congr 1
    ext
    rfl
  map_add' P Q := by
    show Additive.ofMul _ = Additive.ofMul (_ * _)
    congr 1
    ext
    exact ratio_function_multiplicative h hsum H_product_rule P Q

noncomputable def affine_to_add_hom (h : is_inflection_point E x₀ y₀) (hsum : α + α = -E.a₁)
    (H_product_rule : α * α = -(E.a₂ + 3 * x₀)) : E.toAffine.Point →+ L where
  toFun := eisSummand4_limit_value x₀ y₀ α
  map_zero' := rfl
  map_add' := additive_map_add h hsum H_product_rule

lemma units_map_zsmul (h : is_inflection_point E x₀ y₀) (hsum : α + β = -E.a₁)
    (H_product_rule : α * β = -(E.a₂ + 3 * x₀)) (z : ℤ) (P : E.toAffine.Point) :
    ratio_function_on_points x₀ y₀ α β (z • P) = ratio_function_on_points x₀ y₀ α β P ^ z := by
  show ((Additive.toMul (affine_to_units_additive_hom h hsum H_product_rule (z • P)) : Lˣ) : L) =
    ((Additive.toMul (affine_to_units_additive_hom h hsum H_product_rule P) : Lˣ) : L) ^ z
  rw [map_zsmul, toMul_zsmul, Units.val_zpow_eq_zpow_val]

lemma additive_map_zsmul (h : is_inflection_point E x₀ y₀) (hsum : α + α = -E.a₁)
    (H_product_rule : α * α = -(E.a₂ + 3 * x₀)) (z : ℤ) (P : E.toAffine.Point) :
    eisSummand4_limit_value x₀ y₀ α (z • P) = z * eisSummand4_limit_value x₀ y₀ α P := by
  show affine_to_add_hom h hsum H_product_rule (z • P) = z * affine_to_add_hom h hsum H_product_rule P
  rw [map_zsmul, zsmul_eq_mul]

lemma units_map_eq_one_iff_zero (h : is_inflection_point E x₀ y₀) (kernel_nonzero : α ≠ β)
    (P : E.toAffine.Point) (hP : ratio_function_on_points x₀ y₀ α β P = 1) : P = 0 := by
  rcases P with _ | ⟨x, y, hn⟩
  · rfl
  · exfalso
    simp only [ratio_function_on_points] at hP
    have hβ : tangent_line_residual x₀ y₀ β x y ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hP
      exact zero_ne_one hP
    have he := (div_eq_one_iff_eq hβ).1 hP
    simp only [tangent_line_residual] at he
    have hm : (β - α) * (x - x₀) = 0 := by linear_combination he
    rcases mul_eq_zero.1 hm with h1 | h1
    · exact kernel_nonzero (sub_eq_zero.1 h1).symm
    · exact inflection_x_differs_from_nonsingular h hn h1

lemma additive_map_eq_zero_iff_zero (h : is_inflection_point E x₀ y₀) (hsum : α + α = -E.a₁)
    (H_product_rule : α * α = -(E.a₂ + 3 * x₀)) (P : E.toAffine.Point) (hP : eisSummand4_limit_value x₀ y₀ α P = 0) :
    P = 0 := by
  rcases P with _ | ⟨x, y, hn⟩
  · rfl
  · exfalso
    simp only [eisSummand4_limit_value] at hP
    rcases div_eq_zero_iff.1 hP with h1 | h1
    · exact inflection_x_differs_from_nonsingular h hn h1
    · exact (tangent_residuals_nonzero h hsum H_product_rule hn).1 h1

lemma units_map_swap_inverse (P : E.toAffine.Point) :
    ratio_function_on_points x₀ y₀ β α P = (ratio_function_on_points x₀ y₀ α β P)⁻¹ := by
  rcases P with _ | ⟨x, y, hn⟩
  · exact inv_one.symm
  · exact (inv_div _ _).symm

end section_start_14

end valuation_height_bounds_4.weierstrass_inflection_points
