module
public import Proofs.p_adic_curve_covering

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve

private lemma ultrametric_root_norm_lt_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {X X₃ ℓ a b F A : K} (hX : 1 ≤ ‖X‖) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hF : ‖F‖ < 1)
    (hA : ‖A‖ < 1) (hsum : X + X₃ = ℓ ^ 2 + a * ℓ - b) (hmul : X * X₃ = -(F + A * ℓ)) :
    ‖X₃‖ < 1 := by
  by_contra! h₃
  have hsub (u v : K) : ‖u - v‖ ≤ max ‖u‖ ‖v‖ := by
    simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max u (-v)
  have H_product_rule : max ‖X‖ ‖X₃‖ ≤ ‖X * X₃‖ := by
    rw [norm_mul]
    exact max_le (le_mul_of_one_le_right (by positivity) h₃)
      (le_mul_of_one_le_left (by positivity) hX)
  have hmul' : ‖X * X₃‖ ≤ max ‖F‖ (‖A‖ * ‖ℓ‖) := by
    rw [hmul, norm_neg, ← norm_mul]
    exact IsUltrametricDist.norm_add_le_max _ _
  have hℓ : 1 < ‖ℓ‖ := by
    by_contra! hℓ
    have : ‖A‖ * ‖ℓ‖ < 1 := (mul_le_of_le_one_right (norm_nonneg _) hℓ).trans_lt hA
    linarith [le_max_left ‖X‖ ‖X₃‖, max_lt hF this]
  have hsq : ‖ℓ‖ ^ 2 ≤ ‖ℓ‖ := by
    have h_prod_bound : ‖a * ℓ - b‖ ≤ ‖ℓ‖ := by
      refine (hsub _ _).trans (max_le ?_ (hb.trans hℓ.le))
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) ha
    have hsum' : ‖X + X₃‖ ≤ ‖ℓ‖ := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (H_product_rule.trans (hmul'.trans ?_))
      exact max_le (hF.le.trans hℓ.le) (mul_le_of_le_one_left (norm_nonneg _) hA.le)
    rw [← norm_pow, show ℓ ^ 2 = (X + X₃) - (a * ℓ - b) by rw [hsum]; ring]
    exact (hsub _ _).trans (max_le hsum' h_prod_bound)
  nlinarith

open Classical in
theorem norm_implies_coset_complement_holds : implication_norm_to_coset := by
  intro box_extension_bound p _ W P Q hP hQ
  obtain ⟨x₀, y₀, h₀, rfl, hs₀⟩ : ∃ x₀ y₀ h₀, P = .some x₀ y₀ h₀ ∧ is_in_formal_neighborhood W x₀ y₀ := by
    simpa [non_nonsingular_reduction_points, is_in_formal_neighborhood] using hP
  cases Q with
  | zero =>
    change _ + 0 ∉ _
    rwa [add_zero]
  | some x y h =>
    have hX : 1 ≤ ‖x - x₀‖ := not_lt.1 fun hlt =>
      (nonsingular_point_complement W h).1 hQ (box_extension_bound p W x₀ y₀ x y h₀.1 h.1 hs₀ hlt)
    have kernel_nonzero : x₀ ≠ x := fun he => by norm_num [he] at hX
    rw [Affine.Point.add_of_X_ne kernel_nonzero, nonsingular_point_complement, not_not]
    refine box_extension_bound p W x₀ y₀ _ _ h₀.1 (Affine.nonsingular_add h₀ h fun h' => kernel_nonzero h'.1).1 hs₀ ?_
    obtain ⟨hx₀, hA, hF⟩ := hs₀
    have e₀ := h₀.1
    have e := h.1
    simp only [Affine.equation_iff, baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      PadicInt.algebraMap_apply] at e₀ e
    have nonzero_on_ball : x - x₀ ≠ 0 := sub_ne_zero.2 kernel_nonzero.symm
    have hy : y = y₀ + (W.baseChange ℚ_[p]).toAffine.slope x₀ x y₀ y * (x - x₀) := by
      rw [Affine.slope_of_X_ne kernel_nonzero]
      field_simp
      ring
    generalize (W.baseChange ℚ_[p]).toAffine.slope x₀ x y₀ y = ℓ at hy ⊢
    subst hy
    simp only [Affine.addX, baseChange, map_a₁, map_a₂, PadicInt.algebraMap_apply]
    refine ultrametric_root_norm_lt_one (ℓ := ℓ) (b := (W.a₂ : ℚ_[p]) + 3 * x₀) hX
      (PadicInt.norm_le_one W.a₁)
      ?_ hF hA (by ring) (mul_left_cancel₀ nonzero_on_ball ?_)
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (PadicInt.norm_le_one W.a₂) ?_)
      rw [norm_mul]
      have h₃ : ‖(3 : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) 3
      nlinarith [norm_nonneg x₀]
    · linear_combination e - e₀

end valuation_height_bounds_4
