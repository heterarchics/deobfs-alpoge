module
public import Proofs.minimal_weierstrass_equation
public import Proofs.quadratic_cubic_transform
public import Proofs.weierstrass_variable_change

@[expose] public section

namespace valuation_height_bounds_4

open IsDedekindDomain NumberField WeierstrassCurve Module

private lemma x_polynomial_variable_change_scaling {K : Type} [Field K] (W : WeierstrassCurve K)
    (C : VariableChange K) (x : K) :
    weierstrass_cubic_polynomial W ((C.u : K) ^ 2 * x + C.r) = (C.u : K) ^ 6 * weierstrass_cubic_polynomial (C • W) x := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [weierstrass_cubic_polynomial, variableChange_b₂, variableChange_b₄, variableChange_b₆,
    Units.val_inv_eq_inv_val]
  field_simp
  ring

open Classical in
private lemma tamagawa_number_variable_change_invariance {K : Type} [Field K] (W : WeierstrassCurve K)
    (C : VariableChange K) (e : (C • W).toAffine.Point ≃+ W.toAffine.Point)
    (he : ∀ P, P ≠ 0 → (e P).xRep 0 = (C.u : K) ^ 2 * P.xRep 0 + C.r) (p : ℕ)
    (T : (C • W).toAffine.Point) (hT : addOrderOf T = p) :
    division_polynomial_product W p (e T) = division_polynomial_product (C • W) p T := by
  have H_product_rule : ∏ k ∈ Finset.Ico 1 p, weierstrass_cubic_polynomial W ((k • e T).xRep 0) =
      ((C.u : K) ^ 6) ^ (p - 1) * ∏ k ∈ Finset.Ico 1 p, weierstrass_cubic_polynomial (C • W) ((k • T).xRep 0) := by
    rw [← Nat.card_Ico 1 p, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have h_length_bound_3 : k • T ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by omega) (hT ▸ hk.2)
    rw [← map_nsmul, he _ h_length_bound_3, x_polynomial_variable_change_scaling]
  rw [division_polynomial_product, division_polynomial_product, H_product_rule, variableChange_Δ, Units.val_inv_eq_inv_val]
  have hu : (C.u : K) ^ 12 ≠ 0 := pow_ne_zero _ C.u.ne_zero
  generalize ∏ k ∈ Finset.Ico 1 p, weierstrass_cubic_polynomial (C • W) ((k • T).xRep 0) = P
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, inv_pow, inv_pow, div_eq_mul_inv, div_eq_mul_inv,
    mul_inv, inv_inv]
  ring

private lemma withzero_power_le_one_implies_le_one {x : WithZero (Multiplicative ℤ)} {n : ℕ} (hn : n ≠ 0)
    (h : x ^ n ≤ 1) : x ≤ 1 :=
  le_of_not_gt fun hx => (one_lt_pow' hx hn).not_ge h

open Classical in
theorem minimal_weierstrass_model_existence {K : Type} [Field K]
    (val : Valuation K (WithZero (Multiplicative ℤ))) (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0)
    (u : K) (hu : u ^ 12 = W.Δ) (hj : val (j_invariant_variant W) ≤ 1) (h2 : val (2 : K) = 1)
    (h3 : val (3 : K) = 1) :
    ∃ (W' : WeierstrassCurve K) (φ : W'.toAffine.Point ≃+ W.toAffine.Point),
      minimal_weierstrass_equation val W' ∧
      (∀ T : W.toAffine.Point, T ≠ 0 → (φ.symm T).xRep 0 = (36 * T.xRep 0 + 3 * W.b₂) / u ^ 2) ∧
      ∀ (p : ℕ) (T : W'.toAffine.Point), p.Prime → 3 ≤ p → addOrderOf T = p →
        division_polynomial_product W p (φ T) = division_polynomial_product W' p T := by
  have kernel_nonzero : ∀ x : K, val x = 1 → x ≠ 0 := fun x hx h0 => by simp [h0] at hx
  have h2' := kernel_nonzero 2 h2
  have h_g3_fixed := kernel_nonzero 3 h3
  have reduction_coordinate_height_dichotomy : (6 : K) ≠ 0 := by
    have : (6 : K) = 2 * 3 := by norm_num
    rw [this]
    exact mul_ne_zero h2' h_g3_fixed
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hΔ (by rw [← hu]; ring)
  let C : VariableChange K :=
    ⟨Units.mk0 (u / 6) (div_ne_zero hu0 reduction_coordinate_height_dichotomy), -W.b₂ / 12, -W.a₁ / 2,
      -(W.a₃ + -W.b₂ / 12 * W.a₁) / 2⟩
  have h_unit_cofactor : (C.u : K) = u / 6 := rfl
  have cramer_rule_det : C.r = -W.b₂ / 12 := rfl
  have hCs : C.s = -W.a₁ / 2 := rfl
  have h_c_le_t : C.t = -(W.a₃ + -W.b₂ / 12 * W.a₁) / 2 := rfl
  obtain ⟨e, he⟩ := scaled_affine_isomorphism K W C
  have h12 : (12 : K) ≠ 0 := by
    have : (12 : K) = 2 * 6 := by norm_num
    rw [this]
    exact mul_ne_zero h2' reduction_coordinate_height_dichotomy
  have ha₁ : (C • W).a₁ = 0 := by
    rw [variableChange_a₁, hCs]
    apply mul_eq_zero_of_right
    field_simp
    ring
  have ha₂ : (C • W).a₂ = 0 := by
    rw [variableChange_a₂, hCs, cramer_rule_det]
    apply mul_eq_zero_of_right
    simp only [b₂]
    field_simp
    ring
  have ha₃ : (C • W).a₃ = 0 := by
    rw [variableChange_a₃, h_c_le_t, cramer_rule_det]
    apply mul_eq_zero_of_right
    field_simp
    ring
  have h_four_le_b_pow : (48 : K) ≠ 0 := by
    rw [show (48 : K) = 2 ^ 4 * 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2') h_g3_fixed
  have eight_sixty_four_ne_zero : (864 : K) ≠ 0 := by
    rw [show (864 : K) = 2 ^ 5 * 3 ^ 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2') (pow_ne_zero _ h_g3_fixed)
  have val_eq_one_2 : val (-27 : K) = 1 := by
    rw [Valuation.map_neg, show (27 : K) = 3 ^ 3 by norm_num, map_pow, h3, one_pow]
  have h_val_neg54 : val (-54 : K) = 1 := by
    rw [Valuation.map_neg, show (54 : K) = 2 * 3 ^ 3 by norm_num, map_mul, map_pow, h2, h3,
      one_pow, one_mul]
  have h_weight_bound_3 : val (1728 : K) = 1 := by
    rw [show (1728 : K) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3, one_pow,
      one_pow, one_mul]
  have hjc : j_invariant_variant W = (W.c₄ / u ^ 4) ^ 3 := by
    rw [j_invariant_variant, ← hu, div_pow, ← pow_mul]
  have j_inv_variant_eq_sq : j_invariant_variant W - 1728 = (W.c₆ / u ^ 6) ^ 2 := by
    have hr := W.c_relation
    rw [j_invariant_variant, ← hu]
    rw [← hu] at hr
    field_simp
    linear_combination -hr
  have h_c_sq_bound : val (W.c₄ / u ^ 4) ≤ 1 := withzero_power_le_one_implies_le_one (n := 3) (by norm_num) (by
    rw [← map_pow, ← hjc]
    exact hj)
  have h_c6_eq : val (W.c₆ / u ^ 6) ≤ 1 := withzero_power_le_one_implies_le_one (n := 2) (by norm_num) (by
    rw [← map_pow, ← j_inv_variant_eq_sq]
    exact (Valuation.map_sub _ _ _).trans (max_le hj h_weight_bound_3.le))
  have h_a4_zero : (C • W).a₄ = -27 * (W.c₄ / u ^ 4) := by
    have hc : (C • W).c₄ = -48 * (C • W).a₄ := by
      simp only [c₄, b₂, b₄, ha₁, ha₂, ha₃]
      ring
    have h : (C • W).a₄ = -(C • W).c₄ / 48 := by
      rw [hc]
      field_simp
    rw [h, variableChange_c₄, Units.val_inv_eq_inv_val, h_unit_cofactor]
    field_simp
    ring
  have a6_ne_zero_2 : (C • W).a₆ = -54 * (W.c₆ / u ^ 6) := by
    have hc : (C • W).c₆ = -864 * (C • W).a₆ := by
      simp only [c₆, b₂, b₄, b₆, ha₁, ha₂, ha₃]
      ring
    have h : (C • W).a₆ = -(C • W).c₆ / 864 := by
      rw [hc]
      field_simp
    rw [h, variableChange_c₆, Units.val_inv_eq_inv_val, h_unit_cofactor]
    field_simp
    ring
  have delta_ne_zero_4 : (C • W).Δ = 6 ^ 12 := by
    rw [variableChange_Δ, Units.val_inv_eq_inv_val, h_unit_cofactor, ← hu]
    field_simp
  refine ⟨C • W, e, ⟨ha₁, ha₂, ha₃, ?_, ?_, ?_, h2, h3⟩, fun T hT => ?_,
    fun p T _ _ hT => tamagawa_number_variable_change_invariance W C e he p T hT⟩
  · rw [h_a4_zero, map_mul, val_eq_one_2, one_mul]
    exact h_c_sq_bound
  · rw [a6_ne_zero_2, map_mul, h_val_neg54, one_mul]
    exact h_c6_eq
  · rw [delta_ne_zero_4, show (6 : K) = 2 * 3 by norm_num, map_pow, map_mul, h2, h3, one_mul, one_pow]
  · have hP : e.symm T ≠ 0 := fun h => hT (by simpa using congrArg e h)
    have h := he _ hP
    rw [AddEquiv.apply_symm_apply, h_unit_cofactor, cramer_rule_det] at h
    rw [h]
    field_simp
    ring

end valuation_height_bounds_4
