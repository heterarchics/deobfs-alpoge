module
public import Proofs.discriminant_divisibility

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

namespace valuation_properties_2

section l_function_analytic

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

theorem valuation_of_one_valuation_torsion_galois : local_deficiency w (1 : L) = 0 := by
  simp [local_deficiency]

theorem order_mul_additive_valuation_height_bounds_5 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    local_deficiency w (x * y) = local_deficiency w x + local_deficiency w y := by
  unfold local_deficiency
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

theorem order_pow_homogeneous_valuation_height_bounds_5 {x : L} (hx : x ≠ 0) (n : ℕ) : local_deficiency w (x ^ n) = n * local_deficiency w x := by
  induction n with
  | zero => simp [valuation_of_one_valuation_torsion_galois]
  | succ n ih =>
    rw [pow_succ, order_mul_additive_valuation_height_bounds_5 w (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem valuation_of_inverse_valuation_height_bounds_5 {x : L} (hx : x ≠ 0) : local_deficiency w x⁻¹ = -local_deficiency w x := by
  have h := order_mul_additive_valuation_height_bounds_5 w hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, valuation_of_one_valuation_torsion_galois] at h
  omega

theorem valuation_neg_valuation_properties_4 (x : L) : local_deficiency w (-x) = local_deficiency w x := by
  unfold local_deficiency
  rw [Valuation.map_neg]

theorem valuation_prod_valuation_properties_4 {ι : Type} (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, f i ≠ 0) :
    local_deficiency w (∏ i ∈ s, f i) = ∑ i ∈ s, local_deficiency w (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [valuation_of_one_valuation_torsion_galois]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      order_mul_additive_valuation_height_bounds_5 w (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem order_nat_cast_nonneg (n : ℕ) : 0 ≤ local_deficiency w (n : L) := by
  have h := w.valuation_le_one (K := L) (n : 𝓞 L)
  push_cast at h
  unfold local_deficiency
  by_cases hn : (n : L) = 0
  · simp [hn]
  · have := (WithZero.log_le_log ((Valuation.ne_zero_iff _).2 hn) one_ne_zero).2 h
    rw [WithZero.log_one] at this
    omega

theorem valuation_add_le_min_valuation_properties_4 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (local_deficiency w x) (local_deficiency w y) ≤ local_deficiency w (x + y) := by
  have boolean_component_weight := Valuation.map_add (w.valuation L) x y
  have h0 : ∀ z : L, z ≠ 0 → w.valuation L z ≠ 0 := fun z hz => (Valuation.ne_zero_iff _).2 hz
  unfold local_deficiency
  rcases le_total (w.valuation L x) (w.valuation L y) with h | h
  · rw [max_eq_right h] at boolean_component_weight
    have := (WithZero.log_le_log (h0 _ hxy) (h0 _ hy)).2 boolean_component_weight
    exact le_trans (min_le_right _ _) (by omega)
  · rw [max_eq_left h] at boolean_component_weight
    have := (WithZero.log_le_log (h0 _ hxy) (h0 _ hx)).2 boolean_component_weight
    exact le_trans (min_le_left _ _) (by omega)

theorem valuation_add_eq_min_strict {x y : L} (hx : x ≠ 0) (hy : y = 0 ∨ local_deficiency w x < local_deficiency w y) :
    x + y ≠ 0 ∧ local_deficiency w (x + y) = local_deficiency w x := by
  by_cases hy0 : y = 0
  · subst hy0
    simpa using hx
  have hlt := hy.resolve_left hy0
  have h0 : ∀ z : L, z ≠ 0 → w.valuation L z ≠ 0 := fun z hz => (Valuation.ne_zero_iff _).2 hz
  unfold local_deficiency at hlt
  have boolean_component_weight : w.valuation L y < w.valuation L x :=
    (WithZero.log_lt_log (h0 _ hy0) (h0 _ hx)).1 (by omega)
  have heq := Valuation.map_add_eq_of_lt_left (w.valuation L) boolean_component_weight
  refine ⟨fun h => h0 _ hx ?_, ?_⟩
  · rw [← heq, h, map_zero]
  · unfold local_deficiency
    rw [heq]

def valuation_bound_pred_valuation_properties_4 (m : ℤ) (x : L) : Prop := x = 0 ∨ m < 3 * local_deficiency w x

variable {w}

theorem valuation_bound_pred_valuation_properties_4.mono {m n : ℤ} {x : L} (h : valuation_bound_pred_valuation_properties_4 w m x) (hnm : n ≤ m) : valuation_bound_pred_valuation_properties_4 w n x :=
  h.imp_right fun h => by omega

theorem valuation_bound_pred_valuation_properties_4.add {m : ℤ} {x y : L} (hx : valuation_bound_pred_valuation_properties_4 w m x) (hy : valuation_bound_pred_valuation_properties_4 w m y) :
    valuation_bound_pred_valuation_properties_4 w m (x + y) := by
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  by_cases hx0 : x = 0
  · subst hx0
    simpa using hy
  by_cases hy0 : y = 0
  · subst hy0
    simpa using hx
  have h1 := hx.resolve_left hx0
  have h2 := hy.resolve_left hy0
  have h := valuation_add_le_min_valuation_properties_4 w hx0 hy0 hxy
  right
  rcases min_choice (local_deficiency w x) (local_deficiency w y) with hm | hm <;> rw [hm] at h <;> omega

theorem valuation_bound_pred_valuation_properties_4.tag_negate {m : ℤ} {x : L} (hx : valuation_bound_pred_valuation_properties_4 w m x) : valuation_bound_pred_valuation_properties_4 w m (-x) := by
  unfold valuation_bound_pred_valuation_properties_4 at hx ⊢
  rwa [neg_eq_zero, valuation_neg_valuation_properties_4]

theorem valuation_bound_pred_valuation_properties_4.sub_2 {m : ℤ} {x y : L} (hx : valuation_bound_pred_valuation_properties_4 w m x) (hy : valuation_bound_pred_valuation_properties_4 w m y) :
    valuation_bound_pred_valuation_properties_4 w m (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.tag_negate

theorem valuation_bound_pred_valuation_properties_4.mul {m n : ℤ} {x y : L} (hx : valuation_bound_pred_valuation_properties_4 w m x) (hy : valuation_bound_pred_valuation_properties_4 w n y) :
    valuation_bound_pred_valuation_properties_4 w (m + n) (x * y) := by
  by_cases hx0 : x = 0
  · simp [valuation_bound_pred_valuation_properties_4, hx0]
  by_cases hy0 : y = 0
  · simp [valuation_bound_pred_valuation_properties_4, hy0]
  have h1 := hx.resolve_left hx0
  have h2 := hy.resolve_left hy0
  right
  rw [order_mul_additive_valuation_height_bounds_5 w hx0 hy0]
  omega

theorem valuation_bound_pred_valuation_properties_4.valuation_bound_pred_unit_mul {m : ℤ} {c x : L} (hc : c ≠ 0 ∧ local_deficiency w c = 0)
    (hx : valuation_bound_pred_valuation_properties_4 w m x) : valuation_bound_pred_valuation_properties_4 w m (c * x) := by
  by_cases hx0 : x = 0
  · simp [valuation_bound_pred_valuation_properties_4, hx0]
  right
  rw [order_mul_additive_valuation_height_bounds_5 w hc.1 hx0, hc.2]
  have := hx.resolve_left hx0
  omega

theorem valuation_two_three_pow_unit (h2 : local_deficiency w (2 : L) = 0) (h3 : local_deficiency w (3 : L) = 0) {c : L} (i j : ℕ)
    (hc : c = 2 ^ i * 3 ^ j) : c ≠ 0 ∧ local_deficiency w c = 0 := by
  subst hc
  refine ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ three_ne_zero), ?_⟩
  rw [order_mul_additive_valuation_height_bounds_5 w (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ three_ne_zero),
    order_pow_homogeneous_valuation_height_bounds_5 w two_ne_zero, order_pow_homogeneous_valuation_height_bounds_5 w three_ne_zero, h2, h3]
  simp

theorem valuation_unit_inv {c : L} (hc : c ≠ 0 ∧ local_deficiency w c = 0) : c⁻¹ ≠ 0 ∧ local_deficiency w c⁻¹ = 0 :=
  ⟨inv_ne_zero hc.1, by rw [valuation_of_inverse_valuation_height_bounds_5 w hc.1, hc.2, neg_zero]⟩

end l_function_analytic

section heights_valuations_kahler

theorem weierstrass_cubic_transform {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) (x : K) :
    weierstrass_cubic_polynomial W x = 4 * (x + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (x + W.b₂ / 12) - W.c₆ / 216 := by
  rw [weierstrass_cubic_polynomial, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

theorem same_x_implies_equal_or_negation {K : Type} [Field K] {W : WeierstrassCurve K} {P Q : W.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact absurd rfl hQ
  apply Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h ⊢
  rw [h]

theorem x_sum_identity_for_distinct_points {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    {P Q : W.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hx : P.xRep 0 ≠ Q.xRep 0) :
    2 * (P.xRep 0 - Q.xRep 0) ^ 2 *
        ((P + Q).xRep 0 + (P - Q).xRep 0 + 2 * P.xRep 0 + 2 * Q.xRep 0 + W.b₂ / 2) =
      weierstrass_cubic_polynomial W (P.xRep 0) + weierstrass_cubic_polynomial W (Q.xRep 0) := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact absurd rfl hQ
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx ⊢
  rw [sub_eq_add_neg (Affine.Point.some x₁ y₁ h₁), Affine.Point.neg_some,
    Affine.Point.add_of_X_ne hx, Affine.Point.add_of_X_ne hx]
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, Affine.addX, Affine.slope_of_X_ne hx,
    Affine.negY, weierstrass_cubic_polynomial, b₂, b₄, b₆]
  have e₁ := (Affine.equation_iff _ _).1 h₁.1
  have e₂ := (Affine.equation_iff _ _).1 h₂.1
  have hD : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
  have hl : (y₁ - y₂) / (x₁ - x₂) * (x₁ - x₂) = y₁ - y₂ := div_mul_cancel₀ _ hD
  have hl' : (y₁ - (-y₂ - W.a₁ * x₂ - W.a₃)) / (x₁ - x₂) * (x₁ - x₂) =
      y₁ - (-y₂ - W.a₁ * x₂ - W.a₃) := div_mul_cancel₀ _ hD
  linear_combination 4 * e₁ + 4 * e₂ +
    (2 * ((y₁ - y₂) / (x₁ - x₂) * (x₁ - x₂) + (y₁ - y₂)) + 2 * W.a₁ * (x₁ - x₂)) * hl +
    (2 * ((y₁ - (-y₂ - W.a₁ * x₂ - W.a₃)) / (x₁ - x₂) * (x₁ - x₂) +
      (y₁ - (-y₂ - W.a₁ * x₂ - W.a₃))) + 2 * W.a₁ * (x₁ - x₂)) * hl'

variable {L : Type} [Field L] [NumberField L]

theorem galois_invariant_point_has_rational_x {W : WeierstrassCurve L} {T : weierstrass_points_algebraic_closure W}
    (hT : ∀ σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L, galois_action_on_weierstrass_points W σ T = T) :
    ∃ x : L, T.xRep 0 = algebraMap L (AlgebraicClosure L) x := by
  rcases T with _ | ⟨X, Y, h⟩
  · exact ⟨1, by rw [map_one]; rfl⟩
  have hfix : ∀ σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L, σ X = X := by
    intro σ
    have h' := hT σ
    simp only [galois_action_on_weierstrass_points, Affine.Point.map_some, Affine.Point.some.injEq,
      AlgEquiv.coe_toAlgHom] at h'
    exact h'.1
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed X).2 hfix
  exact ⟨x, by simp [hx]⟩

theorem division_polynomial_commutes_with_base_change (W : WeierstrassCurve L) (x : L) :
    weierstrass_cubic_polynomial (W.baseChange (AlgebraicClosure L)) (algebraMap L _ x) =
      algebraMap L _ (weierstrass_cubic_polynomial W x) := by
  simp [weierstrass_cubic_polynomial, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
    WeierstrassCurve.map_b₆, map_ofNat]

end heights_valuations_kahler

section Cubic

variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}

theorem valuation_of_two_three_p_is_zero {p : ℕ} (hp0 : (p : L) ≠ 0) (hw : w.valuation L (6 * p : L) = 1) :
    local_deficiency w (2 : L) = 0 ∧ local_deficiency w (3 : L) = 0 ∧ local_deficiency w (p : L) = 0 := by
  have h_not_in_ideal_2 : local_deficiency w (6 * p : L) = 0 := by
    unfold local_deficiency
    rw [hw]
    simp
  have shift_two := order_nat_cast_nonneg (L := L) w 2
  have degree_triple := order_nat_cast_nonneg (L := L) w 3
  have p_is_nonunit := order_nat_cast_nonneg (L := L) w p
  simp only [Nat.cast_ofNat] at shift_two degree_triple
  rw [show (6 * p : L) = 2 * 3 * p by ring,
    order_mul_additive_valuation_height_bounds_5 w (mul_ne_zero two_ne_zero three_ne_zero) hp0, order_mul_additive_valuation_height_bounds_5 w two_ne_zero three_ne_zero]
    at h_not_in_ideal_2
  omega

theorem valuation_of_tripling_x (h2 : local_deficiency w (2 : L) = 0) (h3 : local_deficiency w (3 : L) = 0) {c₄ ξ : L} {b : ℤ}
    (h4 : valuation_bound_pred_valuation_properties_4 w (2 * b) c₄) (hξ : valuation_bound_pred_valuation_properties_4 w b ξ) :
    valuation_bound_pred_valuation_properties_4 w (3 * b) (4 * ξ ^ 3 - c₄ / 12 * ξ) := by
  have u4 := valuation_two_three_pow_unit h2 h3 (c := 4) 2 0 (by norm_num)
  have h_unpair_pair := valuation_unit_inv (valuation_two_three_pow_unit h2 h3 (c := 12) 2 1 (by norm_num))
  rw [show 4 * ξ ^ 3 - c₄ / 12 * ξ = 4 * (ξ * ξ * ξ) - 12⁻¹ * (c₄ * ξ) by ring]
  exact (valuation_bound_pred_valuation_properties_4.valuation_bound_pred_unit_mul u4 (((hξ.mul hξ).mul hξ).mono (by omega))).sub_2
    (valuation_bound_pred_valuation_properties_4.valuation_bound_pred_unit_mul h_unpair_pair ((h4.mul hξ).mono (by omega)))

theorem valuation_bound_for_tripling_expression (h2 : local_deficiency w (2 : L) = 0) (h3 : local_deficiency w (3 : L) = 0) {c₄ c₆ ξ : L} {b : ℤ}
    (hb : ¬ (3 : ℤ) ∣ b) (reduction_coordinate_height_dichotomy : c₆ ≠ 0) (h_last_component_5 : local_deficiency w c₆ = b) (h4 : valuation_bound_pred_valuation_properties_4 w (2 * b) c₄) :
    4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216 ≠ 0 ∧ local_deficiency w (4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216) ≤ b ∧
      (local_deficiency w (4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216) = b → valuation_bound_pred_valuation_properties_4 w b ξ) := by
  have wronskian_transcendence := valuation_unit_inv (valuation_two_three_pow_unit h2 h3 (c := 216) 3 3 (by norm_num))
  have hc : -216⁻¹ * c₆ ≠ 0 ∧ local_deficiency w (-216⁻¹ * c₆) = b :=
    ⟨mul_ne_zero (neg_ne_zero.2 wronskian_transcendence.1) reduction_coordinate_height_dichotomy, by
      rw [order_mul_additive_valuation_height_bounds_5 w (neg_ne_zero.2 wronskian_transcendence.1) reduction_coordinate_height_dichotomy, valuation_neg_valuation_properties_4, wronskian_transcendence.2, h_last_component_5, zero_add]⟩
  by_cases hξ : valuation_bound_pred_valuation_properties_4 w b ξ
  · have ht := valuation_of_tripling_x h2 h3 h4 hξ
    rw [show 4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216 = -216⁻¹ * c₆ + (4 * ξ ^ 3 - c₄ / 12 * ξ) by ring]
    obtain ⟨kernel_nonzero, heq⟩ := valuation_add_eq_min_strict w hc.1 (ht.imp_right fun h => by rw [hc.2]; omega)
    exact ⟨kernel_nonzero, by rw [heq, hc.2], fun _ => hξ⟩
  · have xi_ne_zero : ξ ≠ 0 := fun h => hξ (Or.inl h)
    have ht : ¬ b < 3 * local_deficiency w ξ := fun h => hξ (Or.inr h)
    have ht' : 3 * local_deficiency w ξ < b := by
      rcases lt_or_eq_of_le (not_lt.1 ht) with h | h
      · exact h
      · exact absurd ⟨local_deficiency w ξ, h.symm⟩ hb
    have neg_varpi_le_xi : valuation_bound_pred_valuation_properties_4 w (3 * local_deficiency w ξ - 1) ξ := Or.inr (by omega)
    have u4 := valuation_two_three_pow_unit h2 h3 (c := 4) 2 0 (by norm_num)
    have h_unpair_pair := valuation_unit_inv (valuation_two_three_pow_unit h2 h3 (c := 12) 2 1 (by norm_num))
    have hx : 4 * ξ ^ 3 ≠ 0 ∧ local_deficiency w (4 * ξ ^ 3) = 3 * local_deficiency w ξ :=
      ⟨mul_ne_zero u4.1 (pow_ne_zero _ xi_ne_zero), by
        rw [order_mul_additive_valuation_height_bounds_5 w u4.1 (pow_ne_zero _ xi_ne_zero), u4.2, order_pow_homogeneous_valuation_height_bounds_5 w xi_ne_zero]
        push_cast
        ring⟩
    have hc' : valuation_bound_pred_valuation_properties_4 w (9 * local_deficiency w ξ) (-216⁻¹ * c₆) := Or.inr (by rw [hc.2]; omega)
    have hr : valuation_bound_pred_valuation_properties_4 w (9 * local_deficiency w ξ) (12⁻¹ * -(c₄ * ξ) + -216⁻¹ * c₆) :=
      ((valuation_bound_pred_valuation_properties_4.valuation_bound_pred_unit_mul h_unpair_pair (h4.mul neg_varpi_le_xi).tag_negate).mono (by omega)).add hc'
    rw [show 4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216 = 4 * ξ ^ 3 + (12⁻¹ * -(c₄ * ξ) + -216⁻¹ * c₆) by
      ring]
    obtain ⟨kernel_nonzero, heq⟩ := valuation_add_eq_min_strict w hx.1 (hr.imp_right fun h => by rw [hx.2]; omega)
    exact ⟨kernel_nonzero, by rw [heq, hx.2]; omega, fun h => by rw [heq, hx.2] at h; omega⟩

theorem valuation_relations_for_nonsingular_curve (h2 : local_deficiency w (2 : L) = 0) (h3 : local_deficiency w (3 : L) = 0) {W : WeierstrassCurve L}
    (hΔ : W.Δ ≠ 0) (hj : 0 ≤ local_deficiency w (j_invariant_variant W)) (term_ispfaj : ¬ (3 : ℤ) ∣ local_deficiency w W.Δ) :
    W.c₆ ≠ 0 ∧ local_deficiency w W.Δ = 2 * local_deficiency w W.c₆ ∧ valuation_bound_pred_valuation_properties_4 w (2 * local_deficiency w W.c₆) W.c₄ := by
  have h_c_sq_bound : W.c₄ = 0 ∨ (W.c₄ ≠ 0 ∧ local_deficiency w W.Δ < 3 * local_deficiency w W.c₄) := by
    by_cases h : W.c₄ = 0
    · exact Or.inl h
    right
    refine ⟨h, ?_⟩
    have hj' := hj
    unfold j_invariant_variant at hj'
    rw [div_eq_mul_inv, order_mul_additive_valuation_height_bounds_5 w (pow_ne_zero _ h) (inv_ne_zero hΔ), order_pow_homogeneous_valuation_height_bounds_5 w h,
      valuation_of_inverse_valuation_height_bounds_5 w hΔ] at hj'
    push_cast at hj'
    rcases lt_or_eq_of_le (show local_deficiency w W.Δ ≤ 3 * local_deficiency w W.c₄ by omega) with h' | h'
    · exact h'
    · exact absurd ⟨_, h'⟩ term_ispfaj
  have h_valuation_two_three := valuation_two_three_pow_unit h2 h3 (c := 1728) 6 3 (by norm_num)
  have hx : -1728 * W.Δ ≠ 0 ∧ local_deficiency w (-1728 * W.Δ) = local_deficiency w W.Δ :=
    ⟨mul_ne_zero (neg_ne_zero.2 h_valuation_two_three.1) hΔ, by
      rw [order_mul_additive_valuation_height_bounds_5 w (neg_ne_zero.2 h_valuation_two_three.1) hΔ, valuation_neg_valuation_properties_4, h_valuation_two_three.2, zero_add]⟩
  have hrel : W.c₆ ^ 2 = -1728 * W.Δ + W.c₄ ^ 3 := by linear_combination W.c_relation
  have hy : W.c₄ ^ 3 = 0 ∨ local_deficiency w (-1728 * W.Δ) < local_deficiency w (W.c₄ ^ 3) := by
    rcases h_c_sq_bound with h | ⟨h0, h⟩
    · left
      rw [h]
      ring
    · right
      rw [hx.2, order_pow_homogeneous_valuation_height_bounds_5 w h0]
      push_cast
      exact h
  obtain ⟨kernel_nonzero, heq⟩ := valuation_add_eq_min_strict w hx.1 hy
  rw [← hrel] at kernel_nonzero heq
  have reduction_coordinate_height_dichotomy : W.c₆ ≠ 0 := fun h => kernel_nonzero (by rw [h]; ring)
  rw [order_pow_homogeneous_valuation_height_bounds_5 w reduction_coordinate_height_dichotomy, hx.2] at heq
  push_cast at heq
  refine ⟨reduction_coordinate_height_dichotomy, by omega, ?_⟩
  rcases h_c_sq_bound with h | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem valuation_of_product_over_discriminant_power {s : Finset ℕ} (f : ℕ → L) (hf : ∀ k ∈ s, f k ≠ 0) {Δ : L} (hΔ : Δ ≠ 0) {b : ℤ}
    (hd : local_deficiency w Δ = 2 * b) :
    (∏ k ∈ s, f k) ^ 2 / Δ ^ s.card ≠ 0 ∧
      local_deficiency w ((∏ k ∈ s, f k) ^ 2 / Δ ^ s.card) = ∑ k ∈ s, 2 * (local_deficiency w (f k) - b) := by
  have hP : ∏ k ∈ s, f k ≠ 0 := Finset.prod_ne_zero_iff.2 hf
  refine ⟨div_ne_zero (pow_ne_zero _ hP) (pow_ne_zero _ hΔ), ?_⟩
  rw [div_eq_mul_inv, order_mul_additive_valuation_height_bounds_5 w (pow_ne_zero _ hP) (inv_ne_zero (pow_ne_zero _ hΔ)),
    valuation_of_inverse_valuation_height_bounds_5 w (pow_ne_zero _ hΔ), order_pow_homogeneous_valuation_height_bounds_5 w hP, order_pow_homogeneous_valuation_height_bounds_5 w hΔ, valuation_prod_valuation_properties_4 w s f hf, hd]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring

end Cubic

end valuation_properties_2

open valuation_properties_2 in
theorem discriminant_divisibility_conjecture : valuation_properties_2 := by
  intro hT _ L _ _ W p hΔ hp p_ge_five hfix w hw hj
  by_contra term_ispfaj
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : L) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  obtain ⟨h2, h3, h_submodule_pow_le⟩ := valuation_of_two_three_p_is_zero hp0 hw
  obtain ⟨reduction_coordinate_height_dichotomy, hd, h4⟩ := valuation_relations_for_nonsingular_curve h2 h3 hΔ hj term_ispfaj
  set b := local_deficiency w W.c₆ with h_last_component_5
  have hb : ¬ (3 : ℤ) ∣ b := by omega
  have shifted_poly_eq : ∀ x : L, weierstrass_cubic_polynomial W x ≠ 0 ∧ local_deficiency w (weierstrass_cubic_polynomial W x) ≤ b ∧
      (local_deficiency w (weierstrass_cubic_polynomial W x) = b → valuation_bound_pred_valuation_properties_4 w b (x + W.b₂ / 12)) := fun x => by
    rw [weierstrass_cubic_transform]
    exact valuation_bound_for_tripling_expression h2 h3 hb reduction_coordinate_height_dichotomy h_last_component_5.symm h4
  obtain ⟨e, he, H_product_rule⟩ := hT L W p hΔ (by omega)
  have hte : ∀ v, p • e v = 0 := fun v => by
    rw [← map_nsmul]
    convert e.map_zero
    ext i
    simp
  have h_g_d_c : ∀ {T : weierstrass_points_algebraic_closure W}, p • T = 0 → ∀ k : ℕ, p • (k • T) = 0 := fun hT k => by
    rw [smul_comm, hT, smul_zero]
  have hdesc : ∀ T : weierstrass_points_algebraic_closure W, p • T = 0 →
      ∃ x : L, T.xRep 0 = algebraMap L (AlgebraicClosure L) x :=
    fun T hT => galois_invariant_point_has_rational_x fun σ => hfix T σ hT
  choose! shifted_weierstrass_p_weierstrass_curve_parametrization hxL using hdesc
  obtain ⟨r, hr⟩ : ∃ r : weierstrass_points_algebraic_closure W → L, ∀ T, r T =
      (∏ k ∈ Finset.Ico 1 p, weierstrass_cubic_polynomial W (shifted_weierstrass_p_weierstrass_curve_parametrization (k • T))) ^ 2 / W.Δ ^ (Finset.Ico 1 p).card :=
    ⟨_, fun _ => rfl⟩
  have h_ratio_in_oval : ∀ T : weierstrass_points_algebraic_closure W, p • T = 0 →
      division_polynomial_product (W.baseChange (AlgebraicClosure L)) p T = algebraMap L _ (r T) := by
    intro T hT
    have delta_ne_zero_5 : (W.baseChange (AlgebraicClosure L)).Δ = algebraMap L _ W.Δ := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    have h_goal :
        ∏ k ∈ Finset.Ico 1 p, weierstrass_cubic_polynomial (W.baseChange (AlgebraicClosure L)) ((k • T).xRep 0) =
        algebraMap L _ (∏ k ∈ Finset.Ico 1 p, weierstrass_cubic_polynomial W (shifted_weierstrass_p_weierstrass_curve_parametrization (k • T))) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun k _ => by rw [hxL _ (h_g_d_c hT k), division_polynomial_commutes_with_base_change]
    rw [division_polynomial_product, h_goal, delta_ne_zero_5, hr, Nat.card_Ico, map_div₀, map_pow, map_pow]
  have log_height_rational_bound : ∀ T : weierstrass_points_algebraic_closure W, r T ≠ 0 ∧
      local_deficiency w (r T) = ∑ k ∈ Finset.Ico 1 p, 2 * (local_deficiency w (weierstrass_cubic_polynomial W (shifted_weierstrass_p_weierstrass_curve_parametrization (k • T))) - b) := by
    intro T
    rw [hr]
    exact valuation_of_product_over_discriminant_power (fun k => weierstrass_cubic_polynomial W (shifted_weierstrass_p_weierstrass_curve_parametrization (k • T))) (fun k _ => (shifted_poly_eq _).1) hΔ hd
  have hL :
      (p : L) ^ (12 * (p - 1)) * ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), r (e v) = 1 := by
    apply (algebraMap L (AlgebraicClosure L)).injective
    rw [map_one, ← H_product_rule, map_mul, map_pow, map_natCast, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun v _ => (h_ratio_in_oval _ (hte v)).symm
  have hsum := congrArg (local_deficiency w) hL
  rw [order_mul_additive_valuation_height_bounds_5 w (pow_ne_zero _ hp0) (Finset.prod_ne_zero_iff.2 fun v _ => (log_height_rational_bound _).1),
    order_pow_homogeneous_valuation_height_bounds_5 w hp0, h_submodule_pow_le, valuation_prod_valuation_properties_4 w _ _ (fun v _ => (log_height_rational_bound _).1), valuation_of_one_valuation_torsion_galois,
    Finset.sum_congr rfl fun v _ => (log_height_rational_bound (e v)).2] at hsum
  simp only [mul_zero, zero_add] at hsum
  have hnp : ∀ T : weierstrass_points_algebraic_closure W, ∀ k ∈ Finset.Ico 1 p,
      2 * (local_deficiency w (weierstrass_cubic_polynomial W (shifted_weierstrass_p_weierstrass_curve_parametrization (k • T))) - b) ≤ 0 := fun T k _ => by
    have := (shifted_poly_eq (shifted_weierstrass_p_weierstrass_curve_parametrization (k • T))).2.1
    omega
  have house_zero_eq_zero_house_function_and_theta_polynomials := (Finset.sum_eq_zero_iff_of_nonpos fun v _ => Finset.sum_nonpos (hnp (e v))).1 hsum
  have h_det_norm_lower_bound : ∀ T : weierstrass_points_algebraic_closure W, p • T = 0 → T ≠ 0 → valuation_bound_pred_valuation_properties_4 w b (shifted_weierstrass_p_weierstrass_curve_parametrization T + W.b₂ / 12) := by
    intro T hT valuation_subring_integral_2
    obtain ⟨v, rfl⟩ := he.2 T hT
    have boolean_component_weight : v ∈ Finset.univ.erase 0 :=
      Finset.mem_erase.2 ⟨fun h => valuation_subring_integral_2 (by rw [h, map_zero]), Finset.mem_univ _⟩
    have h1 := (Finset.sum_eq_zero_iff_of_nonpos (hnp (e v))).1 (house_zero_eq_zero_house_function_and_theta_polynomials v boolean_component_weight) 1
      (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
    rw [one_smul] at h1
    exact (shifted_poly_eq _).2.2 (by omega)
  have hv₀ : (fun _ => 1 : Fin 2 → ZMod p) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  obtain ⟨P, hPe⟩ : ∃ P, P = e (fun _ => 1) := ⟨_, rfl⟩
  have hP0 : P ≠ 0 := fun h => hv₀ (he.1 (hPe ▸ h.trans e.map_zero.symm))
  have h_bound_33 : p • P = 0 := hPe ▸ hte _
  have add_order_eq_n : addOrderOf P = p := addOrderOf_eq_prime h_bound_33 hP0
  have hk : ∀ k : ℕ, k • P = 0 → p ∣ k := fun k hk => add_order_eq_n ▸ addOrderOf_dvd_of_nsmul_eq_zero hk
  have two_p_ne_zero : 2 • P ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by norm_num) (hk 2 h)
    omega
  have h_l_apply : 3 • P ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by norm_num) (hk 3 h)
    omega
  have hX : P.xRep 0 ≠ (2 • P).xRep 0 := by
    intro h
    rcases same_x_implies_equal_or_negation hP0 two_p_ne_zero h with h' | h'
    · exact hP0 (left_eq_add.1 (h'.trans (two_nsmul P)))
    · apply h_l_apply
      rw [show 3 • P = P + 2 • P by abel]
      nth_rewrite 1 [h']
      exact neg_add_cancel _
  have fiber_product_construction := x_sum_identity_for_distinct_points (W.baseChange (AlgebraicClosure L)) hP0 two_p_ne_zero hX
  have hb₂ : (W.baseChange (AlgebraicClosure L)).b₂ = algebraMap L _ W.b₂ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
  rw [show P + 2 • P = 3 • P by abel, show P - 2 • P = -P by abel, Affine.Point.xRep_neg,
    hxL P h_bound_33, hxL _ (h_g_d_c h_bound_33 2), hxL _ (h_g_d_c h_bound_33 3), division_polynomial_commutes_with_base_change, division_polynomial_commutes_with_base_change,
    hb₂] at fiber_product_construction
  have h_fiber_congr : 2 * (shifted_weierstrass_p_weierstrass_curve_parametrization P - shifted_weierstrass_p_weierstrass_curve_parametrization (2 • P)) ^ 2 *
      (shifted_weierstrass_p_weierstrass_curve_parametrization (3 • P) + shifted_weierstrass_p_weierstrass_curve_parametrization P + 2 * shifted_weierstrass_p_weierstrass_curve_parametrization P + 2 * shifted_weierstrass_p_weierstrass_curve_parametrization (2 • P) + W.b₂ / 2) =
        weierstrass_cubic_polynomial W (shifted_weierstrass_p_weierstrass_curve_parametrization P) + weierstrass_cubic_polynomial W (shifted_weierstrass_p_weierstrass_curve_parametrization (2 • P)) := by
    apply (algebraMap L (AlgebraicClosure L)).injective
    simpa [map_ofNat] using fiber_product_construction
  have exponential_size_bound := h_det_norm_lower_bound P h_bound_33 hP0
  have product_le_exponential := h_det_norm_lower_bound _ (h_g_d_c h_bound_33 2) two_p_ne_zero
  have card_le_two_pow_threshold := h_det_norm_lower_bound _ (h_g_d_c h_bound_33 3) h_l_apply
  have primrec_snd_unpair := valuation_two_three_pow_unit h2 h3 (c := 2) 1 0 (by norm_num)
  have witt_vector_generator_root_height_bounds_3_2 := valuation_two_three_pow_unit h2 h3 (c := 3) 0 1 (by norm_num)
  have h_transcendence_inv := valuation_unit_inv (valuation_two_three_pow_unit h2 h3 (c := 108) 2 3 (by norm_num))
  have hleft := valuation_bound_pred_valuation_properties_4.valuation_bound_pred_unit_mul primrec_snd_unpair ((((exponential_size_bound.sub_2 product_le_exponential).mul (exponential_size_bound.sub_2 product_le_exponential)).mul
    ((card_le_two_pow_threshold.add (valuation_bound_pred_valuation_properties_4.valuation_bound_pred_unit_mul witt_vector_generator_root_height_bounds_3_2 exponential_size_bound)).add (valuation_bound_pred_valuation_properties_4.valuation_bound_pred_unit_mul primrec_snd_unpair product_le_exponential))).mono
      (show 3 * b ≤ b + b + b by omega))
  have hc : -108⁻¹ * W.c₆ ≠ 0 ∧ local_deficiency w (-108⁻¹ * W.c₆) = b :=
    ⟨mul_ne_zero (neg_ne_zero.2 h_transcendence_inv.1) reduction_coordinate_height_dichotomy, by
      rw [order_mul_additive_valuation_height_bounds_5 w (neg_ne_zero.2 h_transcendence_inv.1) reduction_coordinate_height_dichotomy, valuation_neg_valuation_properties_4, h_transcendence_inv.2, zero_add]⟩
  have h_rel_sup_le := (valuation_of_tripling_x h2 h3 h4 exponential_size_bound).add (valuation_of_tripling_x h2 h3 h4 product_le_exponential)
  obtain ⟨kernel_nonzero, heq⟩ := valuation_add_eq_min_strict w hc.1 (h_rel_sup_le.imp_right fun h => by rw [hc.2]; omega)
  rw [show 2 * ((shifted_weierstrass_p_weierstrass_curve_parametrization P + W.b₂ / 12 - (shifted_weierstrass_p_weierstrass_curve_parametrization (2 • P) + W.b₂ / 12)) *
      (shifted_weierstrass_p_weierstrass_curve_parametrization P + W.b₂ / 12 - (shifted_weierstrass_p_weierstrass_curve_parametrization (2 • P) + W.b₂ / 12)) *
      (shifted_weierstrass_p_weierstrass_curve_parametrization (3 • P) + W.b₂ / 12 + 3 * (shifted_weierstrass_p_weierstrass_curve_parametrization P + W.b₂ / 12) + 2 * (shifted_weierstrass_p_weierstrass_curve_parametrization (2 • P) + W.b₂ / 12))) =
      -108⁻¹ * W.c₆ + ((4 * (shifted_weierstrass_p_weierstrass_curve_parametrization P + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (shifted_weierstrass_p_weierstrass_curve_parametrization P + W.b₂ / 12)) +
        (4 * (shifted_weierstrass_p_weierstrass_curve_parametrization (2 • P) + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (shifted_weierstrass_p_weierstrass_curve_parametrization (2 • P) + W.b₂ / 12))) by
    rw [weierstrass_cubic_transform, weierstrass_cubic_transform] at h_fiber_congr
    linear_combination h_fiber_congr] at hleft
  rcases hleft with h | h
  · exact kernel_nonzero h
  · rw [heq, hc.2] at h
    omega

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
