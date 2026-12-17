module
public import Proofs.abc_conjecture_fermat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

public section

namespace valuation_height_bounds_4

open IsDedekindDomain NumberField

section Local

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma valuation_as_exp_of_negative_order {x : F} (hx : x ≠ 0) :
    v.valuation F x = WithZero.exp (-local_deficiency v x) := by
  rw [local_deficiency, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]

private lemma order_le_iff_divisibility {x : F} (hx : x ≠ 0) (n : ℕ) : valuation_le_exp_neg_n v x n ↔ (n : ℤ) ≤ local_deficiency v x := by
  rw [valuation_le_exp_neg_n, valuation_as_exp_of_negative_order v hx, WithZero.exp_le_exp, neg_le_neg_iff]

private lemma order_mul_additive_valuation_height_bounds_5 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    local_deficiency v (x * y) = local_deficiency v x + local_deficiency v y := by
  simp only [local_deficiency, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma order_pow_homogeneous_valuation_height_bounds_5 (x : F) (k : ℕ) : local_deficiency v (x ^ k) = k * local_deficiency v x := by
  simp only [local_deficiency, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma valuation_of_inverse_valuation_height_bounds_5 (x : F) : local_deficiency v x⁻¹ = -local_deficiency v x := by
  simp only [local_deficiency, map_inv₀, WithZero.log_inv]

private lemma valuation_one_iff_order_zero {x : F} (hx : x ≠ 0) :
    v.valuation F x = 1 ↔ local_deficiency v x = 0 := by
  rw [valuation_as_exp_of_negative_order v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

private lemma valuation_lower_bound_implies_divisibility {x : F} (n : ℕ) (h : x ≠ 0 → (n : ℤ) ≤ local_deficiency v x) : valuation_le_exp_neg_n v x n := by
  by_cases hx : x = 0
  · simp [valuation_le_exp_neg_n, hx]
  · exact (order_le_iff_divisibility v hx n).2 (h hx)

private lemma order_nonneg_on_integral_elements {x : F} (hx : x ≠ 0) (h : valuation_le_exp_neg_n v x 0) : 0 ≤ local_deficiency v x := by
  simpa using (order_le_iff_divisibility v hx 0).1 h

private lemma order_nat_cast_nonneg (k : ℕ) (hk : (k : F) ≠ 0) : 0 ≤ local_deficiency v (k : F) := by
  refine order_nonneg_on_integral_elements v hk ?_
  have h := v.valuation_le_one (K := F) (k : 𝓞 F)
  simpa [valuation_le_exp_neg_n] using h

private lemma order_zero_iff_integral_element (x : F) : valuation_le_exp_neg_n v x 0 ↔ x ∈ (v.valuation F).integer := by
  simp [valuation_le_exp_neg_n, Valuation.mem_integer_iff]

private lemma weierstrass_coefficients_integral {W : WeierstrassCurve F} (h : minimal_at_v v W) :
    valuation_le_exp_neg_n v W.c₄ 0 ∧ valuation_le_exp_neg_n v W.c₆ 0 ∧ valuation_le_exp_neg_n v W.Δ 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  rw [order_zero_iff_integral_element] at h₁ h₂ h₃ h₄ h₆
  rw [order_zero_iff_integral_element, order_zero_iff_integral_element, order_zero_iff_integral_element]
  let W₀ : WeierstrassCurve (v.valuation F).integer := ⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, ⟨_, h₄⟩, ⟨_, h₆⟩⟩
  have hW : W₀.map (v.valuation F).integer.subtype = W := by
    ext <;> rfl
  rw [← hW, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, WeierstrassCurve.map_Δ]
  exact ⟨W₀.c₄.2, W₀.c₆.2, W₀.Δ.2⟩

private lemma order_1728_bounded :
    0 ≤ local_deficiency v (1728 : F) ∧ local_deficiency v (1728 : F) ≤ 6 * local_deficiency v (6 : F) := by
  have h_exp_lower_bound := order_nat_cast_nonneg v 27 (by norm_num)
  have h_1728_ne_zero := order_nat_cast_nonneg v 1728 (by norm_num)
  have h : (1728 : F) * 27 = 6 ^ 6 := by norm_num
  have h' := congrArg (local_deficiency v) h
  rw [order_mul_additive_valuation_height_bounds_5 v (by norm_num) (by norm_num), order_pow_homogeneous_valuation_height_bounds_5] at h'
  push_cast at h_exp_lower_bound h_1728_ne_zero h'
  constructor <;> omega

private lemma exists_tate_curve_reduced (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    ∃ n : ℕ, ∃ W', minimal_model_at_v_valuation_height_bounds_5 v W W' ∧ ¬ valuation_le_exp_neg_n v W'.Δ (n + 1) := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have pi_ne_zero_2 : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have h_level_bound_2 : local_deficiency v π = 1 := by simp [local_deficiency, hπ]
  set N : ℕ := (local_deficiency v W.a₁).natAbs + (local_deficiency v W.a₂).natAbs + (local_deficiency v W.a₃).natAbs +
    (local_deficiency v W.a₄).natAbs + (local_deficiency v W.a₆).natAbs with hN
  have hc : π ^ N ≠ 0 := pow_ne_zero _ pi_ne_zero_2
  have key : ∀ (k : ℕ) (y : F), 1 ≤ k → -(N : ℤ) ≤ local_deficiency v y → valuation_le_exp_neg_n v ((π ^ N) ^ k * y) 0 := by
    intro k y hk hy
    by_cases hy0 : y = 0
    · simp [valuation_le_exp_neg_n, hy0]
    rw [order_le_iff_divisibility v (mul_ne_zero (pow_ne_zero _ hc) hy0), order_mul_additive_valuation_height_bounds_5 v (pow_ne_zero _ hc) hy0,
      order_pow_homogeneous_valuation_height_bounds_5, order_pow_homogeneous_valuation_height_bounds_5, h_level_bound_2]
    have : (N : ℤ) ≤ (k : ℤ) * ((N : ℤ) * 1) := by nlinarith
    push_cast
    omega
  let C : WeierstrassCurve.VariableChange F := ⟨(Units.mk0 _ hc)⁻¹, 0, 0, 0⟩
  have h_unit_cofactor : ((C.u⁻¹ : Fˣ) : F) = π ^ N := by simp [C]
  refine ⟨(local_deficiency v (C • W).Δ).toNat, C • W, ⟨⟨C, rfl⟩, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := key 1 W.a₁ le_rfl (by omega)
      simpa [WeierstrassCurve.variableChange_a₁, h_unit_cofactor, C] using this
    · have := key 2 W.a₂ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₂, h_unit_cofactor, C] using this
    · have := key 3 W.a₃ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₃, h_unit_cofactor, C] using this
    · have := key 4 W.a₄ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₄, h_unit_cofactor, C] using this
    · have := key 6 W.a₆ (by norm_num) (by omega)
      simpa [WeierstrassCurve.variableChange_a₆, h_unit_cofactor, C] using this
  · have delta_ne_zero_4 : (C • W).Δ ≠ 0 := by
      rw [WeierstrassCurve.variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
    rw [order_le_iff_divisibility v delta_ne_zero_4]
    omega

private lemma tate_curve_order_formulas {W W' : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (c6_ne_zero : W.c₆ ≠ 0) (hW' : minimal_model_at_v_valuation_height_bounds_5 v W W') (exists_orthogonal_nilpotent_element : ¬ valuation_le_exp_neg_n v W'.Δ (reduction_level v W + 1)) :
    local_deficiency v W.Δ = reduction_level v W + 12 * normalized_valuation_delta v W ∧
      local_deficiency v W'.c₄ = adjusted_c4_valuation v W ∧ local_deficiency v W'.c₆ = adjusted_c6_valuation v W ∧
      0 ≤ adjusted_c4_valuation v W ∧ 0 ≤ adjusted_c6_valuation v W := by
  obtain ⟨⟨C, rfl⟩, hint⟩ := hW'
  have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have delta_ne_zero_4 : (C • W).Δ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have h_c4_ne_zero : (C • W).c₄ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_c₄]
    exact mul_ne_zero (pow_ne_zero _ hu) hc₄
  have coeff_ne_zero_x : (C • W).c₆ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_c₆]
    exact mul_ne_zero (pow_ne_zero _ hu) c6_ne_zero
  obtain ⟨i₄, i₆, integral_coeffs⟩ := weierstrass_coefficients_integral v hint
  have term_fxbnct := order_nonneg_on_integral_elements v h_c4_ne_zero i₄
  have h_order_nonneg := order_nonneg_on_integral_elements v coeff_ne_zero_x i₆
  have h_order_nonneg_2 := order_nonneg_on_integral_elements v delta_ne_zero_4 integral_coeffs
  have hle : local_deficiency v (C • W).Δ ≤ reduction_level v W := by
    rw [order_le_iff_divisibility v delta_ne_zero_4] at exists_orthogonal_nilpotent_element
    push_cast at exists_orthogonal_nilpotent_element
    omega
  have independent_on_Z : (reduction_level v W : ℤ) ≤ local_deficiency v (C • W).Δ := by
    have hmem : (local_deficiency v (C • W).Δ).toNat ∈
        {n : ℕ | ∃ W', minimal_model_at_v_valuation_height_bounds_5 v W W' ∧ ¬ valuation_le_exp_neg_n v W'.Δ (n + 1)} := by
      refine ⟨C • W, ⟨⟨C, rfl⟩, hint⟩, ?_⟩
      rw [order_le_iff_divisibility v delta_ne_zero_4]
      omega
    have := Nat.sInf_le hmem
    rw [← reduction_level] at this
    omega
  have h_deficiency_eq := congrArg (local_deficiency v) (WeierstrassCurve.variableChange_Δ W C)
  have e₄ := congrArg (local_deficiency v) (WeierstrassCurve.variableChange_c₄ W C)
  have e₆ := congrArg (local_deficiency v) (WeierstrassCurve.variableChange_c₆ W C)
  rw [order_mul_additive_valuation_height_bounds_5 v (pow_ne_zero _ hu) hΔ, order_pow_homogeneous_valuation_height_bounds_5] at h_deficiency_eq
  rw [order_mul_additive_valuation_height_bounds_5 v (pow_ne_zero _ hu) hc₄, order_pow_homogeneous_valuation_height_bounds_5] at e₄
  rw [order_mul_additive_valuation_height_bounds_5 v (pow_ne_zero _ hu) c6_ne_zero, order_pow_homogeneous_valuation_height_bounds_5] at e₆
  push_cast at h_deficiency_eq e₄ e₆
  have hs : normalized_valuation_delta v W = -local_deficiency v ((C.u : F))⁻¹ := by
    unfold normalized_valuation_delta
    omega
  simp only [adjusted_c4_valuation, adjusted_c6_valuation, hs]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

end Local

theorem divisibility_implies_local_bound_trivial : divisibility_implies_local_bound := by
  intro homogeneous_scaling_identity F _ _ v W hΔ hc₄ c6_ne_zero
  obtain ⟨W₀, h_min_model, exists_orthogonal_nilpotent_element⟩ : ∃ W', minimal_model_at_v_valuation_height_bounds_5 v W W' ∧ ¬ valuation_le_exp_neg_n v W'.Δ (reduction_level v W + 1) :=
    Nat.sInf_mem (exists_tate_curve_reduced v W hΔ)
  obtain ⟨hshift, ha, hb, ha0, corollary_Q⟩ := tate_curve_order_formulas v hΔ hc₄ c6_ne_zero h_min_model exists_orthogonal_nilpotent_element
  have reduction_coordinate_height_dichotomy : (6 : F) ≠ 0 := by norm_num
  have no_divides_two_pow : 0 ≤ local_deficiency v (6 : F) := by
    exact_mod_cast order_nat_cast_nonneg v 6 (by exact_mod_cast reduction_coordinate_height_dichotomy)
  obtain ⟨relative_measure_of_cell_submodule, height_plus_one_le_two_pow_bit⟩ := order_1728_bounded v
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ t : ℕ, 4 * (t : ℤ) ≤ adjusted_c4_valuation v W → 6 * (t : ℤ) ≤ adjusted_c6_valuation v W →
      (t : ℤ) ≤ local_deficiency v (6 : F) := by
    intro t h₄ h₆
    have := homogeneous_scaling_identity F v W W₀ hΔ h_min_model exists_orthogonal_nilpotent_element t (valuation_lower_bound_implies_divisibility v _ fun _ => by push_cast; omega)
      (valuation_lower_bound_implies_divisibility v _ fun _ => by push_cast; omega)
    exact (order_le_iff_divisibility v reduction_coordinate_height_dichotomy t).1 this
  have hf : (reduction_level v W = 0 ∧ kodaira_type_indicator v W = 0) ∨ (kodaira_type_indicator v W = 1 ∧ adjusted_c4_valuation v W = 0) ∨
      kodaira_type_indicator v W = 2 := by
    unfold kodaira_type_indicator
    split_ifs with h0 h1
    · exact Or.inl ⟨h0, rfl⟩
    · obtain ⟨W₁, hW₁, hm₁, hc⟩ := h1
      obtain ⟨-, ha₁, -, h_eval_ne_zero_7, -⟩ := tate_curve_order_formulas v hΔ hc₄ c6_ne_zero hW₁ hm₁
      have c4_ne_zero : W₁.c₄ ≠ 0 := fun h => by simp [h, valuation_le_exp_neg_n] at hc
      rw [order_le_iff_divisibility v c4_ne_zero] at hc
      push_cast at hc
      exact Or.inr (Or.inl ⟨rfl, by omega⟩)
    · exact Or.inr (Or.inr rfl)
  have h_1728_ne_zero : (1728 : F) ≠ 0 := by norm_num
  have hx : j_invariant_variant W / 1728 = W.c₄ ^ 3 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
    rw [j_invariant_variant]
    ring
  have hx1 : j_invariant_variant W / 1728 - 1 = W.c₆ ^ 2 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
    rw [j_invariant_variant]
    field_simp
    linear_combination -W.c_relation
  have coord_ne_zero : j_invariant_variant W / 1728 ≠ 0 := by
    rw [hx]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h_1728_ne_zero)
  have inr_inl_ne_zero_2 : j_invariant_variant W / 1728 - 1 ≠ 0 := by
    rw [hx1]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ c6_ne_zero) (inv_ne_zero hΔ)) (inv_ne_zero h_1728_ne_zero)
  have j_invariant_formula : local_deficiency v (j_invariant_variant W / 1728) = 3 * local_deficiency v W.c₄ - local_deficiency v W.Δ - local_deficiency v (1728 : F) := by
    rw [hx, order_mul_additive_valuation_height_bounds_5 v (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h_1728_ne_zero),
      order_mul_additive_valuation_height_bounds_5 v (pow_ne_zero _ hc₄) (inv_ne_zero hΔ), order_pow_homogeneous_valuation_height_bounds_5, valuation_of_inverse_valuation_height_bounds_5, valuation_of_inverse_valuation_height_bounds_5]
    push_cast
    ring
  have h_invariant_formula : local_deficiency v (j_invariant_variant W / 1728 - 1) =
      2 * local_deficiency v W.c₆ - local_deficiency v W.Δ - local_deficiency v (1728 : F) := by
    rw [hx1, order_mul_additive_valuation_height_bounds_5 v (mul_ne_zero (pow_ne_zero _ c6_ne_zero) (inv_ne_zero hΔ)) (inv_ne_zero h_1728_ne_zero),
      order_mul_additive_valuation_height_bounds_5 v (pow_ne_zero _ c6_ne_zero) (inv_ne_zero hΔ), order_pow_homogeneous_valuation_height_bounds_5, valuation_of_inverse_valuation_height_bounds_5, valuation_of_inverse_valuation_height_bounds_5]
    push_cast
    ring
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le
    (show 0 ≤ min (adjusted_c4_valuation v W / 4) (adjusted_c6_valuation v W / 6) by omega)
  have h_div_le_self_2 := eval2_homogeneous_scaling_compatible_embedding_lifting t (by omega) (by omega)
  unfold local_height_bound_valuation_height_bounds_5
  simp only [adjusted_c4_valuation, adjusted_c6_valuation] at ha0 corollary_Q ht hf ⊢
  split_ifs with h_nilpotent_3
  · rw [ne_eq, ne_eq, valuation_one_iff_order_zero v coord_ne_zero, valuation_one_iff_order_zero v inr_inl_ne_zero_2, j_invariant_formula,
      h_invariant_formula] at h_nilpotent_3
    omega
  · rw [not_or, not_not, not_not, valuation_one_iff_order_zero v coord_ne_zero, valuation_one_iff_order_zero v inr_inl_ne_zero_2, j_invariant_formula,
      h_invariant_formula] at h_nilpotent_3
    omega

end valuation_height_bounds_4
