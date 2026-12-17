module
public import Proofs.abc_conjecture_fermat
import Proofs.log_height_nat_bound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module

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

private lemma order_1728_bounded : 0 ≤ local_deficiency v (1728 : F) ∧ local_deficiency v (1728 : F) ≤ 6 * local_deficiency v (6 : F) := by
  have h_exp_lower_bound := order_nat_cast_nonneg v 27 (by norm_num)
  have h_1728_ne_zero := order_nat_cast_nonneg v 1728 (by norm_num)
  have h : (1728 : F) * 27 = 6 ^ 6 := by norm_num
  have h' := congrArg (local_deficiency v) h
  rw [order_mul_additive_valuation_height_bounds_5 v (by norm_num) (by norm_num), order_pow_homogeneous_valuation_height_bounds_5] at h'
  push_cast at h_exp_lower_bound h_1728_ne_zero h'
  constructor <;> omega

private lemma exists_tate_curve_reduced (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    ∃ n : ℕ, ∃ W', minimal_model_at_v_valuation_height_bounds_5 v W W' ∧ ¬ valuation_le_exp_neg_n v W'.Δ (n + 1) := by
  obtain ⟨ϖ, hϖ⟩ := v.valuation_exists_uniformizer F
  have h_varpi_ne_zero : ϖ ≠ 0 := by
    intro h
    rw [h, map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm
  have deficiency_eq_one : local_deficiency v ϖ = 1 := by simp [local_deficiency, hϖ]
  set N : ℕ := (local_deficiency v W.a₁).natAbs + (local_deficiency v W.a₂).natAbs + (local_deficiency v W.a₃).natAbs +
    (local_deficiency v W.a₄).natAbs + (local_deficiency v W.a₆).natAbs
  have hc : ϖ ^ N ≠ 0 := pow_ne_zero _ h_varpi_ne_zero
  have key : ∀ (k : ℕ) (y : F), 1 ≤ k → -(N : ℤ) ≤ local_deficiency v y → valuation_le_exp_neg_n v ((ϖ ^ N) ^ k * y) 0 := by
    intro k y hk hy
    by_cases hy0 : y = 0
    · simp [valuation_le_exp_neg_n, hy0]
    rw [order_le_iff_divisibility v (mul_ne_zero (pow_ne_zero _ hc) hy0), order_mul_additive_valuation_height_bounds_5 v (pow_ne_zero _ hc) hy0,
      order_pow_homogeneous_valuation_height_bounds_5, order_pow_homogeneous_valuation_height_bounds_5, deficiency_eq_one]
    have : (N : ℤ) ≤ (k : ℤ) * ((N : ℤ) * 1) := by nlinarith
    push_cast
    omega
  let C : WeierstrassCurve.VariableChange F := ⟨(Units.mk0 _ hc)⁻¹, 0, 0, 0⟩
  have h_unit_cofactor : ((C.u⁻¹ : Fˣ) : F) = ϖ ^ N := by simp [C]
  refine ⟨(local_deficiency v (C • W).Δ).toNat, C • W, ⟨⟨C, rfl⟩, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [WeierstrassCurve.variableChange_a₁, h_unit_cofactor, C] using key 1 W.a₁ le_rfl (by omega)
    · simpa [WeierstrassCurve.variableChange_a₂, h_unit_cofactor, C] using key 2 W.a₂ (by norm_num) (by omega)
    · simpa [WeierstrassCurve.variableChange_a₃, h_unit_cofactor, C] using key 3 W.a₃ (by norm_num) (by omega)
    · simpa [WeierstrassCurve.variableChange_a₄, h_unit_cofactor, C] using key 4 W.a₄ (by norm_num) (by omega)
    · simpa [WeierstrassCurve.variableChange_a₆, h_unit_cofactor, C] using key 6 W.a₆ (by norm_num) (by omega)
  · have delta_ne_zero_4 : (C • W).Δ ≠ 0 := by
      rw [WeierstrassCurve.variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
    rw [order_le_iff_divisibility v delta_ne_zero_4]
    omega

private lemma tate_curve_order_formulas {W W' : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (c6_ne_zero : W.c₆ ≠ 0) (hW' : minimal_model_at_v_valuation_height_bounds_5 v W W') (exists_orthogonal_nilpotent_element : ¬ valuation_le_exp_neg_n v W'.Δ (reduction_level v W + 1)) :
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
  exact ⟨by omega, by omega⟩

private lemma local_height_nonnegativity {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (c6_ne_zero : W.c₆ ≠ 0) : 0 ≤ local_height_bound_valuation_height_bounds_5 v W := by
  obtain ⟨W₀, h_min_model, exists_orthogonal_nilpotent_element⟩ : ∃ W', minimal_model_at_v_valuation_height_bounds_5 v W W' ∧ ¬ valuation_le_exp_neg_n v W'.Δ (reduction_level v W + 1) :=
    Nat.sInf_mem (exists_tate_curve_reduced v W hΔ)
  obtain ⟨ha0, corollary_Q⟩ := tate_curve_order_formulas v hΔ hc₄ c6_ne_zero h_min_model exists_orthogonal_nilpotent_element
  obtain ⟨relative_measure_of_cell_submodule, -⟩ := order_1728_bounded v
  unfold local_height_bound_valuation_height_bounds_5
  omega

private lemma j_invariant_formulas_valuation_height_bounds_5 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) :
    j_invariant_variant W / 1728 = W.c₄ ^ 3 * W.Δ⁻¹ * (1728 : F)⁻¹ ∧
      j_invariant_variant W / 1728 - 1 = W.c₆ ^ 2 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
  have h_1728_ne_zero : (1728 : F) ≠ 0 := by norm_num
  refine ⟨by rw [j_invariant_variant]; ring, ?_⟩
  rw [j_invariant_variant]
  field_simp
  linear_combination -W.c_relation

private lemma j_invariant_not_zero_or_one_valuation_height_bounds_5_2 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (c6_ne_zero : W.c₆ ≠ 0) : j_invariant_variant W / 1728 ≠ 0 ∧ j_invariant_variant W / 1728 - 1 ≠ 0 := by
  have h_1728_ne_zero : (1728 : F) ≠ 0 := by norm_num
  obtain ⟨hx, hx1⟩ := j_invariant_formulas_valuation_height_bounds_5 hΔ
  refine ⟨?_, ?_⟩
  · rw [hx]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h_1728_ne_zero)
  · rw [hx1]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ c6_ne_zero) (inv_ne_zero hΔ)) (inv_ne_zero h_1728_ne_zero)

private lemma valuation_of_j_terms {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (c6_ne_zero : W.c₆ ≠ 0) :
    local_deficiency v (j_invariant_variant W / 1728) = 3 * local_deficiency v W.c₄ - local_deficiency v W.Δ - local_deficiency v (1728 : F) ∧
      local_deficiency v (j_invariant_variant W / 1728 - 1) = 2 * local_deficiency v W.c₆ - local_deficiency v W.Δ - local_deficiency v (1728 : F) := by
  have h_1728_ne_zero : (1728 : F) ≠ 0 := by norm_num
  obtain ⟨hx, hx1⟩ := j_invariant_formulas_valuation_height_bounds_5 hΔ
  refine ⟨?_, ?_⟩
  · rw [hx, order_mul_additive_valuation_height_bounds_5 v (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h_1728_ne_zero),
      order_mul_additive_valuation_height_bounds_5 v (pow_ne_zero _ hc₄) (inv_ne_zero hΔ), order_pow_homogeneous_valuation_height_bounds_5, valuation_of_inverse_valuation_height_bounds_5, valuation_of_inverse_valuation_height_bounds_5]
    push_cast
    ring
  · rw [hx1, order_mul_additive_valuation_height_bounds_5 v (mul_ne_zero (pow_ne_zero _ c6_ne_zero) (inv_ne_zero hΔ)) (inv_ne_zero h_1728_ne_zero),
      order_mul_additive_valuation_height_bounds_5 v (pow_ne_zero _ c6_ne_zero) (inv_ne_zero hΔ), order_pow_homogeneous_valuation_height_bounds_5, valuation_of_inverse_valuation_height_bounds_5, valuation_of_inverse_valuation_height_bounds_5]
    push_cast
    ring

private lemma reduction_mod_p_conditions {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (c6_ne_zero : W.c₆ ≠ 0)
    (boolean_component_weight : ∀ x ∈ [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.c₄, W.c₆, W.Δ, (6 : F)], x ≠ 0 → local_deficiency v x = 0) :
    reduction_level v W = 0 ∧ kodaira_type_indicator v W = 0 ∧ adjusted_c4_valuation v W = 0 ∧ adjusted_c6_valuation v W = 0 ∧
      local_height_bound_valuation_height_bounds_5 v W = 0 ∧ local_deficiency v (6 : F) = 0 ∧ v.valuation F (j_invariant_variant W / 1728) = 1 ∧
      v.valuation F (j_invariant_variant W / 1728 - 1) = 1 := by
  have hint : ∀ x ∈ [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.c₄, W.c₆, W.Δ, (6 : F)], valuation_le_exp_neg_n v x 0 :=
    fun x hx => valuation_lower_bound_implies_divisibility v 0 fun h0 => by rw [boolean_component_weight x hx h0]; simp
  have hW : minimal_model_at_v_valuation_height_bounds_5 v W W :=
    ⟨⟨1, (one_smul _ _).symm⟩, hint _ (by simp), hint _ (by simp), hint _ (by simp),
      hint _ (by simp), hint _ (by simp)⟩
  have h_order_nonneg_2 := boolean_component_weight _ (by simp) hΔ
  have term_fxbnct := boolean_component_weight _ (by simp) hc₄
  have h_order_nonneg := boolean_component_weight _ (by simp) c6_ne_zero
  have no_divides_two_pow := boolean_component_weight _ (by simp) (by norm_num : (6 : F) ≠ 0)
  have exists_orthogonal_nilpotent_element : reduction_level v W = 0 := by
    refine Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨W, hW, ?_⟩)
    rw [order_le_iff_divisibility v hΔ, h_order_nonneg_2]
    norm_num
  obtain ⟨relative_measure_of_cell_submodule, height_plus_one_le_two_pow_bit⟩ := order_1728_bounded v
  have hs : normalized_valuation_delta v W = 0 := by simp [normalized_valuation_delta, h_order_nonneg_2, exists_orthogonal_nilpotent_element]
  obtain ⟨hx0, height_bounds_5⟩ := j_invariant_not_zero_or_one_valuation_height_bounds_5_2 hΔ hc₄ c6_ne_zero
  obtain ⟨j_invariant_formula, h_invariant_formula⟩ := valuation_of_j_terms v hΔ hc₄ c6_ne_zero
  refine ⟨exists_orthogonal_nilpotent_element, by simp [kodaira_type_indicator, exists_orthogonal_nilpotent_element], by simp [adjusted_c4_valuation, term_fxbnct, hs],
    by simp [adjusted_c6_valuation, h_order_nonneg, hs], ?_, no_divides_two_pow, ?_, ?_⟩
  · simp only [local_height_bound_valuation_height_bounds_5, adjusted_c4_valuation, adjusted_c6_valuation, term_fxbnct, h_order_nonneg, hs, exists_orthogonal_nilpotent_element]
    omega
  · rw [valuation_one_iff_order_zero v hx0, j_invariant_formula]
    omega
  · rw [valuation_one_iff_order_zero v height_bounds_5, h_invariant_formula]
    omega

end Local

section Sums

variable {F : Type} [Field F] [NumberField F]

private lemma unzero_toAdd_eq_log_valuation_height_bounds_5_2 {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  cases x with
  | zero => exact absurd rfl hx
  | coe a => rfl

private lemma log_norm_finite_place_embedding_valuation_height_bounds_5_3 (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    log ‖FinitePlace.embedding v x‖ = -((local_deficiency v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) := by
  have boolean_component_weight : v.valuation F x ≠ 0 := (v.valuation F).ne_zero_iff.mpr hx
  rw [FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ boolean_component_weight, NNReal.coe_zpow,
    Real.log_zpow, unzero_toAdd_eq_log_valuation_height_bounds_5_2 boolean_component_weight, local_deficiency]
  push_cast
  ring

private lemma product_norm_finite_place_embedding {x : F} (hx : x ≠ 0) :
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) => ‖FinitePlace.embedding v x‖).Finite ∧
      ∏ᶠ v : HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v x‖ =
        |(Algebra.norm ℚ x : ℝ)|⁻¹ := by
  have key : (fun v : HeightOneSpectrum (𝓞 F) => ‖FinitePlace.embedding v x‖) =
      (fun w : FinitePlace F => w x) ∘ FinitePlace.equivHeightOneSpectrum.symm := by
    funext v
    exact (FinitePlace.equivHeightOneSpectrum_symm_apply v x).symm
  refine ⟨?_, ?_⟩
  · rw [key, Function.mulSupport_comp_eq_preimage]
    exact (FinitePlace.hasFiniteMulSupport hx).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn
  · have h := finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun w : FinitePlace F => w x)
    rw [FinitePlace.prod_eq_inv_abs_norm hx] at h
    push_cast at h
    rw [← h]
    exact congrArg (fun f => ∏ᶠ v, f v) key

private lemma sum_formula_valuation_finite_places {x : F} (hx : x ≠ 0) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
        (local_deficiency v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)).Finite ∧
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), (local_deficiency v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) =
        log |(Algebra.norm ℚ x : ℝ)| := by
  obtain ⟨hfin, H_product_rule⟩ := product_norm_finite_place_embedding hx
  have h_sum_elim_eq_2 : (fun v : HeightOneSpectrum (𝓞 F) =>
      (local_deficiency v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) =
      fun v => -log ‖FinitePlace.embedding v x‖ := by
    funext v
    rw [log_norm_finite_place_embedding_valuation_height_bounds_5_3 v hx, neg_neg]
  rw [h_sum_elim_eq_2]
  refine ⟨hfin.subset fun v boolean_component_weight => ?_, ?_⟩
  · intro h1
    apply boolean_component_weight
    simp [show ‖FinitePlace.embedding v x‖ = 1 from h1]
  · rw [finsum_neg_distrib,
      ← Real.log_finprod fun v => norm_pos_iff.mpr ((map_ne_zero _).mpr hx), H_product_rule, Real.log_inv,
      neg_neg]

private lemma sum_formula_rational_integer (n : ℕ) (hn : n ≠ 0) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
        (local_deficiency v (n : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)).Finite ∧
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), (local_deficiency v (n : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) =
        finrank ℚ F * log n := by
  have hx : (n : F) ≠ 0 := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := sum_formula_valuation_finite_places hx
  refine ⟨h1, ?_⟩
  rw [h2]
  have hN : Algebra.norm ℚ (n : F) = (n : ℚ) ^ finrank ℚ F := by
    rw [← map_natCast (algebraMap ℚ F), Algebra.norm_algebraMap]
  rw [hN]
  push_cast
  rw [abs_pow, abs_of_nonneg (Nat.cast_nonneg _), Real.log_pow]

private lemma finite_support_of_valuation (x : F) :
    {v : HeightOneSpectrum (𝓞 F) | x ≠ 0 ∧ local_deficiency v x ≠ 0}.Finite := by
  by_cases hx : x = 0
  · simp [hx]
  · refine (sum_formula_valuation_finite_places hx).1.subset fun v boolean_component_weight => ?_
    simp only [Function.mem_support]
    exact mul_ne_zero (by exact_mod_cast boolean_component_weight.2)
      (Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)).ne'

private lemma finite_support_of_list_valuation (l : List F) :
    {v : HeightOneSpectrum (𝓞 F) | ∃ x ∈ l, x ≠ 0 ∧ local_deficiency v x ≠ 0}.Finite := by
  refine ((List.finite_toSet l).biUnion fun x _ => finite_support_of_valuation x).subset ?_
  rintro v ⟨x, hx, h⟩
  exact Set.mem_biUnion hx h

omit [NumberField F] in
private lemma finsum_eq_finset_sum_of_vanishing_outside {f : HeightOneSpectrum (𝓞 F) → ℝ}
    (S : Finset (HeightOneSpectrum (𝓞 F))) (h : ∀ v ∉ S, f v = 0) :
    ∑ᶠ v, f v = ∑ v ∈ S, f v :=
  finsum_eq_sum_of_support_subset f fun v boolean_component_weight => by
    by_contra hS
    exact boolean_component_weight (h v hS)

open scoped Classical in
private lemma naive_height_times_degree_formula (x : F) :
    normalized_varying_places_height x * finrank ℚ F = ∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [normalized_varying_places_height, div_mul_cancel₀ _ hd]
  congr 1
  funext v
  exact finsum_eq_if

private lemma log_height_neg_one_bound : normalized_varying_places_height (-1 : F) ≤ log 2 := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hfin, hsum⟩ := sum_formula_rational_integer (F := F) 2 (by norm_num)
  simp only [Nat.cast_ofNat] at hfin hsum
  have h2 : (2 : F) ≠ 0 := by norm_num
  have existence_special_eigenvector : ∀ v : HeightOneSpectrum (𝓞 F),
      (if v.valuation F (-1 : F) ≠ 1 ∨ v.valuation F (-1 - 1 : F) ≠ 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≤
        (local_deficiency v (2 : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ∧
      ((if v.valuation F (-1 : F) ≠ 1 ∨ v.valuation F (-1 - 1 : F) ≠ 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≠ 0 →
        (local_deficiency v (2 : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≠ 0) := by
    intro v
    have hL : 0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
      Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
    have three_le_two_pow_I1 := order_nat_cast_nonneg v 2 (by norm_num)
    simp only [Nat.cast_ofNat] at three_le_two_pow_I1
    have hm : (-1 - 1 : F) = -2 := by norm_num
    have hiff : (v.valuation F (-1 : F) ≠ 1 ∨ v.valuation F (-1 - 1 : F) ≠ 1) ↔
        local_deficiency v (2 : F) ≠ 0 := by
      rw [hm, Valuation.map_neg, Valuation.map_neg, map_one]
      simp only [ne_eq, not_true_eq_false, false_or, valuation_one_iff_order_zero v h2]
    simp only [hiff]
    split_ifs with hc
    · have : (1 : ℝ) ≤ local_deficiency v (2 : F) := by exact_mod_cast (by omega : (1 : ℤ) ≤ _)
      exact ⟨by nlinarith, fun _ => mul_ne_zero (by positivity) hL.ne'⟩
    · exact ⟨mul_nonneg (by exact_mod_cast three_le_two_pow_I1) hL.le, fun h => absurd rfl h⟩
  have hle := finsum_le_finsum (hfin.subset fun v boolean_component_weight => (existence_special_eigenvector v).2 boolean_component_weight) hfin fun v => (existence_special_eigenvector v).1
  rw [hsum, ← naive_height_times_degree_formula] at hle
  rw [mul_comm (finrank ℚ F : ℝ)] at hle
  exact le_of_mul_le_mul_right hle hd

private lemma height_j_bound (h_local_bound_3 : local_bound_inequality) (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0) (c6_ne_zero : W.c₆ ≠ 0) :
    normalized_varying_places_height (j_invariant_variant W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (local_height_bound_valuation_height_bounds_5 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F ≤
      (∑ᶠ v : HeightOneSpectrum (𝓞 F), (adjusted_c4_valuation v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) /
          finrank ℚ F +
        (∑ᶠ v : HeightOneSpectrum (𝓞 F), (adjusted_c6_valuation v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) /
          finrank ℚ F +
        conductor_height_valuation_height_bounds_5 W + 4 * log 6 := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set S := (finite_support_of_list_valuation
    [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.c₄, W.c₆, W.Δ, (6 : F)]).toFinset with hS
  have hout : ∀ v ∉ S, ∀ x ∈ [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.c₄, W.c₆, W.Δ, (6 : F)],
      x ≠ 0 → local_deficiency v x = 0 := by
    intro v boolean_component_weight x hx h0
    rw [hS, Set.Finite.mem_toFinset] at boolean_component_weight
    by_contra h
    exact boolean_component_weight ⟨x, hx, h0, h⟩
  have z := fun v boolean_component_weight => reduction_mod_p_conditions v hΔ hc₄ c6_ne_zero (hout v boolean_component_weight)
  have nonzero_weight_existence_main_implication_chains_2 : ((6 : ℕ) : F) = 6 := by norm_num
  have e6_weight_finset := (sum_formula_rational_integer (F := F) 6 (by norm_num)).2
  rw [nonzero_weight_existence_main_implication_chains_2] at e6_weight_finset
  rw [finsum_eq_finset_sum_of_vanishing_outside S fun v boolean_component_weight => by simp [(z v boolean_component_weight).2.2.2.2.2.1]] at e6_weight_finset
  have sum_x_coords := naive_height_times_degree_formula (j_invariant_variant W / 1728)
  rw [finsum_eq_finset_sum_of_vanishing_outside S fun v boolean_component_weight => by simp [(z v boolean_component_weight).2.2.2.2.2.2]] at sum_x_coords
  rw [finsum_eq_finset_sum_of_vanishing_outside S fun v boolean_component_weight => by simp [(z v boolean_component_weight).2.2.2.2.1],
    finsum_eq_finset_sum_of_vanishing_outside S fun v boolean_component_weight => by simp [(z v boolean_component_weight).2.2.1],
    finsum_eq_finset_sum_of_vanishing_outside S fun v boolean_component_weight => by simp [(z v boolean_component_weight).2.2.2.1], conductor_height_valuation_height_bounds_5,
    finsum_eq_finset_sum_of_vanishing_outside S fun v boolean_component_weight => by simp [(z v boolean_component_weight).2.1]]
  have existence_special_eigenvector : ∀ v ∈ S,
      (if v.valuation F (j_invariant_variant W / 1728) ≠ 1 ∨ v.valuation F (j_invariant_variant W / 1728 - 1) ≠ 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) +
        (local_height_bound_valuation_height_bounds_5 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤
      (adjusted_c4_valuation v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) +
        (adjusted_c6_valuation v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) +
        (kodaira_type_indicator v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) +
        4 * ((local_deficiency v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) := by
    intro v _
    have hL : 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) := Real.log_natCast_nonneg _
    have h := h_local_bound_3 F v W hΔ hc₄ c6_ne_zero
    split_ifs at h ⊢ with hc
    · have h' : (local_height_bound_valuation_height_bounds_5 v W : ℝ) + 1 ≤
          adjusted_c4_valuation v W + adjusted_c6_valuation v W + (kodaira_type_indicator v W : ℝ) + 4 * local_deficiency v (6 : F) := by
        exact_mod_cast h
      nlinarith
    · have h' : (local_height_bound_valuation_height_bounds_5 v W : ℝ) + 0 ≤
          adjusted_c4_valuation v W + adjusted_c6_valuation v W + (kodaira_type_indicator v W : ℝ) + 4 * local_deficiency v (6 : F) := by
        exact_mod_cast h
      nlinarith
  have hsum := Finset.sum_le_sum existence_special_eigenvector
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← sum_x_coords, e6_weight_finset] at hsum
  refine le_of_mul_le_mul_right ?_ hd
  simp only [add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

private lemma local_term_nonneg_valuation_height_bounds_5 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (c6_ne_zero : W.c₆ ≠ 0) :
    0 ≤ (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (local_height_bound_valuation_height_bounds_5 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F :=
  div_nonneg (finsum_nonneg fun v => mul_nonneg (by exact_mod_cast local_height_nonnegativity v hΔ hc₄ c6_ne_zero)
    (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)

end Sums

section measure_minkowski_constructions

variable {F : Type} [Field F] [NumberField F]

private lemma height_1728_le_log_1728 : ht (1728 : F) ≤ log 1728 := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := bounded_height_framework.V.height_bound_assembly.logHeight1_nat_le F 1728 (by norm_num)
  push_cast at h
  rw [ht, div_le_iff₀ hd]
  linarith

private lemma height_j_div_1728_lower_bound (W : WeierstrassCurve F) :
    ht (j_invariant_variant W) - log 1728 ≤ ht (j_invariant_variant W / 1728) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hj : j_invariant_variant W = j_invariant_variant W / 1728 * 1728 := (div_mul_cancel₀ _ (by norm_num)).symm
  have h := Height.logHeight₁_mul_le (j_invariant_variant W / 1728) (1728 : F)
  rw [← hj] at h
  have h_1728_ne_zero := height_1728_le_log_1728 (F := F)
  simp only [ht] at h_1728_ne_zero ⊢
  rw [div_le_iff₀ hd] at h_1728_ne_zero
  rw [sub_le_iff_le_add, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

end measure_minkowski_constructions

private lemma log2_plus_8log6_le_16 : log 2 + 8 * log 6 ≤ 16 := by
  have h : log 2 + 8 * log 6 = log (2 * 6 ^ 8) := by
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  rw [h, Real.log_le_iff_le_exp (by norm_num)]
  have he : (2.7 : ℝ) ≤ exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hp : (2.7 : ℝ) ^ 16 ≤ exp 1 ^ 16 := pow_le_pow_left₀ (by norm_num) he 16
  rw [← Real.exp_nat_mul] at hp
  norm_num at hp ⊢
  linarith

theorem main_constant_bound_derivation : constant_bound_derivation := by
  intro d ε C hε h_frac_lt_five h_extra_32 h_local_bound_3 h_bound_31 h_intro_14 F _ _ hd W hΔ
  have hT : 0 ≤ conductor_height_valuation_height_bounds_5 W :=
    div_nonneg (finsum_nonneg fun v => mul_nonneg (Nat.cast_nonneg _)
      (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  have h_log_bound_28 := log2_plus_8log6_le_16
  have linear_le_tower : 0 < log 2 := Real.log_pos one_lt_two
  have h_log_two : log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  have h_log_six_nonneg_2 : 0 ≤ log 6 := Real.log_nonneg (by norm_num)
  have one_plus_eps_pos : (0 : ℝ) ≤ 1 + ε := by linarith
  have epsilon_bound : (0 : ℝ) ≤ (1 - 5 * ε) / 6 := by linarith
  have hC : 0 ≤ (1 + ε) * (log 2 + log |(discr F : ℝ)| / d) + C := by
    have h := h_extra_32 F hd (-1) (by norm_num) (by norm_num)
    rw [show ht (-1 : F) = 0 by simp [ht, Height.logHeight₁_neg, Height.logHeight₁_one]] at h
    have hn := log_height_neg_one_bound (F := F)
    nlinarith [mul_le_mul_of_nonneg_left hn one_plus_eps_pos]
  by_cases homogeneous_submodule_as_span : W.c₄ = 0 ∨ W.c₆ = 0
  · have hS := h_intro_14 F W hΔ homogeneous_submodule_as_span
    have hj : ht (j_invariant_variant W) - log 1728 ≤ 0 := by
      rcases homogeneous_submodule_as_span with h4 | reduction_coordinate_height_dichotomy
      · have : j_invariant_variant W = 0 := by simp [j_invariant_variant, h4]
        rw [this, ht, Height.logHeight₁_zero, zero_div]
        linarith [Real.log_nonneg   (by norm_num : (1 : ℝ) ≤ 1728)]
      · have : j_invariant_variant W = 1728 := by
          rw [j_invariant_variant, div_eq_iff hΔ]
          linear_combination -W.c_relation + (W.c₆ + 0) * reduction_coordinate_height_dichotomy + 0 * reduction_coordinate_height_dichotomy
        rw [this]
        linarith [height_1728_le_log_1728 (F := F)]
    have hmax : max (naive_height W) (ht (j_invariant_variant W) - log 1728) ≤ 5 * conductor_height_valuation_height_bounds_5 W + 12 * log 6 :=
      max_le hS (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hmax epsilon_bound
    nlinarith [mul_nonneg hε.le hT, mul_nonneg hε.le h_log_six_nonneg_2, mul_nonneg hε.le linear_le_tower.le]
  · obtain ⟨hc₄, c6_ne_zero⟩ := not_or.mp homogeneous_submodule_as_span
    obtain ⟨hx0, height_bounds_5⟩ := j_invariant_not_zero_or_one_valuation_height_bounds_5_2 hΔ hc₄ c6_ne_zero
    have hA := h_extra_32 F hd (j_invariant_variant W / 1728) hx0 (sub_ne_zero.mp height_bounds_5)
    obtain ⟨jac_det_field, hZ2, h_last_result⟩ := h_bound_31 F W hΔ hc₄ c6_ne_zero
    have hS := height_j_bound h_local_bound_3 W hΔ hc₄ c6_ne_zero
    have hG := local_term_nonneg_valuation_height_bounds_5 W hΔ hc₄ c6_ne_zero
    have hj := height_j_div_1728_lower_bound W
    set G := (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (local_height_bound_valuation_height_bounds_5 v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F
    set A := (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (adjusted_c4_valuation v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F
    set B := (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (adjusted_c6_valuation v W : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F
    set H := ht (j_invariant_variant W / 1728) + G
    have h1 : H ≤ (1 + ε) * (A + B + conductor_height_valuation_height_bounds_5 W + 4 * log 6 + log |(discr F : ℝ)| / d) + C := by
      nlinarith [mul_nonneg hε.le hG, mul_le_mul_of_nonneg_left hS one_plus_eps_pos]
    have hAB : A + B ≤ 5 * H / 6 + log 2 / 2 := by linarith
    have h2 : (1 - 5 * ε) / 6 * H ≤
        (1 + ε) * (conductor_height_valuation_height_bounds_5 W + log 2 / 2 + 4 * log 6 + log |(discr F : ℝ)| / d) + C := by
      nlinarith [mul_le_mul_of_nonneg_left hAB one_plus_eps_pos]
    have hmax : max (naive_height W) (ht (j_invariant_variant W) - log 1728) ≤ H := max_le jac_det_field (by linarith)
    have hk : log 2 / 2 + 4 * log 6 ≤ 8 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hmax epsilon_bound, mul_le_mul_of_nonneg_left hk one_plus_eps_pos]

end valuation_height_bounds_4
