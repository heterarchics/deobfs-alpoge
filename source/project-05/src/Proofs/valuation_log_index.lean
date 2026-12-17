module

public import Proofs.abc_conjecture_fermat
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.NumberTheory.NumberField.ProductFormula

public section

namespace valuation_height_bounds_4

open IsDedekindDomain NumberField Real Module WeierstrassCurve

section Local

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma valuation_as_exponential_valuation_height_bounds_5 {x : F} (hx : x ≠ 0) :
    v.valuation F x = WithZero.exp (-local_deficiency v x) := by
  rw [local_deficiency, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]

private lemma valuation_le_iff_exponent_ge {x : F} (hx : x ≠ 0) (n : ℕ) :
    valuation_le_exp_neg_n v x n ↔ (n : ℤ) ≤ local_deficiency v x := by
  rw [valuation_le_exp_neg_n, valuation_as_exponential_valuation_height_bounds_5 v hx, WithZero.exp_le_exp, neg_le_neg_iff]

private lemma exponent_mul_additive {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    local_deficiency v (x * y) = local_deficiency v x + local_deficiency v y := by
  simp only [local_deficiency, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma exponent_pow_nat_mul (x : F) (k : ℕ) : local_deficiency v (x ^ k) = k * local_deficiency v x := by
  simp only [local_deficiency, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma exponent_pow_int_mul (x : F) (k : ℤ) : local_deficiency v (x ^ k) = k * local_deficiency v x := by
  simp only [local_deficiency, map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

private lemma exponent_inv_negation (x : F) : local_deficiency v x⁻¹ = -local_deficiency v x := by
  simp only [local_deficiency, map_inv₀, WithZero.log_inv]

private lemma valuation_neg_valuation_height_bounds_5_3 (x : F) : local_deficiency v (-x) = local_deficiency v x := by
  simp only [local_deficiency, Valuation.map_neg]

private lemma order_nat_cast_nonneg (k : ℕ) (hk : (k : F) ≠ 0) : 0 ≤ local_deficiency v (k : F) := by
  have h : v.valuation F (k : F) ≤ 1 := by
    simpa using v.valuation_le_one (K := F) (k : 𝓞 F)
  rw [valuation_as_exponential_valuation_height_bounds_5 v hk, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  omega

private lemma valuation_six_nonneg : 0 ≤ local_deficiency v (6 : F) := by
  simpa using order_nat_cast_nonneg v 6 (by norm_num)

private lemma valuation_product_bound_valuation_height_bounds_5 (k m : ℕ) (h : (k : F) * m = 6 ^ 12) :
    local_deficiency v (k : F) ≤ 12 * local_deficiency v (6 : F) := by
  have reduction_coordinate_height_dichotomy : (6 : F) ^ 12 ≠ 0 := by norm_num
  rw [← h] at reduction_coordinate_height_dichotomy
  have hk : (k : F) ≠ 0 := left_ne_zero_of_mul reduction_coordinate_height_dichotomy
  have hm : (m : F) ≠ 0 := right_ne_zero_of_mul reduction_coordinate_height_dichotomy
  have e := congrArg (local_deficiency v) h
  rw [exponent_mul_additive v hk hm, exponent_pow_nat_mul] at e
  have := order_nat_cast_nonneg v m hm
  push_cast at e
  linarith

private lemma valuation_zero_iff_integral (x : F) : valuation_le_exp_neg_n v x 0 ↔ x ∈ (v.valuation F).integer := by
  simp [valuation_le_exp_neg_n, Valuation.mem_integer_iff]

private lemma c4_delta_integral_under_good_reduction {W : WeierstrassCurve F} (h : minimal_at_v v W) :
    valuation_le_exp_neg_n v W.c₄ 0 ∧ valuation_le_exp_neg_n v W.Δ 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  rw [valuation_zero_iff_integral] at h₁ h₂ h₃ h₄ h₆
  rw [valuation_zero_iff_integral, valuation_zero_iff_integral]
  let W₀ : WeierstrassCurve (v.valuation F).integer :=
    ⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, ⟨_, h₄⟩, ⟨_, h₆⟩⟩
  have hW : W₀.map (v.valuation F).integer.subtype = W := by
    ext <;> rfl
  rw [← hW, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  exact ⟨W₀.c₄.2, W₀.Δ.2⟩

private lemma valuation_delta_bound_via_isomorphism {W W' : WeierstrassCurve F} (hW' : minimal_model_at_v_valuation_height_bounds_5 v W W')
    (delta_ne_zero_4 : W'.Δ ≠ 0) (h0 : 0 ≤ local_deficiency v W'.Δ) : (reduction_level v W : ℤ) ≤ local_deficiency v W'.Δ := by
  have hmem : (local_deficiency v W'.Δ).toNat ∈
      {n : ℕ | ∃ W'', minimal_model_at_v_valuation_height_bounds_5 v W W'' ∧ ¬ valuation_le_exp_neg_n v W''.Δ (n + 1)} := by
    refine ⟨W', hW', ?_⟩
    rw [valuation_le_iff_exponent_ge v delta_ne_zero_4]
    omega
  have := Nat.sInf_le hmem
  rw [← reduction_level] at this
  omega

end Local


private lemma variable_change_trivial_coefficients {K : Type*} [Field K] (W : WeierstrassCurve K) (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {c : K} (hc : c ≠ 0) :
    let C : VariableChange K := ⟨(Units.mk0 c hc)⁻¹, 0, 0, 0⟩
    (C • W).a₁ = 0 ∧ (C • W).a₂ = 0 ∧ (C • W).a₃ = 0 ∧ (C • W).a₄ = c ^ 4 * W.a₄ ∧
      (C • W).a₆ = c ^ 6 * W.a₆ ∧ (C • W).Δ = c ^ 12 * W.Δ := by
  intro C
  simp [C, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, variableChange_Δ, h₁, h₂, h₃]

section Model

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma exists_isomorphic_with_bounded_delta (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hj : W.c₄ = 0 ∨ W.c₆ = 0) :
    ∃ W', minimal_model_at_v_valuation_height_bounds_5 v W W' ∧ W'.Δ ≠ 0 ∧ 0 ≤ local_deficiency v W'.Δ ∧
      local_deficiency v W'.Δ ≤ 10 + 12 * local_deficiency v (6 : F) := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  let _ : Invertible (3 : F) := invertibleOfNonzero three_ne_zero
  obtain ⟨C₀, hC₀⟩ := W.exists_variableChange_isShortNF
  obtain ⟨ϖ, hϖ⟩ := v.valuation_exists_uniformizer F
  have h_varpi_ne_zero : ϖ ≠ 0 := by
    intro h
    rw [h, map_zero] at hϖ
    exact WithZero.exp_ne_zero hϖ.symm
  have deficiency_eq_one : local_deficiency v ϖ = 1 := by simp [local_deficiency, hϖ]
  have h_u0_le_u : ((C₀.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have h_aeval_witt_jacobian : (C₀ • W).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ h_u0_le_u) hΔ
  have e₄ : (C₀ • W).c₄ = -48 * (C₀ • W).a₄ := c₄_of_isShortNF (W := C₀ • W)
  have e₆ : (C₀ • W).c₆ = -864 * (C₀ • W).a₆ := c₆_of_isShortNF (W := C₀ • W)
  have h_deficiency_eq : (C₀ • W).Δ = -16 * (4 * (C₀ • W).a₄ ^ 3 + 27 * (C₀ • W).a₆ ^ 2) :=
    Δ_of_isShortNF (W := C₀ • W)
  have f₄ : (C₀ • W).c₄ = ((C₀.u⁻¹ : Fˣ) : F) ^ 4 * W.c₄ := variableChange_c₄ W C₀
  have f₆ : (C₀ • W).c₆ = ((C₀.u⁻¹ : Fˣ) : F) ^ 6 * W.c₆ := variableChange_c₆ W C₀
  obtain ⟨h₁, h₂, h₃⟩ := hC₀
  have hc : ∀ m : ℤ, (ϖ ^ m)⁻¹ ≠ 0 := fun m => inv_ne_zero (zpow_ne_zero m h_varpi_ne_zero)
  have h_deficiency_inv : ∀ m : ℤ, local_deficiency v (ϖ ^ m)⁻¹ = -m := by
    intro m
    rw [exponent_inv_negation, exponent_pow_int_mul, deficiency_eq_one, mul_one]
  have height_bounds_all : ∀ m : ℤ, minimal_model_at_v_valuation_height_bounds_5 v W
      ((⟨(Units.mk0 _ (hc m))⁻¹, 0, 0, 0⟩ : VariableChange F) • C₀ • W) ↔
      minimal_at_v v ((⟨(Units.mk0 _ (hc m))⁻¹, 0, 0, 0⟩ : VariableChange F) • C₀ • W) := by
    intro m
    exact ⟨fun h => h.2, fun h => ⟨⟨_, (mul_smul _ _ _).symm⟩, h⟩⟩
  rcases hj with h4 | reduction_coordinate_height_dichotomy
  · have h_a4_zero : (C₀ • W).a₄ = 0 := by
      have : (-48 : F) * (C₀ • W).a₄ = 0 := by rw [← e₄, f₄, h4, mul_zero]
      simpa using this
    have a6_ne_zero_2 : (C₀ • W).a₆ ≠ 0 := by
      intro h
      apply h_aeval_witt_jacobian
      rw [h_deficiency_eq, h_a4_zero, h]
      ring
    set m : ℤ := local_deficiency v (C₀ • W).a₆ / 6
    obtain ⟨s₁, s₂, s₃, s₄, s₆, h_trivial_coeff⟩ := variable_change_trivial_coefficients (C₀ • W) h₁ h₂ h₃ (hc m)
    set W' := (⟨(Units.mk0 _ (hc m))⁻¹, 0, 0, 0⟩ : VariableChange F) • C₀ • W
    have a6_ne_zero : W'.a₆ ≠ 0 := by
      rw [s₆]
      exact mul_ne_zero (pow_ne_zero _ (hc m)) a6_ne_zero_2
    have no_divides_two_pow : local_deficiency v W'.a₆ = -6 * m + local_deficiency v (C₀ • W).a₆ := by
      rw [s₆, exponent_mul_additive v (pow_ne_zero _ (hc m)) a6_ne_zero_2, exponent_pow_nat_mul, h_deficiency_inv]
      push_cast
      ring
    have delta_eq_neg : W'.Δ = -(((432 : ℕ) : F) * W'.a₆ ^ 2) := by
      rw [h_trivial_coeff, s₆, h_deficiency_eq, h_a4_zero]
      push_cast
      ring
    have delta_ne_zero_4 : W'.Δ ≠ 0 := by
      rw [delta_eq_neg]
      exact neg_ne_zero.2 (mul_ne_zero (by norm_num) (pow_ne_zero _ a6_ne_zero))
    have h_order_nonneg_2 : local_deficiency v W'.Δ = local_deficiency v ((432 : ℕ) : F) + 2 * local_deficiency v W'.a₆ := by
      rw [delta_eq_neg, valuation_neg_valuation_height_bounds_5_3, exponent_mul_additive v (by norm_num) (pow_ne_zero _ a6_ne_zero),
        exponent_pow_nat_mul]
      push_cast
      ring
    have h_val_bound_4 := valuation_product_bound_valuation_height_bounds_5 v 432 5038848 (by norm_num)
    have order_nat_cast := order_nat_cast_nonneg v 432 (by norm_num)
    refine ⟨W', (height_bounds_all m).2 ⟨?_, ?_, ?_, ?_, ?_⟩, delta_ne_zero_4, by omega, by omega⟩
    · rw [s₁]; simp [valuation_le_exp_neg_n]
    · rw [s₂]; simp [valuation_le_exp_neg_n]
    · rw [s₃]; simp [valuation_le_exp_neg_n]
    · rw [s₄, h_a4_zero, mul_zero]; simp [valuation_le_exp_neg_n]
    · rw [valuation_le_iff_exponent_ge v a6_ne_zero]
      omega
  · have a6_ne_zero_2 : (C₀ • W).a₆ = 0 := by
      have : (-864 : F) * (C₀ • W).a₆ = 0 := by rw [← e₆, f₆, reduction_coordinate_height_dichotomy, mul_zero]
      simpa using this
    have h_a4_zero : (C₀ • W).a₄ ≠ 0 := by
      intro h
      apply h_aeval_witt_jacobian
      rw [h_deficiency_eq, a6_ne_zero_2, h]
      ring
    set m : ℤ := local_deficiency v (C₀ • W).a₄ / 4
    obtain ⟨s₁, s₂, s₃, s₄, s₆, h_trivial_coeff⟩ := variable_change_trivial_coefficients (C₀ • W) h₁ h₂ h₃ (hc m)
    set W' := (⟨(Units.mk0 _ (hc m))⁻¹, 0, 0, 0⟩ : VariableChange F) • C₀ • W
    have h_a4_ne_zero : W'.a₄ ≠ 0 := by
      rw [s₄]
      exact mul_ne_zero (pow_ne_zero _ (hc m)) h_a4_zero
    have K_Co_le : local_deficiency v W'.a₄ = -4 * m + local_deficiency v (C₀ • W).a₄ := by
      rw [s₄, exponent_mul_additive v (pow_ne_zero _ (hc m)) h_a4_zero, exponent_pow_nat_mul, h_deficiency_inv]
      push_cast
      ring
    have delta_eq_neg : W'.Δ = -(((64 : ℕ) : F) * W'.a₄ ^ 3) := by
      rw [h_trivial_coeff, s₄, h_deficiency_eq, a6_ne_zero_2]
      push_cast
      ring
    have delta_ne_zero_4 : W'.Δ ≠ 0 := by
      rw [delta_eq_neg]
      exact neg_ne_zero.2 (mul_ne_zero (by norm_num) (pow_ne_zero _ h_a4_ne_zero))
    have h_order_nonneg_2 : local_deficiency v W'.Δ = local_deficiency v ((64 : ℕ) : F) + 3 * local_deficiency v W'.a₄ := by
      rw [delta_eq_neg, valuation_neg_valuation_height_bounds_5_3, exponent_mul_additive v (by norm_num) (pow_ne_zero _ h_a4_ne_zero),
        exponent_pow_nat_mul]
      push_cast
      ring
    have valuation_height_bound := valuation_product_bound_valuation_height_bounds_5 v 64 34012224 (by norm_num)
    have nat_cast_nonneg := order_nat_cast_nonneg v 64 (by norm_num)
    refine ⟨W', (height_bounds_all m).2 ⟨?_, ?_, ?_, ?_, ?_⟩, delta_ne_zero_4, by omega, by omega⟩
    · rw [s₁]; simp [valuation_le_exp_neg_n]
    · rw [s₂]; simp [valuation_le_exp_neg_n]
    · rw [s₃]; simp [valuation_le_exp_neg_n]
    · rw [valuation_le_iff_exponent_ge v h_a4_ne_zero]
      omega
    · rw [s₆, a6_ne_zero_2, mul_zero]; simp [valuation_le_exp_neg_n]

end Model

section Conductor

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private lemma conductor_eq_two_under_hypothesis (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hj : W.c₄ = 0 ∨ W.c₆ = 0) (h0 : reduction_level v W ≠ 0) : kodaira_type_indicator v W = 2 := by
  unfold kodaira_type_indicator
  split_ifs with h1 h2
  · exact absurd h1 h0
  swap
  · rfl
  exfalso
  obtain ⟨W', ⟨⟨C, rfl⟩, hint⟩, -, hnc⟩ := h2
  have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  rcases hj with h4 | reduction_coordinate_height_dichotomy
  · apply hnc
    rw [variableChange_c₄, h4, mul_zero]
    simp [valuation_le_exp_neg_n]
  · have a6_ne_zero : (C • W).c₆ = 0 := by rw [variableChange_c₆, reduction_coordinate_height_dichotomy, mul_zero]
    have delta_ne_zero_4 : (C • W).Δ ≠ 0 := by
      rw [variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero     _ hu) hΔ
    have h_c4_ne_zero : (C • W).c₄ ≠ 0 := by
      intro h
      apply hnc
      rw [h]
      simp [valuation_le_exp_neg_n]
    obtain ⟨i₄, integral_coeffs⟩ := c4_delta_integral_under_good_reduction      v hint
    rw [valuation_le_iff_exponent_ge v h_c4_ne_zero] at            i₄ hnc
    rw [valuation_le_iff_exponent_ge v delta_ne_zero_4] at            integral_coeffs
    have rel : (1728 : F) * (C • W).Δ    = (C • W).c₄ ^ 3 := by
      rw [c_relation, a6_ne_zero]
      ring
    have e := congrArg (local_deficiency v) rel
    rw [exponent_mul_additive v (by norm_num)          delta_ne_zero_4, exponent_pow_nat_mul] at e
    have h_j_invariant : 0 ≤ local_deficiency v (1728 : F) := by
      simpa using order_nat_cast_nonneg                v 1728 (by norm_num)
    have hle := valuation_delta_bound_via_isomorphism v                ⟨⟨C, rfl⟩, hint⟩ delta_ne_zero_4 (by simpa using integral_coeffs)
    push_cast at i₄ hnc integral_coeffs e
    omega

private lemma conductor_valuation_bound (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hj : W.c₄ = 0 ∨ W.c₆ = 0) :
    (reduction_level v W : ℤ) ≤ 5 * kodaira_type_indicator v W + 12 * local_deficiency v (6 : F) := by
  have reduction_coordinate_height_dichotomy := valuation_six_nonneg v
  by_cases h0 : reduction_level v W = 0
  · rw [h0]
    push_cast
    omega
  · rw [conductor_eq_two_under_hypothesis v W hΔ hj h0]
    obtain ⟨W', hW', delta_ne_zero_4, hpos, hle⟩ := exists_isomorphic_with_bounded_delta v W hΔ hj
    have := valuation_delta_bound_via_isomorphism v hW' delta_ne_zero_4 hpos
    push_cast
    omega

end Conductor

section ProductFormula

variable {F : Type} [Field F] [NumberField F]

private lemma unzero_toAdd_eq_log_valuation_height_bounds_5_3 {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  cases x with
  | zero => exact absurd rfl hx
  | coe a => rfl

private lemma log_embedding_formula_valuation_height_bounds_5_2 (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    Real.log ‖FinitePlace.embedding v x‖ =
      -((local_deficiency v x : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) := by
  have boolean_component_weight : v.valuation F x ≠ 0 := (v.valuation F).ne_zero_iff.mpr hx
  rw [FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ boolean_component_weight, NNReal.coe_zpow,
    Real.log_zpow, unzero_toAdd_eq_log_valuation_height_bounds_5_3 boolean_component_weight, local_deficiency]
  push_cast
  ring

private lemma sum_valuation_six_times_log_norm :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F), (local_deficiency v (6 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * Real.log 6 := by
  have reduction_coordinate_height_dichotomy : (6 : F) ≠ 0 := by norm_num
  have h_sum_elim_eq_2 : (fun v : HeightOneSpectrum (𝓞 F) =>
      (local_deficiency v (6 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) =
      fun v => -Real.log ‖FinitePlace.embedding v (6 : F)‖ := by
    funext v
    rw [log_embedding_formula_valuation_height_bounds_5_2 v reduction_coordinate_height_dichotomy, neg_neg]
  have H_product_rule : ∏ᶠ v : HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v (6 : F)‖ =
      |(Algebra.norm ℚ (6 : F) : ℝ)|⁻¹ := by
    have h := finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun w : FinitePlace F => w (6 : F))
    rw [FinitePlace.prod_eq_inv_abs_norm reduction_coordinate_height_dichotomy] at h
    push_cast at h
    rw [← h]
    exact finprod_congr fun v => FinitePlace.equivHeightOneSpectrum_symm_apply v (6 : F)
  have hnorm : Algebra.norm ℚ (6 : F) = 6 ^ finrank ℚ F := by
    rw [show (6 : F) = algebraMap ℚ F 6 by simp, Algebra.norm_algebraMap]
  rw [h_sum_elim_eq_2, finsum_neg_distrib, ← Real.log_finprod fun v =>
    norm_pos_iff.mpr ((map_ne_zero _).mpr reduction_coordinate_height_dichotomy), H_product_rule, hnorm, Real.log_inv, neg_neg]
  push_cast
  rw [abs_of_pos (by positivity), Real.log_pow]

end ProductFormula

theorem degenerate_curve_height_bound_instance : degenerate_curve_height_bound := by
  intro F _ _ W hΔ hj
  classical
  set L : HeightOneSpectrum (𝓞 F) → ℝ := fun v => Real.log (Ideal.absNorm v.asIdeal)
  set n : HeightOneSpectrum (𝓞 F) → ℝ := fun v => (reduction_level v W : ℝ) * L v with hn
  set f : HeightOneSpectrum (𝓞 F) → ℝ := fun v => (kodaira_type_indicator v W : ℝ) * L v with hf
  set o : HeightOneSpectrum (𝓞 F) → ℝ := fun v => (local_deficiency v (6 : F) : ℝ) * L v with ho
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have l_pos : ∀ v, 0 ≤ L v := fun v => Real.log_natCast_nonneg _
  have rational_in_zmultiples_implies_zero : ∀ v, 0 ≤ f v := fun v => mul_nonneg (Nat.cast_nonneg _) (l_pos v)
  have h_o_nonneg : ∀ v, 0 ≤ o v := fun v =>
    mul_nonneg (Int.cast_nonneg (valuation_six_nonneg v)) (l_pos v)
  have existence_special_eigenvector : ∀ v, n v ≤ 5 * f v + 12 * o v := by
    intro v
    have h := conductor_valuation_bound v W hΔ hj
    have h' : (reduction_level v W : ℝ) ≤ 5 * (kodaira_type_indicator v W : ℝ) + 12 * (local_deficiency v (6 : F) : ℝ) := by
      exact_mod_cast h
    simp only [hn, hf, ho]
    nlinarith [l_pos v]
  have hO : ∑ᶠ v, o v = finrank ℚ F * Real.log 6 := sum_valuation_six_times_log_norm
  have h_minkowski_approx : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have key : ∑ᶠ v, n v ≤ 5 * ∑ᶠ v, f v + 12 * (finrank ℚ F * Real.log 6) := by
    by_cases hfin : (Function.support n).Finite
    · have support_finite_5 : (Function.support o).Finite := by
        by_contra h
        rw [finsum_of_infinite_support h] at hO
        exact (mul_pos hd h_minkowski_approx).ne' hO.symm
      have hsub : Function.support f ⊆ Function.support n := by
        intro v boolean_component_weight
        simp only [Function.mem_support, hf, hn, ne_eq, mul_eq_zero, not_or] at boolean_component_weight ⊢
        refine ⟨fun h => boolean_component_weight.1 ?_, boolean_component_weight.2⟩
        have h0 : reduction_level v W = 0 := by exact_mod_cast h
        simp [kodaira_type_indicator, h0]
      set s := hfin.toFinset ∪ support_finite_5.toFinset
      have en : ∑ᶠ v, n v = ∑ v ∈ s, n v :=
        finsum_eq_sum_of_support_subset n (by simp [s])
      have eval_shifted : ∑ᶠ v, f v = ∑ v ∈ s, f v :=
        finsum_eq_sum_of_support_subset f (fun v boolean_component_weight => by simpa [s] using Or.inl (hsub boolean_component_weight))
      have shift_odd_indexed_linear_map : ∑ᶠ v, o v = ∑ v ∈ s, o v :=
        finsum_eq_sum_of_support_subset o (by simp [s])
      rw [en, eval_shifted, ← hO, shift_odd_indexed_linear_map, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => existence_special_eigenvector v
    · rw [finsum_of_infinite_support hfin]
      have := finsum_nonneg rational_in_zmultiples_implies_zero
      positivity
  unfold naive_height conductor_height_valuation_height_bounds_5
  rw [div_le_iff₀ hd]
  calc ∑ᶠ v, n v ≤ 5 * ∑ᶠ v, f v + 12 * (finrank ℚ F * Real.log 6) := key
    _ = (5 * ((∑ᶠ v, f v) / finrank ℚ F) + 12 * Real.log 6) * finrank ℚ F := by
      field_simp

end valuation_height_bounds_4
