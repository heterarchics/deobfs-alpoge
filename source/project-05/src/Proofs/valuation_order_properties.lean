module
public import Proofs.abc_conjecture_fermat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.NumberField.ProductFormula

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

private lemma valuation_one_iff_order_zero {x : F} (hx : x ≠ 0) :
    v.valuation F x = 1 ↔ local_deficiency v x = 0 := by
  rw [valuation_as_exp_of_negative_order v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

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
    (local_deficiency v W.a₄).natAbs + (local_deficiency v W.a₆).natAbs with hN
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

variable {F : Type} [Field F] [NumberField F]

private lemma nonunit_height_one_finite (y : F) (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) y).union
    (HeightOneSpectrum.Support.finite (𝓞 F) y⁻¹)).subset fun v boolean_component_weight => ?_
  rcases lt_or_gt_of_ne boolean_component_weight with h | h
  · right
    change 1 < v.valuation F y⁻¹
    rw [map_inv₀]
    exact (one_lt_inv₀ ((Valuation.pos_iff _).2 hy)).2 h
  · exact Or.inl h

private lemma finite_exceptional_set_weierstrass (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (h4 : W.c₄ ≠ 0)
    (reduction_coordinate_height_dichotomy : W.c₆ ≠ 0) : ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∀ v ∉ S,
      reduction_level v W = 0 ∧ kodaira_type_indicator v W = 0 ∧ adjusted_c4_valuation v W = 0 ∧ adjusted_c6_valuation v W = 0 ∧
      local_height_bound_valuation_height_bounds_5 v W = 0 ∧ local_deficiency v (6 : F) = 0 ∧
      v.valuation F (j_invariant_variant W / 1728) = 1 ∧ v.valuation F (j_invariant_variant W / 1728 - 1) = 1 := by
  have h_1728_ne_zero : (1728 : F) ≠ 0 := by norm_num
  have hx : j_invariant_variant W / 1728 ≠ 0 := div_ne_zero (div_ne_zero (pow_ne_zero _ h4) hΔ) h_1728_ne_zero
  have hx1 : j_invariant_variant W / 1728 - 1 ≠ 0 := by
    have e : j_invariant_variant W / 1728 - 1 = W.c₆ ^ 2 / (1728 * W.Δ) := by
      rw [j_invariant_variant, div_div, div_sub_one (mul_ne_zero hΔ h_1728_ne_zero), mul_comm W.Δ]
      congr 1
      linear_combination -W.c_relation
    rw [e]
    exact div_ne_zero (pow_ne_zero _ reduction_coordinate_height_dichotomy) (mul_ne_zero h_1728_ne_zero hΔ)
  set L : List F := [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.Δ, W.c₄, W.c₆, 1728, 6, j_invariant_variant W / 1728,
    j_invariant_variant W / 1728 - 1] with hL
  have hfin : (⋃ y ∈ {y | y ∈ L}, {v : HeightOneSpectrum (𝓞 F) |
      y ≠ 0 ∧ v.valuation F y ≠ 1}).Finite := by
    refine (L.finite_toSet).biUnion fun y _ => ?_
    by_cases hy : y = 0
    · simp [hy]
    · exact (nonunit_height_one_finite y hy).subset fun v boolean_component_weight => boolean_component_weight.2
  refine ⟨hfin.toFinset, fun v boolean_component_weight => ?_⟩
  have hu : ∀ y ∈ L, y ≠ 0 → v.valuation F y = 1 := by
    intro y hy hy0
    by_contra kernel_nonzero
    exact boolean_component_weight (hfin.mem_toFinset.2 (Set.mem_biUnion hy ⟨hy0, kernel_nonzero⟩))
  have hint : ∀ y ∈ L, valuation_le_exp_neg_n v y 0 := by
    intro y hy
    by_cases hy0 : y = 0
    · simp [valuation_le_exp_neg_n, hy0]
    · simp [valuation_le_exp_neg_n, hu y hy hy0]
  have o : ∀ y ∈ L, y ≠ 0 → local_deficiency v y = 0 := fun y hy hy0 =>
    (valuation_one_iff_order_zero v hy0).1 (hu y hy hy0)
  have h_order_nonneg_2 := o W.Δ (by simp [hL]) hΔ
  have K_Co_le := o W.c₄ (by simp [hL]) h4
  have no_divides_two_pow := o W.c₆ (by simp [hL]) reduction_coordinate_height_dichotomy
  have h_j_invariant := o 1728 (by simp [hL]) h_1728_ne_zero
  have o_six_bound := o 6 (by simp [hL]) (by norm_num)
  have exists_orthogonal_nilpotent_element : reduction_level v W = 0 := by
    refine Nat.eq_zero_of_le_zero (Nat.sInf_le ?_)
    refine ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, hint _ (by simp [hL]), hint _ (by simp [hL]),
      hint _ (by simp [hL]), hint _ (by simp [hL]), hint _ (by simp [hL])⟩, ?_⟩
    rw [order_le_iff_divisibility v hΔ, h_order_nonneg_2]
    norm_num
  have hs : normalized_valuation_delta v W = 0 := by simp [normalized_valuation_delta, h_order_nonneg_2, exists_orthogonal_nilpotent_element]
  refine ⟨exists_orthogonal_nilpotent_element, by simp [kodaira_type_indicator, exists_orthogonal_nilpotent_element], by simp [adjusted_c4_valuation, K_Co_le, hs],
    by simp [adjusted_c6_valuation, no_divides_two_pow, hs], by simp [local_height_bound_valuation_height_bounds_5, adjusted_c4_valuation, adjusted_c6_valuation, K_Co_le, no_divides_two_pow, hs, exists_orthogonal_nilpotent_element, h_j_invariant],
    o_six_bound, hu _ (by simp [hL]) hx, hu _ (by simp [hL]) hx1⟩

private lemma unzero_toAdd_eq_log_valuation_height_bounds_5_2 {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  cases x with
  | zero => exact absurd rfl hx
  | coe a => rfl

private lemma log_norm_finite_place_embedding_valuation_height_bounds_5_3 (v : HeightOneSpectrum (𝓞 F)) {c : F} (hc : c ≠ 0) :
    log ‖FinitePlace.embedding v c‖ =
      -((local_deficiency v c : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
  have boolean_component_weight : v.valuation F c ≠ 0 := (v.valuation F).ne_zero_iff.mpr hc
  rw [FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ boolean_component_weight, NNReal.coe_zpow,
    Real.log_zpow, unzero_toAdd_eq_log_valuation_height_bounds_5_2 boolean_component_weight, local_deficiency]
  push_cast
  ring

private lemma product_norm_finite_place_embedding {c : F} (hc : c ≠ 0) :
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) => ‖FinitePlace.embedding v c‖).Finite ∧
      ∏ᶠ v : HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v c‖ =
        |(Algebra.norm ℚ c : ℝ)|⁻¹ := by
  have key : (fun v : HeightOneSpectrum (𝓞 F) => ‖FinitePlace.embedding v c‖) =
      (fun w : FinitePlace F => w c) ∘ FinitePlace.equivHeightOneSpectrum.symm := by
    funext v
    exact (FinitePlace.equivHeightOneSpectrum_symm_apply v c).symm
  refine ⟨?_, ?_⟩
  · rw [key, Function.mulSupport_comp_eq_preimage]
    exact (FinitePlace.hasFiniteMulSupport hc).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn
  · have h := finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun w : FinitePlace F => w c)
    rw [FinitePlace.prod_eq_inv_abs_norm hc] at h
    push_cast at h
    rw [← h]
    exact congrArg (fun f => ∏ᶠ v, f v) key

private lemma sum_valuation_times_log_norm_valuation_height_bounds_5 {c : F} (hc : c ≠ 0) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
        (local_deficiency v c : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite ∧
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), (local_deficiency v c : ℝ) * log (Ideal.absNorm v.asIdeal) =
        log |(Algebra.norm ℚ c : ℝ)| := by
  obtain ⟨hfin, H_product_rule⟩ := product_norm_finite_place_embedding hc
  have h_sum_elim_eq_2 : (fun v : HeightOneSpectrum (𝓞 F) =>
      (local_deficiency v c : ℝ) * log (Ideal.absNorm v.asIdeal)) =
      fun v => -log ‖FinitePlace.embedding v c‖ := by
    funext v
    rw [log_norm_finite_place_embedding_valuation_height_bounds_5_3 v hc, neg_neg]
  rw [h_sum_elim_eq_2]
  refine ⟨hfin.subset fun v boolean_component_weight => ?_, ?_⟩
  · intro h1
    apply boolean_component_weight
    simp [show ‖FinitePlace.embedding v c‖ = 1 from h1]
  · rw [finsum_neg_distrib, ← Real.log_finprod fun v =>
      norm_pos_iff.mpr ((map_ne_zero _).mpr hc), H_product_rule, Real.log_inv, neg_neg]

private lemma valuation_of_nat_ge_one (v : HeightOneSpectrum (𝓞 F)) (m : ℕ) (hm : 0 < m)
    (h : v.valuation F (m : F) ≠ 1) : 1 ≤ local_deficiency v (m : F) := by
  have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have h0 := order_nat_cast_nonneg v m hm0
  have h1 : local_deficiency v (m : F) ≠ 0 := fun h' => h ((valuation_one_iff_order_zero v hm0).2 h')
  omega

private lemma sum_valuation_log_norm_bound (m : ℕ) (hm : 0 < m) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ S, (local_deficiency v (m : F) : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ finrank ℚ F * log m := by
  classical
  have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  obtain ⟨hfin, hsum⟩ := sum_valuation_times_log_norm_valuation_height_bounds_5 hm0
  have hnorm : (Algebra.norm ℚ (m : F) : ℝ) = (m : ℝ) ^ finrank ℚ F := by
    rw [← map_natCast (algebraMap ℚ F), Algebra.norm_algebraMap]
    push_cast
    rfl
  rw [hnorm, abs_of_nonneg (by positivity), Real.log_pow] at hsum
  have hnn : ∀ v : HeightOneSpectrum (𝓞 F),
      0 ≤ (local_deficiency v (m : F) : ℝ) * log (Ideal.absNorm v.asIdeal) := by
    intro v
    refine mul_nonneg (by exact_mod_cast order_nat_cast_nonneg v m hm0) (Real.log_nonneg ?_)
    have : Ideal.absNorm v.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  rw [← hsum, finsum_eq_sum_of_support_subset _ (s := S ∪ hfin.toFinset)
    (fun v boolean_component_weight => Finset.mem_union_right _ (hfin.mem_toFinset.2 boolean_component_weight))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun v _ _ => hnn v)

private lemma log_height_1728_bound_valuation_height_bounds_5_2 : Height.logHeight₁ (1728 : F) ≤ finrank ℚ F * log 1728 := by
  have h := Height.logHeight₁_sum_le (K := F) (Finset.range 1728) (fun _ => (1 : F))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Height.logHeight₁_one,
    mul_zero, add_zero] at h
  rw [totalWeight_eq_finrank] at h
  push_cast at h
  exact h

private lemma height_sub_log_1728_le_height_div (y : F) : ht y - log 1728 ≤ ht (y / 1728) := by
  have h := Height.logHeight₁_mul_le (1728 : F) (y / 1728)
  rw [mul_div_cancel₀ _ (by norm_num : (1728 : F) ≠ 0)] at h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h1 := log_height_1728_bound_valuation_height_bounds_5_2 (F := F)
  unfold ht
  rw [sub_le_iff_le_add, div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith

private lemma log_height_neg_one_bound : normalized_varying_places_height (-1 : F) ≤ log 2 := by
  have h2 : ((2 : ℕ) : F) ≠ 0 := by norm_num
  set T := (nonunit_height_one_finite ((2 : ℕ) : F) h2).toFinset
  have h_set_eq_singleton : {v : HeightOneSpectrum (𝓞 F) | v.valuation F (-1) ≠ 1 ∨
      v.valuation F (-1 - 1) ≠ 1} = {v | v.valuation F ((2 : ℕ) : F) ≠ 1} := by
    ext v
    have : (-1 - 1 : F) = -((2 : ℕ) : F) := by norm_num
    simp [this, Valuation.map_neg]
  have hsum : (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (-1) ≠ 1 ∨
      v.valuation F (-1 - 1) ≠ 1), log (Ideal.absNorm v.asIdeal)) =
      ∑ v ∈ T, log (Ideal.absNorm v.asIdeal) := by
    change (∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F (-1) ≠ 1 ∨
      v.valuation F (-1 - 1) ≠ 1}, log (Ideal.absNorm v.asIdeal)) = _
    rw [h_set_eq_singleton]
    exact finsum_mem_eq_finite_toFinset_sum _ _
  have hle : ∑ v ∈ T, log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ T, (local_deficiency v ((2 : ℕ) : F) : ℝ) * log (Ideal.absNorm v.asIdeal) := by
    refine Finset.sum_le_sum fun v boolean_component_weight => ?_
    have hv' : v.valuation F ((2 : ℕ) : F) ≠ 1 := by simpa [T] using boolean_component_weight
    have h1 : (1 : ℝ) ≤ local_deficiency v ((2 : ℕ) : F) := by
      exact_mod_cast valuation_of_nat_ge_one v 2 (by norm_num) hv'
    nlinarith [Real.log_natCast_nonneg (Ideal.absNorm v.asIdeal)]
  have hS := sum_valuation_log_norm_bound (F := F) 2 (by norm_num) T
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold normalized_varying_places_height
  rw [hsum, div_le_iff₀ hd]
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num] at hS
  linarith

private lemma key_inequality_main_valuation_height_bounds_5 (ε E h G I homogeneous_ideal_membership polynomial_structure_invariance galois_orbit_finiteness_2 O D J : ℝ) (hε0 : 0 < ε) (hε : ε < 1 / 5)
    (hG : 0 ≤ G) (hO : O ≤ log 6) (hloc : I + G ≤ homogeneous_ideal_membership + polynomial_structure_invariance + galois_orbit_finiteness_2 + 4 * O) (hD : D ≤ h + G)
    (hA : 3 * homogeneous_ideal_membership ≤ h + G) (hB : 2 * polynomial_structure_invariance ≤ h + G + log 2) (h_extra_32 : h ≤ (1 + ε) * I + E)
    (left_kernel_of_one_minus_eps : J ≤ h) (nonvanishing_log_representation : log 2 / 2 + 4 * log 6 ≤ 8) :
    (1 - 5 * ε) / 6 * max D J ≤ (1 + ε) * (galois_orbit_finiteness_2 + 8) + E := by
  have hmax : max D J ≤ h + G := max_le hD (by linarith)
  have hc : 0 ≤ (1 - 5 * ε) / 6 := by linarith
  have h1 : 0 ≤ 1 + ε := by linarith
  have key : (1 - 5 * ε) / 6 * (h + G) ≤ (1 + ε) * (galois_orbit_finiteness_2 + 8) + E := by
    nlinarith [mul_le_mul_of_nonneg_left hloc h1, mul_le_mul_of_nonneg_left hA h1,
      mul_le_mul_of_nonneg_left hB h1, mul_le_mul_of_nonneg_left hO h1,
      mul_le_mul_of_nonneg_left nonvanishing_log_representation h1, mul_nonneg hε0.le hG]
  exact (mul_le_mul_of_nonneg_left hmax hc).trans key

private lemma log_bound_pow_mul : log 2 / 2 + 4 * log 6 ≤ 8 := by
  have h2 := Real.log_two_lt_d9
  have h_log_le_sub_one : log (9 / 8) ≤ 9 / 8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h_sub_ne_zero : log 9 = 3 * log 2 + log (9 / 8) := by
    rw [show (9 : ℝ) = 2 ^ 3 * (9 / 8) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; norm_num
  have h3 : log 9 = 2 * log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
  have reduction_coordinate_height_dichotomy : log 6 = log 2 + log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  nlinarith

theorem main_epsilon_bound_result : epsilon_bound_derivation := by
  intro d ε A hε0 hε h_extra_32 h_local_bound_3 h_bound_31 h_intro_14 F _ _ hd W hΔ
  have nonvanishing_log_representation := log_bound_pow_mul
  have linear_le_tower : 0 < log 2 := Real.log_pos (by norm_num)
  have h_log_bound_28 : log 2 ≤ log 6 := Real.log_le_log (by norm_num) (by norm_num)
  have finrank_pos_3 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hwt : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
    fun v => Real.log_natCast_nonneg _
  have hCf : 0 ≤ conductor_height_valuation_height_bounds_5 W :=
    div_nonneg (finsum_nonneg fun v => mul_nonneg (Nat.cast_nonneg _) (hwt v)) finrank_pos_3.le
  by_cases homogeneous_submodule_as_span : W.c₄ = 0 ∨ W.c₆ = 0
  · have hS := h_intro_14 F W hΔ homogeneous_submodule_as_span
    have hE : -((1 + ε) * log 2) ≤ A * (1 + log |(discr F : ℝ)|) := by
      have h1 := h_extra_32 F hd (-1) (by norm_num) (by norm_num)
      have h0 : ht (-1 : F) = 0 := by simp [ht, Height.logHeight₁_neg]
      have h2 := log_height_neg_one_bound (F := F)
      nlinarith
    have left_kernel_of_one_minus_eps : ht (j_invariant_variant W) - log 1728 ≤ 0 := by
      rcases homogeneous_submodule_as_span with h4 | reduction_coordinate_height_dichotomy
      · have : j_invariant_variant W = 0 := by simp [j_invariant_variant, h4]
        rw [this]
        simp [ht, Real.log_nonneg]
      · have : j_invariant_variant W = 1728 := by
          unfold j_invariant_variant
          rw [div_eq_iff hΔ]
          linear_combination -(W.c_relation) + W.c₆ * reduction_coordinate_height_dichotomy
        have h := height_sub_log_1728_le_height_div (1728 : F)
        rw [this]
        rw [div_self (by norm_num)] at h
        simpa [ht] using h
    have hM : max (naive_height W) (ht (j_invariant_variant W) - log 1728) ≤ 5 * conductor_height_valuation_height_bounds_5 W + 12 * log 6 :=
      max_le hS (by linarith)
    have hc : 0 ≤ (1 - 5 * ε) / 6 := by linarith
    refine (mul_le_mul_of_nonneg_left hM hc).trans ?_
    nlinarith [mul_nonneg hε0.le hCf, mul_nonneg hε0.le (linear_le_tower.le.trans h_log_bound_28),
      mul_nonneg hε0.le linear_le_tower.le]
  simp only [not_or] at homogeneous_submodule_as_span
  obtain ⟨h4, reduction_coordinate_height_dichotomy⟩ := homogeneous_submodule_as_span
  have hx0 : j_invariant_variant W / 1728 ≠ 0 :=
    div_ne_zero (div_ne_zero (pow_ne_zero 3 h4) hΔ) (by norm_num)
  have j_inv_variant_div : j_invariant_variant W / 1728 - 1 = W.c₆ ^ 2 / (1728 * W.Δ) := by
    unfold j_invariant_variant
    field_simp
    linear_combination -W.c_relation
  have hx1 : j_invariant_variant W / 1728 ≠ 1 := by
    intro h
    rw [h, sub_self] at j_inv_variant_div
    exact div_ne_zero (pow_ne_zero 2 reduction_coordinate_height_dichotomy) (mul_ne_zero (by norm_num) hΔ) j_inv_variant_div.symm
  have applied_lemma_2 := h_extra_32 F hd _ hx0 hx1
  obtain ⟨hD, hA, hB⟩ := h_bound_31 F W hΔ h4 reduction_coordinate_height_dichotomy
  obtain ⟨S, hS⟩ := finite_exceptional_set_weierstrass W hΔ h4 reduction_coordinate_height_dichotomy
  have conv : ∀ f : HeightOneSpectrum (𝓞 F) → ℝ, (∀ v ∉ S, f v = 0) →
      ∑ᶠ v, f v = ∑ v ∈ S, f v := fun f hf =>
    finsum_eq_sum_of_support_subset f fun v boolean_component_weight => by
      by_contra h
      exact boolean_component_weight (hf v h)
  have infimum_related_value : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ adjusted_c4_valuation v W ∧ 0 ≤ adjusted_c6_valuation v W := by
    intro v
    obtain ⟨W₀, h_min_model, exists_orthogonal_nilpotent_element⟩ : ∃ W', minimal_model_at_v_valuation_height_bounds_5 v W W' ∧ ¬ valuation_le_exp_neg_n v W'.Δ (reduction_level v W + 1) :=
      Nat.sInf_mem (exists_tate_curve_reduced v W hΔ)
    obtain ⟨-, -, -, ha0, corollary_Q⟩ := tate_curve_order_formulas v hΔ h4 reduction_coordinate_height_dichotomy h_min_model exists_orthogonal_nilpotent_element
    exact ⟨ha0, corollary_Q⟩
  have hg : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ local_height_bound_valuation_height_bounds_5 v W := by
    intro v
    have h_1728_ne_zero := (order_1728_bounded v).1
    have := infimum_related_value v
    unfold local_height_bound_valuation_height_bounds_5
    omega
  have hG : 0 ≤ (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      (local_height_bound_valuation_height_bounds_5 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F :=
    div_nonneg (finsum_nonneg fun v => mul_nonneg (by exact_mod_cast hg v) (hwt v)) finrank_pos_3.le
  have hO : (∑ v ∈ S, (local_deficiency v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      log 6 := by
    have h := sum_valuation_log_norm_bound (F := F) 6 (by norm_num) S
    push_cast at h
    rw [div_le_iff₀ finrank_pos_3]
    linarith
  have key : ∀ v ∈ S, ((if v.valuation F (j_invariant_variant W / 1728) ≠ 1 ∨
        v.valuation F (j_invariant_variant W / 1728 - 1) ≠ 1 then log (Ideal.absNorm v.asIdeal : ℝ) else 0) +
        (local_height_bound_valuation_height_bounds_5 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) ≤
      (adjusted_c4_valuation v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        (adjusted_c6_valuation v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        (kodaira_type_indicator v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        4 * ((local_deficiency v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
    intro v _
    have hl := h_local_bound_3 F v W hΔ h4 reduction_coordinate_height_dichotomy
    have hw := hwt v
    split_ifs at hl ⊢
    · have h' : ((local_height_bound_valuation_height_bounds_5 v W : ℤ) : ℝ) + 1 ≤ (adjusted_c4_valuation v W : ℝ) + adjusted_c6_valuation v W +
          (kodaira_type_indicator v W : ℝ) + 4 * (local_deficiency v (6 : F) : ℝ) := by exact_mod_cast hl
      nlinarith
    · have h' : ((local_height_bound_valuation_height_bounds_5 v W : ℤ) : ℝ) ≤ (adjusted_c4_valuation v W : ℝ) + adjusted_c6_valuation v W +
          (kodaira_type_indicator v W : ℝ) + 4 * (local_deficiency v (6 : F) : ℝ) := by exact_mod_cast (by simpa using hl)
      nlinarith
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have equiv_via_e6 : normalized_varying_places_height (j_invariant_variant W / 1728) = (∑ v ∈ S, if v.valuation F (j_invariant_variant W / 1728) ≠ 1 ∨
      v.valuation F (j_invariant_variant W / 1728 - 1) ≠ 1 then log (Ideal.absNorm v.asIdeal : ℝ) else 0) /
      finrank ℚ F := by
    unfold normalized_varying_places_height
    congr 1
    rw [conv]
    · exact Finset.sum_congr rfl fun v _ => finsum_eq_if
    · intro v boolean_component_weight
      obtain ⟨-, -, -, -, -, -, h1, h2⟩ := hS v boolean_component_weight
      rw [finsum_eq_if]
      simp [h1, h2]
  have gb_result := conv (fun v => (local_height_bound_valuation_height_bounds_5 v W : ℝ) * log (Ideal.absNorm v.asIdeal))
    fun v boolean_component_weight => by simp [(hS v boolean_component_weight).2.2.2.2.1]
  have eA := conv (fun v => (adjusted_c4_valuation v W : ℝ) * log (Ideal.absNorm v.asIdeal))
    fun v boolean_component_weight => by simp [(hS v boolean_component_weight).2.2.1]
  have eB := conv (fun v => (adjusted_c6_valuation v W : ℝ) * log (Ideal.absNorm v.asIdeal))
    fun v boolean_component_weight => by simp [(hS v boolean_component_weight).2.2.2.1]
  have inverse_twelve_k_sq := conv (fun v => (kodaira_type_indicator v W : ℝ) * log (Ideal.absNorm v.asIdeal))
    fun v boolean_component_weight => by simp [(hS v boolean_component_weight).2.1]
  have hloc : normalized_varying_places_height (j_invariant_variant W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (local_height_bound_valuation_height_bounds_5 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      (∑ᶠ v : HeightOneSpectrum (𝓞 F), (adjusted_c4_valuation v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
          finrank ℚ F +
        (∑ᶠ v : HeightOneSpectrum (𝓞 F), (adjusted_c6_valuation v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
          finrank ℚ F + conductor_height_valuation_height_bounds_5 W +
        4 * ((∑ v ∈ S, (local_deficiency v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F) := by
    rw [equiv_via_e6, gb_result, eA, eB, conductor_height_valuation_height_bounds_5, inverse_twelve_k_sq, mul_div_assoc', ← add_div, ← add_div,
      ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right hsum finrank_pos_3.le
  exact key_inequality_main_valuation_height_bounds_5 ε _ _ _ _ _ _ _ _ _ _ hε0 hε hG hO hloc hD hA hB applied_lemma_2
    (height_sub_log_1728_le_height_div _) nonvanishing_log_representation

end valuation_height_bounds_4
