module
public import Proofs.faltings_height_weierstrass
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
  have term_droisg := order_nonneg_on_integral_elements v h_c4_ne_zero i₄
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

private lemma local_height_nonneg_valuation_height_bounds_5 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (c6_ne_zero : W.c₆ ≠ 0) : 0 ≤ local_height_bound_valuation_height_bounds_5 v W := by
  obtain ⟨W₀, h_min_model, exists_orthogonal_nilpotent_element⟩ : ∃ W', minimal_model_at_v_valuation_height_bounds_5 v W W' ∧ ¬ valuation_le_exp_neg_n v W'.Δ (reduction_level v W + 1) :=
    Nat.sInf_mem (exists_tate_curve_reduced v W hΔ)
  obtain ⟨ha0, corollary_Q⟩ := tate_curve_order_formulas v hΔ hc₄ c6_ne_zero h_min_model exists_orthogonal_nilpotent_element
  have h_1728_ne_zero := order_nat_cast_nonneg v 1728 (by norm_num)
  push_cast at h_1728_ne_zero
  unfold local_height_bound_valuation_height_bounds_5
  omega

private lemma local_invariants_vanish_at_special_valuation {W : WeierstrassCurve F} (hint : minimal_at_v v W)
    (hΔ : v.valuation F W.Δ = 1) (h₄ : v.valuation F W.c₄ = 1) (h₆ : v.valuation F W.c₆ = 1)
    (h_1728_ne_zero : v.valuation F (1728 : F) = 1) :
    kodaira_type_indicator v W = 0 ∧ adjusted_c4_valuation v W = 0 ∧ adjusted_c6_valuation v W = 0 ∧ local_height_bound_valuation_height_bounds_5 v W = 0 := by
  have ho : ∀ y : F, v.valuation F y = 1 → local_deficiency v y = 0 := fun y h ↦ by simp [local_deficiency, h]
  have hn : reduction_level v W = 0 := by
    unfold reduction_level
    refine Nat.sInf_eq_zero.2 (Or.inl ⟨W, ⟨⟨1, (one_smul _ W).symm⟩, hint⟩, ?_⟩)
    rw [valuation_le_exp_neg_n, hΔ, ← WithZero.exp_zero, WithZero.exp_le_exp]
    norm_num
  have hs : normalized_valuation_delta v W = 0 := by simp [normalized_valuation_delta, ho _ hΔ, hn]
  refine ⟨by simp [kodaira_type_indicator, hn], ?_, ?_, ?_⟩
  · simp [adjusted_c4_valuation, hs, ho _ h₄]
  · simp [adjusted_c6_valuation, hs, ho _ h₆]
  · simp [local_height_bound_valuation_height_bounds_5, adjusted_c4_valuation, adjusted_c6_valuation, hs, ho _ h₄, ho _ h₆, ho _ h_1728_ne_zero, hn]

end Local

variable {F : Type} [Field F] [NumberField F]

private lemma nonunit_valuation_set_finite {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≠ 1}.Finite := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) y
  have corollary_Q : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hy
  have hfin : ∀ c : 𝓞 F, c ≠ 0 → {v : HeightOneSpectrum (𝓞 F) | c ∈ v.asIdeal}.Finite :=
    fun c hc ↦ (Ideal.finite_factors (I := Ideal.span {c}) (by simpa using hc)).subset
      fun v boolean_component_weight ↦ Ideal.dvd_span_singleton.2 boolean_component_weight
  have house_one_le_one_house_function_and_theta_polynomials : ∀ (v : HeightOneSpectrum (𝓞 F)) (c : 𝓞 F), c ∉ v.asIdeal →
      v.valuation F (algebraMap (𝓞 F) F c) = 1 := fun v c hc ↦
    le_antisymm (v.valuation_le_one c) (not_lt.1 fun h ↦ hc ((v.valuation_lt_one_iff_mem c).1 h))
  refine ((hfin a ha0).union (hfin b corollary_Q)).subset fun v boolean_component_weight ↦ ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at h
  exact boolean_component_weight (by rw [map_div₀, house_one_le_one_house_function_and_theta_polynomials v a h.1, house_one_le_one_house_function_and_theta_polynomials v b h.2, div_one])

private lemma sum_valuation_of_six (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : ∀ v ∉ T, v.valuation F (6 : F) = 1) :
    ∑ v ∈ T, (local_deficiency v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) = finrank ℚ F * log 6 := by
  have reduction_coordinate_height_dichotomy : (6 : F) ≠ 0 := by norm_num
  have hpos : ∀ v : HeightOneSpectrum (𝓞 F), (0 : ℝ) < Ideal.absNorm v.asIdeal := fun v ↦
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot))
  have hnorm : ∀ v : HeightOneSpectrum (𝓞 F), ‖FinitePlace.embedding v (6 : F)‖ =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-local_deficiency v (6 : F)) := by
    intro v
    rw [FinitePlace.norm_embedding', valuation_as_exp_of_negative_order v reduction_coordinate_height_dichotomy,
      WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
    have key : ∀ (k : ℤ) (h : WithZero.exp k ≠ 0), Multiplicative.toAdd (WithZero.unzero h) = k :=
      fun k h ↦ rfl
    simp [key]
  have hp := FinitePlace.prod_eq_inv_abs_norm reduction_coordinate_height_dichotomy
  simp only [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm,
    FinitePlace.equivHeightOneSpectrum_symm_apply] at hp
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := T) fun v boolean_component_weight ↦ by
      by_contra h
      exact (Function.mem_mulSupport.1 boolean_component_weight) (by rw [hnorm]; simp [local_deficiency, hT v h])] at hp
  have hn : Algebra.norm ℚ (6 : F) = 6 ^ finrank ℚ F := by
    rw [show (6 : F) = algebraMap ℚ F 6 by simp, Algebra.norm_algebraMap]
  rw [hn] at hp
  have nonvanishing_log_representation := congrArg Real.log hp
  rw [Real.log_prod fun v _ ↦ by rw [hnorm]; exact (zpow_pos (hpos v) _).ne'] at nonvanishing_log_representation
  simp only [hnorm, Real.log_zpow] at nonvanishing_log_representation
  push_cast at nonvanishing_log_representation
  rw [abs_of_nonneg (by positivity), Real.log_inv, Real.log_pow] at nonvanishing_log_representation
  have e : ∑ v ∈ T, (local_deficiency v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal) =
      -∑ v ∈ T, (-(local_deficiency v (6 : F) : ℝ)) * log (Ideal.absNorm v.asIdeal) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [e, nonvanishing_log_representation]
  ring

private lemma height_inequality_bound_valuation_height_bounds_5_3 (hloc : local_bound_inequality) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0)
    (hc₄ : W.c₄ ≠ 0) (c6_ne_zero : W.c₆ ≠ 0) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), (local_height_bound_valuation_height_bounds_5 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F + normalized_varying_places_height (j_invariant_variant W / 1728) ≤
      (∑ᶠ v : HeightOneSpectrum (𝓞 F), (adjusted_c4_valuation v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F +
      (∑ᶠ v : HeightOneSpectrum (𝓞 F), (adjusted_c6_valuation v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F + conductor_height_valuation_height_bounds_5 W + 4 * log 6 := by
  classical
  have h_1728_ne_zero : (1728 : F) ≠ 0 := by norm_num
  have hx0 : j_invariant_variant W / 1728 ≠ 0 :=
    div_ne_zero (div_ne_zero (pow_ne_zero _ hc₄) hΔ) h_1728_ne_zero
  have hx1 : j_invariant_variant W / 1728 - 1 = W.c₆ ^ 2 / (1728 * W.Δ) := by
    rw [j_invariant_variant]
    field_simp
    linear_combination (-1 : F) * W.c_relation
  have height_bounds_5 : j_invariant_variant W / 1728 - 1 ≠ 0 := by
    rw [hx1]
    exact div_ne_zero (pow_ne_zero _ c6_ne_zero) (mul_ne_zero h_1728_ne_zero hΔ)
  set x := j_invariant_variant W / 1728 with hx
  let L : List F := [W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.Δ, W.c₄, W.c₆, 6, 1728, x, x - 1]
  have hS : (⋃ y ∈ {y | y ∈ L},
      {v : HeightOneSpectrum (𝓞 F) | y ≠ 0 ∧ v.valuation F y ≠ 1}).Finite :=
    Set.Finite.biUnion (List.finite_toSet L) fun y _ ↦ by
      by_cases hy : y = 0
      · simp [hy]
      · exact (nonunit_valuation_set_finite hy).subset fun v boolean_component_weight ↦ boolean_component_weight.2
  set T := hS.toFinset
  have good : ∀ v ∉ T, ∀ y ∈ L, y ≠ 0 → v.valuation F y = 1 := by
    intro v boolean_component_weight y hy hy0
    by_contra h
    exact boolean_component_weight (hS.mem_toFinset.2 (Set.mem_biUnion hy ⟨hy0, h⟩))
  have hint : ∀ v ∉ T, minimal_at_v v W := by
    intro v boolean_component_weight
    have hd : ∀ y ∈ L, valuation_le_exp_neg_n v y 0 := by
      intro y hy
      by_cases hy0 : y = 0
      · simp [valuation_le_exp_neg_n, hy0]
      · simp [valuation_le_exp_neg_n, good v boolean_component_weight y hy hy0]
    exact ⟨hd _ (by simp [L]), hd _ (by simp [L]), hd _ (by simp [L]), hd _ (by simp [L]),
      hd _ (by simp [L])⟩
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ v ∉ T, kodaira_type_indicator v W = 0 ∧ adjusted_c4_valuation v W = 0 ∧ adjusted_c6_valuation v W = 0 ∧
      local_height_bound_valuation_height_bounds_5 v W = 0 := fun v boolean_component_weight ↦
    local_invariants_vanish_at_special_valuation v (hint v boolean_component_weight) (good v boolean_component_weight _ (by simp [L]) hΔ) (good v boolean_component_weight _ (by simp [L]) hc₄)
      (good v boolean_component_weight _ (by simp [L]) c6_ne_zero) (good v boolean_component_weight _ (by simp [L]) h_1728_ne_zero)
  have h_valuation_six : ∀ v ∉ T, v.valuation F (6 : F) = 1 := fun v boolean_component_weight ↦
    good v boolean_component_weight _ (by simp [L]) (by norm_num)
  have ht_result : ∀ v ∉ T, ¬ (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) := fun v boolean_component_weight ↦ by
    rw [not_or, not_not, not_not]
    exact ⟨good v boolean_component_weight _ (by simp [L]) hx0, good v boolean_component_weight _ (by simp [L]) height_bounds_5⟩
  have hsupp : ∀ φ : HeightOneSpectrum (𝓞 F) → ℝ, (∀ v ∉ T, φ v = 0) →
      ∑ᶠ v, φ v * log (Ideal.absNorm v.asIdeal) = ∑ v ∈ T, φ v * log (Ideal.absNorm v.asIdeal) := by
    intro φ hφ
    refine finsum_eq_sum_of_support_subset _ fun v boolean_component_weight ↦ ?_
    by_contra h
    exact (Function.mem_support.1 boolean_component_weight) (by simp [hφ v h])
  have gb_result := hsupp (fun v ↦ (local_height_bound_valuation_height_bounds_5 v W : ℝ)) fun v boolean_component_weight ↦ by simp [(house_zero_eq_zero_house_function_and_theta_polynomials v boolean_component_weight).2.2.2]
  have eA := hsupp (fun v ↦ (adjusted_c4_valuation v W : ℝ)) fun v boolean_component_weight ↦ by simp [(house_zero_eq_zero_house_function_and_theta_polynomials v boolean_component_weight).2.1]
  have eB := hsupp (fun v ↦ (adjusted_c6_valuation v W : ℝ)) fun v boolean_component_weight ↦ by simp [(house_zero_eq_zero_house_function_and_theta_polynomials v boolean_component_weight).2.2.1]
  have lift_upper_half_plane := hsupp (fun v ↦ (kodaira_type_indicator v W : ℝ)) fun v boolean_component_weight ↦ by simp [(house_zero_eq_zero_house_function_and_theta_polynomials v boolean_component_weight).1]
  have denominator_bound_bound_expression_positivity : normalized_varying_places_height x = (∑ v ∈ T, if (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) then
      log (Ideal.absNorm v.asIdeal : ℝ) else 0) / finrank ℚ F := by
    rw [normalized_varying_places_height]
    congr 1
    rw [finsum_congr fun v ↦ finsum_eq_if]
    refine finsum_eq_sum_of_support_subset _ fun v boolean_component_weight ↦ ?_
    by_contra h
    exact (Function.mem_support.1 boolean_component_weight) (ite_eq_right (ht_result v h))
  rw [gb_result, eA, eB, denominator_bound_bound_expression_positivity, conductor_height_valuation_height_bounds_5, lift_upper_half_plane]
  have existence_special_eigenvector : ∀ v ∈ T, (local_height_bound_valuation_height_bounds_5 v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
      (if (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≤
      (adjusted_c4_valuation v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        (adjusted_c6_valuation v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        (kodaira_type_indicator v W : ℝ) * log (Ideal.absNorm v.asIdeal) +
        4 * ((local_deficiency v (6 : F) : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
    intro v _
    have h := hloc F v W hΔ hc₄ c6_ne_zero
    rw [← hx] at h
    have hw : 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) := Real.log_natCast_nonneg _
    split_ifs at h ⊢
    · have h' : (local_height_bound_valuation_height_bounds_5 v W : ℝ) + 1 ≤
          (adjusted_c4_valuation v W : ℝ) + adjusted_c6_valuation v W + kodaira_type_indicator v W + 4 * local_deficiency v (6 : F) := by
        exact_mod_cast h
      nlinarith
    · have h' : (local_height_bound_valuation_height_bounds_5 v W : ℝ) + 0 ≤
          (adjusted_c4_valuation v W : ℝ) + adjusted_c6_valuation v W + kodaira_type_indicator v W + 4 * local_deficiency v (6 : F) := by
        exact_mod_cast h
      nlinarith
  have hsum := Finset.sum_le_sum existence_special_eigenvector
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [sum_valuation_of_six T h_valuation_six] at hsum
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have h4 : 4 * log 6 = 4 * ((finrank ℚ F : ℝ) * log 6) / finrank ℚ F := by
    field_simp
  rw [h4, ← add_div, ← add_div, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hd.le

theorem conjecture_main_height_chain_valuation_height_bounds_5_3 : conjecture_main_chain := by
  intro hloc local_hypothesis h_intro_30 hgcd F _ _ W ε B hΔ hε h_frac_lt_five hB habc
  have linear_le_tower : log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have he := Real.exp_one_gt_d9
  have h_log_bound_20 : log 6 < 2 := by
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [Real.exp_one_pow]; norm_num
    rw [Real.log_lt_iff_lt_exp (by norm_num), h2]
    nlinarith
  have h_log_1728_lt_9 : log 1728 < 9 := by
    have h_sub_ne_zero : Real.exp 9 = Real.exp 1 ^ 9 := by rw [Real.exp_one_pow]; norm_num
    rw [Real.log_lt_iff_lt_exp (by norm_num), h_sub_ne_zero]
    have h_exp_lower_bound : (2.7 : ℝ) ^ 9 < Real.exp 1 ^ 9 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    norm_num at h_exp_lower_bound ⊢
    linarith
  have h_log_six_nonneg : 0 ≤ log 6 := Real.log_nonneg (by norm_num)
  have h_log_nonneg_6 : 0 ≤ log 1728 := Real.log_nonneg (by norm_num)
  have hf : 0 ≤ conductor_height_valuation_height_bounds_5 W := div_nonneg (finsum_nonneg fun v ↦
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  have h_deg : 0 ≤ (1 - 5 * ε) / 6 := by linarith
  by_cases hc : W.c₄ ≠ 0 ∧ W.c₆ ≠ 0
  · obtain ⟨hc₄, c6_ne_zero⟩ := hc
    have h_approx_bound_9 := habc hc₄ c6_ne_zero
    obtain ⟨-, h3, h2⟩ := local_hypothesis F W hΔ hc₄ c6_ne_zero
    have hn := hgcd F W hΔ hc₄ c6_ne_zero
    have hl := height_inequality_bound_valuation_height_bounds_5_3 hloc hΔ hc₄ c6_ne_zero
    have hG : 0 ≤ (∑ᶠ v : HeightOneSpectrum (𝓞 F), (local_height_bound_valuation_height_bounds_5 v W : ℝ) *
        log (Ideal.absNorm v.asIdeal)) / finrank ℚ F :=
      div_nonneg (finsum_nonneg fun v ↦ mul_nonneg
        (by exact_mod_cast local_height_nonneg_valuation_height_bounds_5 v hΔ hc₄ c6_ne_zero) (Real.log_natCast_nonneg _))
        (Nat.cast_nonneg _)
    generalize (∑ᶠ v : HeightOneSpectrum (𝓞 F), (local_height_bound_valuation_height_bounds_5 v W : ℝ) *
        log (Ideal.absNorm v.asIdeal)) / finrank ℚ F = G at hl hG h3 h2 hn
    generalize (∑ᶠ v : HeightOneSpectrum (𝓞 F), (adjusted_c4_valuation v W : ℝ) *
        log (Ideal.absNorm v.asIdeal)) / finrank ℚ F = A at hl h3
    generalize (∑ᶠ v : HeightOneSpectrum (𝓞 F), (adjusted_c6_valuation v W : ℝ) *
        log (Ideal.absNorm v.asIdeal)) / finrank ℚ F = q_expansion_image_ball at hl h2
    generalize normalized_varying_places_height (j_invariant_variant W / 1728) = N at hl h_approx_bound_9
    generalize ht (j_invariant_variant W / 1728) = h at h_approx_bound_9 h3 h2 hn
    generalize conductor_height_valuation_height_bounds_5 W = f at hl hf ⊢
    generalize faltings_height_valuation_height_bounds_5_3 W = n at hn ⊢
    have e1 : N ≤ (h + G) / 3 + (h + G + log 2) / 2 + f + 4 * log 6 - G := by linarith
    have e2 := mul_le_mul_of_nonneg_left e1 (by linarith : (0 : ℝ) ≤ 1 + ε)
    have eval_rename_sum_inr_eq_aeval_map : 0 ≤ ε * G := mul_nonneg hε.le hG
    have bounded_rational_projection_from_linear_map := mul_le_mul_of_nonneg_left hn h_deg
    nlinarith
  · have hc' : W.c₄ = 0 ∨ W.c₆ = 0 := by tauto
    have hs := h_intro_30 F W hΔ hc'
    have log_height_bound : ∀ σ : F →+* ℂ, log (max 1 ‖σ (j_invariant_variant W)‖) ≤ log 1728 := by
      intro σ
      rcases hc' with h | h
      · simp [j_invariant_variant, h, h_log_nonneg_6]
      · have hj : j_invariant_variant W = 1728 := by
          rw [j_invariant_variant, div_eq_iff hΔ]
          linear_combination (-1 : F) * W.c_relation + W.c₆ * h
        rw [hj, map_ofNat]
        norm_num
    have gauss_theta_result : (∑ σ : F →+* ℂ, log (max 1 ‖σ (j_invariant_variant W)‖)) / finrank ℚ F ≤ log 1728 := by
      have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
      rw [div_le_iff₀ hd]
      calc ∑ σ : F →+* ℂ, log (max 1 ‖σ (j_invariant_variant W)‖) ≤ ∑ _σ : F →+* ℂ, log 1728 :=
            Finset.sum_le_sum fun σ _ ↦ log_height_bound σ
        _ = log 1728 * finrank ℚ F := by
            rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]
            ring
    have norm_sq_le_bound : faltings_height_valuation_height_bounds_5_3 W ≤ 5 * conductor_height_valuation_height_bounds_5 W + 12 * log 6 + log 1728 := by
      rw [faltings_height_valuation_height_bounds_5_3]
      linarith
    generalize conductor_height_valuation_height_bounds_5 W = f at hf norm_sq_le_bound ⊢
    generalize faltings_height_valuation_height_bounds_5_3 W = n at norm_sq_le_bound ⊢
    have bounded_rational_projection_from_linear_map := mul_le_mul_of_nonneg_left norm_sq_le_bound h_deg
    have bounded_height_and_index_main_implication : 0 ≤ ε * (5 * f + 12 * log 6 + log 1728) := mul_nonneg hε.le (by linarith)
    have nonzero_weight_existence_main_implication_chains_2 : 0 ≤ ε * (f + 9 - log 2) := mul_nonneg hε.le (by linarith)
    nlinarith

end valuation_height_bounds_4
