module
public import Proofs.abc_conjecture_fermat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module Height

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

private lemma valuation_neg_valuation_properties_4 (x : F) : local_deficiency v (-x) = local_deficiency v x := by
  simp only [local_deficiency, Valuation.map_neg]

private lemma valuation_one_iff_order_zero {x : F} (hx : x ≠ 0) :
    v.valuation F x = 1 ↔ local_deficiency v x = 0 := by
  rw [valuation_as_exp_of_negative_order v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

private lemma order_nonneg_on_integral_elements {x : F} (hx : x ≠ 0) (h : valuation_le_exp_neg_n v x 0) : 0 ≤ local_deficiency v x := by
  simpa using (order_le_iff_divisibility v hx 0).1 h

private lemma order_nat_cast_nonneg (k : ℕ) (hk : (k : F) ≠ 0) : 0 ≤ local_deficiency v (k : F) := by
  refine order_nonneg_on_integral_elements v hk ?_
  have h := v.valuation_le_one (K := F) (k : 𝓞 F)
  simpa [valuation_le_exp_neg_n] using h

private lemma valuation_sub_le_min {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x - y ≠ 0) :
    min (local_deficiency v x) (local_deficiency v y) ≤ local_deficiency v (x - y) := by
  have h := Valuation.map_sub (v.valuation F) x y
  rw [valuation_as_exp_of_negative_order v hx, valuation_as_exp_of_negative_order v hy, valuation_as_exp_of_negative_order v hxy] at h
  rcases le_max_iff.1 h with h | h <;> rw [WithZero.exp_le_exp] at h <;> omega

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
  · have delta_ne_zero_5 : (C • W).Δ ≠ 0 := by
      rw [WeierstrassCurve.variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hΔ
    rw [order_le_iff_divisibility v delta_ne_zero_5]
    omega

private lemma valuation_discriminant_equals_c4_plus_12v_c6 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) :
    local_deficiency v W.Δ = reduction_level v W + 12 * normalized_valuation_delta v W := by
  obtain ⟨W', hW', exists_orthogonal_nilpotent_element⟩ : ∃ W', minimal_model_at_v_valuation_height_bounds_5 v W W' ∧ ¬ valuation_le_exp_neg_n v W'.Δ (reduction_level v W + 1) :=
    Nat.sInf_mem (exists_tate_curve_reduced v W hΔ)
  obtain ⟨⟨C, rfl⟩, hint⟩ := hW'
  have hu : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have delta_ne_zero_5 : (C • W).Δ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have h_order_nonneg_2 : 0 ≤ local_deficiency v (C • W).Δ := by
    refine order_nonneg_on_integral_elements v delta_ne_zero_5 ?_
    obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := hint
    have hmem : ∀ y : F, valuation_le_exp_neg_n v y 0 → y ∈ (v.valuation F).integer := fun y h => by
      simpa [valuation_le_exp_neg_n, Valuation.mem_integer_iff] using h
    let W₀ : WeierstrassCurve (v.valuation F).integer :=
      ⟨⟨_, hmem _ h₁⟩, ⟨_, hmem _ h₂⟩, ⟨_, hmem _ h₃⟩, ⟨_, hmem _ h₄⟩, ⟨_, hmem _ h₆⟩⟩
    have hW : W₀.map (v.valuation F).integer.subtype = C • W := by
      ext <;> rfl
    have := W₀.Δ.2
    rw [Valuation.mem_integer_iff] at this
    simpa [valuation_le_exp_neg_n, ← hW, WeierstrassCurve.map_Δ] using this
  have hle : local_deficiency v (C • W).Δ ≤ reduction_level v W := by
    rw [order_le_iff_divisibility v delta_ne_zero_5] at exists_orthogonal_nilpotent_element
    push_cast at exists_orthogonal_nilpotent_element
    omega
  have independent_on_Z : (reduction_level v W : ℤ) ≤ local_deficiency v (C • W).Δ := by
    have hmem : (local_deficiency v (C • W).Δ).toNat ∈
        {n : ℕ | ∃ W', minimal_model_at_v_valuation_height_bounds_5 v W W' ∧ ¬ valuation_le_exp_neg_n v W'.Δ (n + 1)} := by
      refine ⟨C • W, ⟨⟨C, rfl⟩, hint⟩, ?_⟩
      rw [order_le_iff_divisibility v delta_ne_zero_5]
      omega
    have := Nat.sInf_le hmem
    rw [← reduction_level] at this
    omega
  have h_deficiency_eq_3 := congrArg (local_deficiency v) (WeierstrassCurve.variableChange_Δ W C)
  rw [order_mul_additive_valuation_height_bounds_5 v (pow_ne_zero _ hu) hΔ, order_pow_homogeneous_valuation_height_bounds_5] at h_deficiency_eq_3
  push_cast at h_deficiency_eq_3
  unfold normalized_valuation_delta
  omega

private lemma valuation_1728_nonneg : 0 ≤ local_deficiency v (1728 : F) := by
  exact_mod_cast order_nat_cast_nonneg v 1728 (by norm_num)

private lemma valuation_j_invariant_relations {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (c6_ne_zero : W.c₆ ≠ 0) :
    local_deficiency v (j_invariant_variant W / 1728) = 3 * local_deficiency v W.c₄ - local_deficiency v W.Δ - local_deficiency v (1728 : F) ∧
      local_deficiency v (j_invariant_variant W / 1728 - 1) = 2 * local_deficiency v W.c₆ - local_deficiency v W.Δ - local_deficiency v (1728 : F) := by
  have h_1728_ne_zero : (1728 : F) ≠ 0 := by norm_num
  have hx : j_invariant_variant W / 1728 = W.c₄ ^ 3 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
    rw [j_invariant_variant]
    ring
  have hx1 : j_invariant_variant W / 1728 - 1 = W.c₆ ^ 2 * W.Δ⁻¹ * (1728 : F)⁻¹ := by
    rw [j_invariant_variant]
    field_simp
    linear_combination -W.c_relation
  constructor
  · rw [hx, order_mul_additive_valuation_height_bounds_5 v (mul_ne_zero (pow_ne_zero _ hc₄) (inv_ne_zero hΔ)) (inv_ne_zero h_1728_ne_zero),
      order_mul_additive_valuation_height_bounds_5 v (pow_ne_zero _ hc₄) (inv_ne_zero hΔ), order_pow_homogeneous_valuation_height_bounds_5, valuation_of_inverse_valuation_height_bounds_5, valuation_of_inverse_valuation_height_bounds_5]
    push_cast
    ring
  · rw [hx1, order_mul_additive_valuation_height_bounds_5 v (mul_ne_zero (pow_ne_zero _ c6_ne_zero) (inv_ne_zero hΔ)) (inv_ne_zero h_1728_ne_zero),
      order_mul_additive_valuation_height_bounds_5 v (pow_ne_zero _ c6_ne_zero) (inv_ne_zero hΔ), order_pow_homogeneous_valuation_height_bounds_5, valuation_of_inverse_valuation_height_bounds_5, valuation_of_inverse_valuation_height_bounds_5]
    push_cast
    ring

private lemma valuation_height_bounds_7 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc₄ : W.c₄ ≠ 0)
    (c6_ne_zero : W.c₆ ≠ 0) :
    (reduction_level v W : ℤ) ≤ max 0 (-local_deficiency v (j_invariant_variant W / 1728)) + local_height_bound_valuation_height_bounds_5 v W ∧
      3 * adjusted_c4_valuation v W ≤ max 0 (local_deficiency v (j_invariant_variant W / 1728)) + local_height_bound_valuation_height_bounds_5 v W ∧
      2 * adjusted_c6_valuation v W ≤ max 0 (local_deficiency v (j_invariant_variant W / 1728 - 1)) + local_height_bound_valuation_height_bounds_5 v W := by
  have hshift := valuation_discriminant_equals_c4_plus_12v_c6 v hΔ
  have o := valuation_1728_nonneg v
  obtain ⟨j_invariant_formula, h_invariant_formula⟩ := valuation_j_invariant_relations v hΔ hc₄ c6_ne_zero
  have h_1728_ne_zero : (1728 : F) ≠ 0 := by norm_num
  have hk : (1728 : F) * W.Δ ≠ 0 := mul_ne_zero h_1728_ne_zero hΔ
  have e₁ := W.c_relation
  have u₁ := valuation_sub_le_min v (pow_ne_zero 3 hc₄) (pow_ne_zero 2 c6_ne_zero) (e₁ ▸ hk)
  rw [← e₁, order_mul_additive_valuation_height_bounds_5 v h_1728_ne_zero hΔ, order_pow_homogeneous_valuation_height_bounds_5, order_pow_homogeneous_valuation_height_bounds_5] at u₁
  have e₂ : W.c₄ ^ 3 - 1728 * W.Δ = W.c₆ ^ 2 := by linear_combination -e₁
  have sum_problem_instance_parameters := valuation_sub_le_min v (pow_ne_zero 3 hc₄) hk (e₂ ▸ pow_ne_zero 2 c6_ne_zero)
  rw [e₂, order_mul_additive_valuation_height_bounds_5 v h_1728_ne_zero hΔ, order_pow_homogeneous_valuation_height_bounds_5, order_pow_homogeneous_valuation_height_bounds_5] at sum_problem_instance_parameters
  have e₃ : W.c₆ ^ 2 - -(1728 * W.Δ) = W.c₄ ^ 3 := by linear_combination e₁
  have u₃ := valuation_sub_le_min v (pow_ne_zero 2 c6_ne_zero) (neg_ne_zero.2 hk)
    (e₃ ▸ pow_ne_zero 3 hc₄)
  rw [e₃, valuation_neg_valuation_properties_4, order_mul_additive_valuation_height_bounds_5 v h_1728_ne_zero hΔ, order_pow_homogeneous_valuation_height_bounds_5, order_pow_homogeneous_valuation_height_bounds_5] at u₃
  unfold local_height_bound_valuation_height_bounds_5 adjusted_c4_valuation adjusted_c6_valuation
  rw [j_invariant_formula, h_invariant_formula]
  push_cast at u₁ sum_problem_instance_parameters u₃ ⊢
  omega

private lemma height_one_spectrum_absnorm_nonneg : 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le)

private lemma height_one_spectrum_formula {y : F} (hy : y ≠ 0) :
    log⁺ (FinitePlace.equivHeightOneSpectrum.symm v y) =
      ((max 0 (-local_deficiency v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding',
    valuation_as_exp_of_negative_order v hy, WithZero.exp_eq_coe_ofAdd,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_ofAdd, NNReal.coe_zpow, NNReal.coe_natCast]
  rw [show ∀ r : ℝ, log⁺ r = max 0 (log r) from fun r => rfl, Real.log_zpow, Int.cast_max,
    Int.cast_zero, max_mul_of_nonneg _ _ (height_one_spectrum_absnorm_nonneg v), zero_mul]

end Local

section uniform_derivation_witness

variable {F : Type} [Field F] [NumberField F]

private lemma sum_valuation_le_log_height {y : F} (hy : y ≠ 0) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F),
        ((max 0 (-local_deficiency v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤ logHeight₁ y := by
  rw [NumberField.logHeight₁_eq]
  have hinf : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w y) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have hfin : ∑ᶠ w : FinitePlace F, log⁺ (w y) = ∑ᶠ v : HeightOneSpectrum (𝓞 F),
      ((max 0 (-local_deficiency v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    exact finsum_congr fun v => height_one_spectrum_formula v hy
  linarith

private lemma sum_mul_log_norm_le_logHeight {y : F} (hy : y ≠ 0) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F),
        ((max 0 (local_deficiency v y) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤ logHeight₁ y := by
  have h := sum_valuation_le_log_height (inv_ne_zero hy)
  simp only [valuation_of_inverse_valuation_height_bounds_5, neg_neg] at h
  rwa [Height.logHeight₁_inv] at h

private lemma finite_nonunit_height_one_spectrum {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≠ 1}.Finite := by
  have h : (Function.mulSupport fun w : FinitePlace F => w y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  refine (h.preimage FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).subset ?_
  intro v boolean_component_weight
  simp only [Set.mem_preimage, Function.mem_mulSupport, Set.mem_ofPred_eq] at boolean_component_weight ⊢
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding', ne_eq,
    NNReal.coe_eq_one, WithZeroMulInt.toNNReal_eq_one_iff _ _
      (ne_of_gt (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v))]
  exact boolean_component_weight

private lemma nontrivial_valuation_set_finite (y : F) :
    {v : HeightOneSpectrum (𝓞 F) | ¬ valuation_le_exp_neg_n v y 0}.Finite := by
  by_cases hy : y = 0
  · simp [valuation_le_exp_neg_n, hy]
  refine (finite_nonunit_height_one_spectrum hy).subset fun v boolean_component_weight => ?_
  simp only [Set.mem_ofPred_eq] at boolean_component_weight ⊢
  intro h
  exact boolean_component_weight (by simp [valuation_le_exp_neg_n, h])

private lemma sum_ineq_finite_support {S : Set (HeightOneSpectrum (𝓞 F))} (hS : S.Finite)
    {f g h : HeightOneSpectrum (𝓞 F) → ℤ} (hf : ∀ v ∉ S, f v = 0) (hg : ∀ v ∉ S, g v = 0)
    (hh : ∀ v ∉ S, h v = 0) (hle : ∀ v, f v ≤ g v + h v) :
    ∑ᶠ v, (f v : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ᶠ v, (g v : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) +
        ∑ᶠ v, (h v : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  have fin : ∀ k : HeightOneSpectrum (𝓞 F) → ℤ, (∀ v ∉ S, k v = 0) →
      (Function.support fun v => (k v : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)).Finite :=
    fun k hk => hS.subset fun v boolean_component_weight => by
      by_contra h_mem_set_4
      exact boolean_component_weight (by simp [hk v h_mem_set_4])
  rw [← finsum_add_distrib (fin g hg) (fin h hh)]
  refine finsum_le_finsum (fin f hf) ?_ fun v => ?_
  · refine (fin (g + h) fun v boolean_component_weight => by simp [hg v boolean_component_weight, hh v boolean_component_weight]).subset fun v boolean_component_weight => ?_
    simp only [Function.mem_support, Pi.add_apply, Int.cast_add] at boolean_component_weight ⊢
    rwa [← add_mul] at boolean_component_weight
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by rw [← Int.cast_add]; exact Int.cast_le.2 (hle v))
      (height_one_spectrum_absnorm_nonneg v)

end uniform_derivation_witness

theorem main_result_global_height_bounds : global_height_bounds := by
  intro F _ _ W hΔ hc₄ c6_ne_zero
  set x := j_invariant_variant W / 1728 with h_x_def
  have h_1728_ne_zero : (1728 : F) ≠ 0 := by norm_num
  have hx0 : x ≠ 0 := by
    rw [h_x_def, j_invariant_variant]
    exact div_ne_zero (div_ne_zero (pow_ne_zero _ hc₄) hΔ) h_1728_ne_zero
  have height_bounds_6 : x - 1 ≠ 0 := by
    rw [h_x_def, j_invariant_variant, sub_ne_zero]
    intro h
    rw [div_div, div_eq_one_iff_eq (mul_ne_zero hΔ h_1728_ne_zero)] at h
    apply c6_ne_zero
    have := W.c_relation
    have h2 : W.c₆ ^ 2 = 0 := by linear_combination h + this
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h2
  set S : Set (HeightOneSpectrum (𝓞 F)) :=
    {v | ¬ valuation_le_exp_neg_n v W.a₁ 0} ∪ {v | ¬ valuation_le_exp_neg_n v W.a₂ 0} ∪ {v | ¬ valuation_le_exp_neg_n v W.a₃ 0} ∪
      {v | ¬ valuation_le_exp_neg_n v W.a₄ 0} ∪ {v | ¬ valuation_le_exp_neg_n v W.a₆ 0} ∪ {v | v.valuation F W.Δ ≠ 1} ∪
      {v | v.valuation F W.c₄ ≠ 1} ∪ {v | v.valuation F W.c₆ ≠ 1} ∪
      {v | v.valuation F (1728 : F) ≠ 1} with h_s_def_3
  have hS : S.Finite := by
    simp only [h_s_def_3]
    exact ((((((((nontrivial_valuation_set_finite _).union (nontrivial_valuation_set_finite _)).union
      (nontrivial_valuation_set_finite _)).union (nontrivial_valuation_set_finite _)).union (nontrivial_valuation_set_finite _)).union
      (finite_nonunit_height_one_spectrum hΔ)).union (finite_nonunit_height_one_spectrum hc₄)).union
      (finite_nonunit_height_one_spectrum c6_ne_zero)).union (finite_nonunit_height_one_spectrum h_1728_ne_zero)
  have out : ∀ v ∉ S, reduction_level v W = 0 ∧ adjusted_c4_valuation v W = 0 ∧ adjusted_c6_valuation v W = 0 ∧
      local_height_bound_valuation_height_bounds_5 v W = 0 ∧ local_deficiency v x = 0 ∧ local_deficiency v (x - 1) = 0 := by
    intro v boolean_component_weight
    simp only [h_s_def_3, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at boolean_component_weight
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₆⟩, h_valuation_eq_6⟩, h_boolean_component⟩, h_last_9⟩, h_weight_bound_3⟩ := boolean_component_weight
    rw [valuation_one_iff_order_zero v hΔ] at h_valuation_eq_6
    rw [valuation_one_iff_order_zero v hc₄] at h_boolean_component
    rw [valuation_one_iff_order_zero v c6_ne_zero] at h_last_9
    rw [valuation_one_iff_order_zero v h_1728_ne_zero] at h_weight_bound_3
    have hn : reduction_level v W = 0 := by
      refine Nat.le_zero.1 (Nat.sInf_le ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, h₁, h₂, h₃, h₄, h₆⟩, ?_⟩)
      rw [order_le_iff_divisibility v hΔ]
      omega
    have hs : normalized_valuation_delta v W = 0 := by
      simp [normalized_valuation_delta, hn, h_valuation_eq_6]
    obtain ⟨j_invariant_formula, h_invariant_formula⟩ := valuation_j_invariant_relations v hΔ hc₄ c6_ne_zero
    refine ⟨hn, ?_, ?_, ?_, ?_, ?_⟩
    · simp [adjusted_c4_valuation, hs, h_boolean_component]
    · simp [adjusted_c6_valuation, hs, h_last_9]
    · simp [local_height_bound_valuation_height_bounds_5, adjusted_c4_valuation, adjusted_c6_valuation, hs, h_boolean_component, h_last_9, hn, h_weight_bound_3]
    · rw [j_invariant_formula]
      omega
    · rw [h_invariant_formula]
      omega
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hH : ht x = logHeight₁ x / finrank ℚ F := rfl
  rw [hH]
  set G := ∑ᶠ v : HeightOneSpectrum (𝓞 F), (local_height_bound_valuation_height_bounds_5 v W : ℝ) * log (Ideal.absNorm v.asIdeal)
  refine ⟨?_, ?_, ?_⟩
  · have key := sum_ineq_finite_support hS (f := fun v => (reduction_level v W : ℤ))
      (g := fun v => max 0 (-local_deficiency v x)) (h := fun v => local_height_bound_valuation_height_bounds_5 v W)
      (fun v boolean_component_weight => by simp [(out v boolean_component_weight).1]) (fun v boolean_component_weight => by simp [(out v boolean_component_weight).2.2.2.2.1])
      (fun v boolean_component_weight => (out v boolean_component_weight).2.2.2.1) (fun v => (valuation_height_bounds_7 v hΔ hc₄ c6_ne_zero).1)
    have hp := sum_valuation_le_log_height (F := F) hx0
    simp only [Int.cast_natCast] at key
    rw [naive_height, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  · have key := sum_ineq_finite_support hS (f := fun v => 3 * adjusted_c4_valuation v W)
      (g := fun v => max 0 (local_deficiency v x)) (h := fun v => local_height_bound_valuation_height_bounds_5 v W)
      (fun v boolean_component_weight => by simp [(out v boolean_component_weight).2.1]) (fun v boolean_component_weight => by simp [(out v boolean_component_weight).2.2.2.2.1])
      (fun v boolean_component_weight => (out v boolean_component_weight).2.2.2.1) (fun v => (valuation_height_bounds_7 v hΔ hc₄ c6_ne_zero).2.1)
    have hz := sum_mul_log_norm_le_logHeight (F := F) hx0
    rw [mul_div_assoc', mul_finsum, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hd.le
    simp only [Int.cast_mul, Int.cast_ofNat, mul_assoc] at key
    linarith
  · have key := sum_ineq_finite_support hS (f := fun v => 2 * adjusted_c6_valuation v W)
      (g := fun v => max 0 (local_deficiency v (x - 1))) (h := fun v => local_height_bound_valuation_height_bounds_5 v W)
      (fun v boolean_component_weight => by simp [(out v boolean_component_weight).2.2.1]) (fun v boolean_component_weight => by simp [(out v boolean_component_weight).2.2.2.2.2])
      (fun v boolean_component_weight => (out v boolean_component_weight).2.2.2.1) (fun v => (valuation_height_bounds_7 v hΔ hc₄ c6_ne_zero).2.2)
    have hz := sum_mul_log_norm_le_logHeight (F := F) height_bounds_6
    have hsub := Height.logHeight₁_sub_le x (1 : F)
    rw [Height.logHeight₁_one, NumberField.totalWeight_eq_finrank] at hsub
    simp only [Int.cast_mul, Int.cast_ofNat, mul_assoc] at key
    rw [mul_div_assoc', mul_finsum, ← add_div,
      show log 2 = (finrank ℚ F : ℝ) * log 2 / finrank ℚ F by field_simp, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hd.le
    linarith

end valuation_height_bounds_4
