module

public import Proofs.weierstrass_torsion_height

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma withzero_exp_neg_one_le_one {x : WithZero (Multiplicative ℤ)}
    (h : WithZero.exp (-1) < x) : 1 ≤ x := by
  have hx : x ≠ 0 := ne_zero_of_lt h
  rw [← WithZero.exp_zero, ← WithZero.le_log_iff_exp_le hx]
  have := (WithZero.lt_log_iff_exp_lt hx).2 h
  omega

private lemma height_one_spectrum_absnorm_nonneg (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_natCast_nonneg _

private lemma weierstrass_tame_valuation_zero (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (h₁ : v.valuation F W.a₁ ≤ 1) (h₂ : v.valuation F W.a₂ ≤ 1)
    (h₃ : v.valuation F W.a₃ ≤ 1) (h₄ : v.valuation F W.a₄ ≤ 1) (h₆ : v.valuation F W.a₆ ≤ 1)
    (hinv : v.valuation F W.Δ⁻¹ ≤ 1) : kodaira_type_indicator v W = 0 := by
  have exists_orthogonal_nilpotent_element : reduction_level v W = 0 := by
    refine Nat.sInf_eq_zero.2 (Or.inl ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, ?_⟩, ?_⟩)
    · simp only [minimal_at_v, valuation_le_exp_neg_n, Nat.cast_zero, neg_zero, WithZero.exp_zero]
      exact ⟨h₁, h₂, h₃, h₄, h₆⟩
    · have hpos : 0 < v.valuation F W.Δ := by
        rw [pos_iff_ne_zero, Valuation.ne_zero_iff]
        exact hΔ
      rw [map_inv₀, inv_le_one₀ hpos] at hinv
      simp only [valuation_le_exp_neg_n, not_le]
      exact lt_of_lt_of_le (by simp) hinv
  simp [kodaira_type_indicator, exists_orthogonal_nilpotent_element]

private lemma conductor_one_implies_j_invariant_large (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (h : kodaira_type_indicator v W = 1) : 1 < v.valuation F (j_invariant_variant W) := by
  have exists_orthogonal_nilpotent_element : reduction_level v W ≠ 0 := by
    intro h0
    simp [kodaira_type_indicator, h0] at h
  obtain ⟨W', ⟨⟨C, rfl⟩, hint⟩, -, hc₄⟩ : ∃ W', minimal_model_at_v_valuation_height_bounds_5 v W W' ∧
      ¬ valuation_le_exp_neg_n v W'.Δ (reduction_level v W + 1) ∧ ¬ valuation_le_exp_neg_n v W'.c₄ 1 := by
    by_contra kernel_nonzero
    simp [kodaira_type_indicator, exists_orthogonal_nilpotent_element, kernel_nonzero] at h
  have log_height_division_bound : valuation_le_exp_neg_n v (C • W).Δ 1 := by
    by_contra hnd
    exact exists_orthogonal_nilpotent_element (Nat.sInf_eq_zero.2 (Or.inl ⟨C • W, ⟨⟨C, rfl⟩, hint⟩, by simpa using hnd⟩))
  have delta_ne_zero_4 : (C • W).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (by simp) hΔ
  have hj : j_invariant_variant W = (C • W).c₄ ^ 3 / (C • W).Δ := by
    rw [j_invariant_variant, variableChange_c₄, variableChange_Δ]
    field_simp
  have hc : 1 ≤ v.valuation F (C • W).c₄ :=
    withzero_exp_neg_one_le_one (by simpa [valuation_le_exp_neg_n] using hc₄)
  rw [hj, map_div₀, map_pow, lt_div_iff₀ ((Valuation.pos_iff _).2 delta_ne_zero_4), one_mul]
  calc v.valuation F (C • W).Δ ≤ WithZero.exp (-1) := by simpa [valuation_le_exp_neg_n] using log_height_division_bound
    _ < 1 := by simp
    _ ≤ v.valuation F (C • W).c₄ ^ 3 := one_le_pow₀ hc

private lemma conductor_exponent_bound (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    (kodaira_type_indicator v W : ℝ) ≤ (if 1 < v.valuation F (j_invariant_variant W) then 1 else 0) +
      2 * (if kodaira_type_indicator v W = 2 then 1 else 0) := by
  have hle : kodaira_type_indicator v W ≤ 2 := by
    unfold kodaira_type_indicator
    split_ifs <;> omega
  rcases (by omega : kodaira_type_indicator v W = 0 ∨ kodaira_type_indicator v W = 1 ∨ kodaira_type_indicator v W = 2) with h | h | h
  · rw [h]
    split_ifs <;> norm_num
  · simp only [h, conductor_one_implies_j_invariant_large v W hΔ h, ↓reduceIte]
    norm_num
  · simp only [h, ↓reduceIte]
    split_ifs <;> norm_num

theorem scalar_matrix_height_decomposition_bound : height_decomposition_bound_valuation_height_bounds_5 := by
  intro F _ _ W hΔ
  set L : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have hL : ∀ v, 0 ≤ L v := fun v => height_one_spectrum_absnorm_nonneg v
  have bound_add_diophantine_approximation_bounds_7 : 0 ≤ curve_conductor_height W :=
    div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => hL v) (Nat.cast_nonneg _)
  refine ⟨?_, bound_add_diophantine_approximation_bounds_7⟩
  let S : Set (HeightOneSpectrum (𝓞 F)) :=
    HeightOneSpectrum.Support (𝓞 F) W.a₁ ∪ HeightOneSpectrum.Support (𝓞 F) W.a₂ ∪
      HeightOneSpectrum.Support (𝓞 F) W.a₃ ∪ HeightOneSpectrum.Support (𝓞 F) W.a₄ ∪
      HeightOneSpectrum.Support (𝓞 F) W.a₆ ∪ HeightOneSpectrum.Support (𝓞 F) W.Δ⁻¹ ∪
      HeightOneSpectrum.Support (𝓞 F) (j_invariant_variant W)
  have hS : S.Finite := by
    simp only [S]
    repeat' apply Set.Finite.union
    all_goals exact HeightOneSpectrum.Support.finite _ _
  have h_nilpotent_2 : ∀ v ∉ S, kodaira_type_indicator v W = 0 := by
    intro v boolean_component_weight
    simp only [S, Set.mem_union, HeightOneSpectrum.Support, Set.mem_ofPred_eq, not_or,
      not_lt] at boolean_component_weight
    obtain ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₆⟩, hinv⟩, -⟩ := boolean_component_weight
    exact weierstrass_tame_valuation_zero v W hΔ h₁ h₂ h₃ h₄ h₆ hinv
  have degree_bound_eq_2 : ∀ v ∉ S, ¬ 1 < v.valuation F (j_invariant_variant W) := fun v boolean_component_weight h =>
    boolean_component_weight (Set.mem_union_right _ h)
  have e₁ : ∑ᶠ v, (kodaira_type_indicator v W : ℝ) * L v = ∑ v ∈ hS.toFinset, (kodaira_type_indicator v W : ℝ) * L v := by
    refine finsum_eq_sum_of_support_subset _ fun v boolean_component_weight => ?_
    rw [Set.Finite.coe_toFinset]
    by_contra h
    simp [h_nilpotent_2 v h] at boolean_component_weight
  have e₂ : ∑ᶠ (v) (_ : 1 < v.valuation F (j_invariant_variant W)), L v =
      ∑ v ∈ hS.toFinset, if 1 < v.valuation F (j_invariant_variant W) then L v else 0 := by
    simp only [finsum_eq_if]
    refine finsum_eq_sum_of_support_subset _ fun v boolean_component_weight => ?_
    rw [Set.Finite.coe_toFinset]
    by_contra h
    simp [degree_bound_eq_2 v h] at boolean_component_weight
  have e₃ : ∑ᶠ (v) (_ : kodaira_type_indicator v W = 2), L v =
      ∑ v ∈ hS.toFinset, if kodaira_type_indicator v W = 2 then L v else 0 := by
    simp only [finsum_eq_if]
    refine finsum_eq_sum_of_support_subset _ fun v boolean_component_weight => ?_
    rw [Set.Finite.coe_toFinset]
    by_contra h
    simp [h_nilpotent_2 v h] at boolean_component_weight
  simp only [conductor_height_valuation_height_bounds_5, j_point_height, curve_conductor_height]
  rw [e₁, e₂, e₃, mul_div_assoc', ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => ?_) (Nat.cast_nonneg _)
  calc (kodaira_type_indicator v W : ℝ) * L v ≤ ((if 1 < v.valuation F (j_invariant_variant W) then 1 else 0) +
      2 * (if kodaira_type_indicator v W = 2 then 1 else 0)) * L v :=
        mul_le_mul_of_nonneg_right (conductor_exponent_bound v W hΔ) (hL v)
    _ = _ := by split_ifs <;> ring

end valuation_height_bounds_4
