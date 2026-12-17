module
public import Proofs.cusp_form_integral_decay

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma T_power_j_re_shift (τ : ℍ) (j : ℕ) : (ModularGroup.T ^ j • τ).re = τ.re + j := by
  rw [← zpow_natCast, ModularGroup.re_T_zpow_smul]
  simp

private lemma T_power_j_im_fixed (τ : ℍ) (j : ℕ) : (ModularGroup.T ^ j • τ).im = τ.im := by
  rw [← zpow_natCast, ModularGroup.im_T_zpow_smul]

private lemma fundamental_strip_T_translate (j : ℕ) (Y : ℝ) :
    (fun τ ↦ (ModularGroup.T ^ j) • τ) '' horizon_strip_region 1 Y =
      {τ : ℍ | (j : ℝ) ≤ τ.re ∧ τ.re < j + 1 ∧ Y ≤ τ.im} := by
  ext τ
  constructor
  · rintro ⟨σ, ⟨h0, h1, h2⟩, rfl⟩
    simp only [Set.mem_ofPred_eq, T_power_j_re_shift, T_power_j_im_fixed]
    exact ⟨by linarith, by linarith, h2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨ModularGroup.T ^ (-(j : ℤ)) • τ, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [ModularGroup.re_T_zpow_smul]
      push_cast
      linarith
    · rw [ModularGroup.re_T_zpow_smul]
      push_cast
      linarith
    · rwa [ModularGroup.im_T_zpow_smul]
    · simp only [smul_smul, ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero, one_smul]

private lemma fundamental_strip_decomposition (M : ℕ) (Y : ℝ) :
    horizon_strip_region M Y = ⋃ j ∈ Finset.range M, (fun τ ↦ (ModularGroup.T ^ j) • τ) '' horizon_strip_region 1 Y := by
  simp only [fundamental_strip_T_translate]
  ext τ
  simp only [horizon_strip_region, Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨⌊τ.re⌋₊, (Nat.floor_lt h0).2 h1, Nat.floor_le h0, Nat.lt_floor_add_one _, h2⟩
  · rintro ⟨j, hj, h0, h1, h2⟩
    have hM : (j : ℝ) + 1 ≤ M := by exact_mod_cast hj
    exact ⟨(Nat.cast_nonneg j).trans h0, by linarith, h2⟩

private lemma T_translate_strip_measurable (j : ℕ) (Y : ℝ) :
    MeasurableSet (((↑) : ℍ → ℂ) '' ((fun τ ↦ (ModularGroup.T ^ j) • τ) '' horizon_strip_region 1 Y)) := by
  have e : ((↑) : ℍ → ℂ) '' {τ : ℍ | (j : ℝ) ≤ τ.re ∧ τ.re < j + 1 ∧ Y ≤ τ.im} =
      {z : ℂ | 0 < z.im ∧ (j : ℝ) ≤ z.re ∧ z.re < j + 1 ∧ Y ≤ z.im} := by
    ext z
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨τ.im_pos, hτ⟩
    · rintro ⟨hz, hp⟩
      exact ⟨⟨z, hz⟩, hp, rfl⟩
  rw [fundamental_strip_T_translate, e]
  exact (measurableSet_lt measurable_const Complex.continuous_im.measurable).inter
    ((measurableSet_le measurable_const Complex.continuous_re.measurable).inter
      ((measurableSet_lt Complex.continuous_re.measurable measurable_const).inter
        (measurableSet_le measurable_const Complex.continuous_im.measurable)))

private lemma T_translate_strips_pairwise_disjoint (M : ℕ) (Y : ℝ) :
    Set.PairwiseDisjoint (↑(Finset.range M))
      (fun j : ℕ ↦ ((↑) : ℍ → ℂ) '' ((fun τ ↦ (ModularGroup.T ^ j) • τ) '' horizon_strip_region 1 Y)) := by
  intro i _ j _ hij
  refine (Set.disjoint_image_iff UpperHalfPlane.coe_injective).2 ?_
  rw [fundamental_strip_T_translate, fundamental_strip_T_translate, Set.disjoint_left]
  rintro τ ⟨kernel_preservation_bounded_height_polynomials_and_eigenform_exi, hi1, -⟩ ⟨hj0, hj1, -⟩
  have a : (i : ℝ) < j + 1 := kernel_preservation_bounded_height_polynomials_and_eigenform_exi.trans_lt hj1
  have b : (j : ℝ) < i + 1 := hj0.trans_lt hi1
  have a' : i < j + 1 := by exact_mod_cast a
  have b' : j < i + 1 := by exact_mod_cast b
  exact hij (by omega)

theorem integral_strip_decomposition (g : ℍ → ℂ) (M : ℕ) (Y : ℝ) :
    squared_norm_integral g (horizon_strip_region M Y) =
      ∑ j ∈ Finset.range M, squared_norm_integral g ((fun τ ↦ (ModularGroup.T ^ j) • τ) '' horizon_strip_region 1 Y) := by
  unfold squared_norm_integral
  rw [fundamental_strip_decomposition, Set.image_iUnion₂]
  exact lintegral_biUnion_finset (T_translate_strips_pairwise_disjoint M Y)
    (fun j _ ↦ T_translate_strip_measurable j Y) _

end valuation_height_bounds_4
