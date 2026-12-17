module
public import Proofs.cusp_form_integral_decay

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma image_of_upper_half_plane_set (p : ℂ → Prop) :
    ((↑) : ℍ → ℂ) '' {τ : ℍ | p τ} = {z : ℂ | 0 < z.im ∧ p z} := by
  ext z
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨τ.im_pos, hτ⟩
  · rintro ⟨hz, hp⟩
    exact ⟨⟨z, hz⟩, hp, rfl⟩

theorem measurable_set_upper_half_plane_image (h Y : ℝ) :
    MeasurableSet (((↑) : ℍ → ℂ) '' horizon_strip_region h Y) := by
  have e := image_of_upper_half_plane_set (fun z : ℂ ↦ 0 ≤ z.re ∧ z.re < h ∧ Y ≤ z.im)
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at e
  rw [horizon_strip_region, e]
  refine (measurableSet_lt measurable_const Complex.continuous_im.measurable).inter
    ((measurableSet_le measurable_const Complex.continuous_re.measurable).inter
      ((measurableSet_lt Complex.continuous_re.measurable measurable_const).inter
        (measurableSet_le measurable_const Complex.continuous_im.measurable)))

theorem modular_group_fd_image_measurable : MeasurableSet (((↑) : ℍ → ℂ) '' ModularGroup.fd) := by
  have e := image_of_upper_half_plane_set (fun z : ℂ ↦ 1 ≤ Complex.normSq z ∧ |z.re| ≤ 1 / 2)
  simp only [UpperHalfPlane.coe_re] at e
  rw [ModularGroup.fd, e]
  refine (measurableSet_lt measurable_const Complex.continuous_im.measurable).inter
    ((measurableSet_le measurable_const Complex.continuous_normSq.measurable).inter
      (measurableSet_le (continuous_abs.comp Complex.continuous_re).measurable measurable_const))

theorem subset_mono (g : ℍ → ℂ) {s t : Set ℍ} (hst : s ⊆ t) : squared_norm_integral g s ≤ squared_norm_integral g t :=
  lintegral_mono_set (Set.image_mono hst)

theorem outerMeasure_union_subadditive (g : ℍ → ℂ) (s t : Set ℍ) :
    squared_norm_integral g (s ∪ t) ≤ squared_norm_integral g s + squared_norm_integral g t := by
  unfold squared_norm_integral
  rw [Set.image_union]
  exact lintegral_union_le _ _ _

theorem fundamentalDomain_covered_by_strip (Y : ℝ) :
    ModularGroup.fd ∩ {τ | Y ≤ τ.im} ⊆
      horizon_strip_region 1 Y ∪ (fun τ ↦ ModularGroup.T⁻¹ • τ) '' horizon_strip_region 1 Y := by
  rintro τ ⟨⟨-, hasFDeriv_re_of_hasDerivAt⟩, (hY : Y ≤ τ.im)⟩
  rw [abs_le] at hasFDeriv_re_of_hasDerivAt
  rcases le_or_gt 0 τ.re with h0 | h0
  · exact Or.inl ⟨h0, by linarith, hY⟩
  · refine Or.inr ⟨ModularGroup.T • τ, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩ <;>
        simp only [ModularGroup.re_T_smul, ModularGroup.im_T_smul] <;> linarith
    · simp only [inv_smul_smul]

theorem fundamentalDomain_im_lower_bound : ModularGroup.fd ⊆ {τ | 1 / 2 ≤ τ.im} := by
  intro τ hτ
  have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  have hpos := τ.im_pos
  show 1 / 2 ≤ τ.im
  nlinarith

theorem strip_covered_by_fundamentalDomain : horizon_strip_region 1 1 ⊆ ModularGroup.fd ∪ (fun τ ↦ ModularGroup.T • τ) '' ModularGroup.fd := by
  rintro τ ⟨h0, h1, hasFDeriv_im_of_hasDerivAt⟩
  rcases le_or_gt τ.re (1 / 2) with hh | hh
  · refine Or.inl ⟨?_, ?_⟩
    · rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
      nlinarith
    · rw [abs_le]
      constructor <;> linarith
  · refine Or.inr ⟨ModularGroup.T⁻¹ • τ, ⟨?_, ?_⟩, ?_⟩
    · rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
        ModularGroup.re_T_inv_smul, ModularGroup.im_T_inv_smul]
      nlinarith
    · rw [ModularGroup.re_T_inv_smul, abs_le]
      constructor <;> linarith
    · simp only [smul_inv_smul]

end valuation_height_bounds_4
