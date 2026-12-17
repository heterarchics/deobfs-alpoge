module
public import Proofs.cusp_form_integral_decay

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real MeasureTheory UpperHalfPlane ModularGroup
open scoped MatrixGroups ModularForm ENNReal

theorem modular_integral_definition (g : ℍ → ℂ) (s : Set ℍ) :
    squared_norm_integral g s = ∫⁻ τ in s, ‖g τ‖ₑ ^ 2 ∂(volume.comap UpperHalfPlane.coe) := by
  have hμ : (volume : Measure ℂ).restrict (((↑) : ℍ → ℂ) '' s) =
      ((volume.comap UpperHalfPlane.coe).restrict s).map UpperHalfPlane.coe := by
    rw [← Measure.restrict_restrict_of_subset (Set.image_subset_range _ _),
      ← measurableEmbedding_coe.map_comap, measurableEmbedding_coe.restrict_map,
      Set.preimage_image_eq _ measurableEmbedding_coe.injective]
  rw [squared_norm_integral, hμ, measurableEmbedding_coe.lintegral_map]
  simp only [ofComplex_apply]

private lemma measurable_t_power_action (n : ℤ) : Measurable fun τ : ℍ => T ^ n • τ := by
  rw [← measurableEmbedding_coe.measurable_comp_iff]
  have h : (UpperHalfPlane.coe ∘ fun τ : ℍ => T ^ n • τ) = fun τ : ℍ => (τ : ℂ) + n :=
    funext fun τ => coe_T_zpow_smul_eq τ
  rw [h]
  exact measurable_coe.add_const _

private lemma measurable_embedding_t_power_action (n : ℤ) :
    MeasurableEmbedding fun τ : ℍ => T ^ n • τ := by
  refine MeasurableEmbedding.of_measurable_inverse (g := fun τ : ℍ => T ^ (-n) • τ)
    (measurable_t_power_action n) ?_ (measurable_t_power_action (-n)) ?_
  · have : Set.range (fun τ : ℍ => T ^ n • τ) = Set.univ :=
      Set.range_eq_univ.2 fun σ => ⟨T ^ (-n) • σ, by simp [smul_smul]⟩
    rw [this]
    exact MeasurableSet.univ
  · intro τ
    simp [smul_smul]

private lemma measure_preserving_t_power_action (n : ℤ) :
    MeasurePreserving (fun τ : ℍ => T ^ n • τ) (volume.comap UpperHalfPlane.coe)
      (volume.comap UpperHalfPlane.coe) := by
  refine ⟨measurable_t_power_action n, ?_⟩
  ext A hA
  rw [Measure.map_apply (measurable_t_power_action n) hA, measurableEmbedding_coe.comap_apply,
    measurableEmbedding_coe.comap_apply]
  have h_set_eq_singleton : ((↑) : ℍ → ℂ) '' ((fun τ : ℍ => T ^ n • τ) ⁻¹' A) =
      (fun z : ℂ => z + n) ⁻¹' (((↑) : ℍ → ℂ) '' A) := by
    ext z
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨T ^ n • τ, hτ, coe_T_zpow_smul_eq τ⟩
    · rintro ⟨σ, hσ, hz⟩
      have hasFDeriv_im_of_hasDerivAt : 0 < z.im := by
        have := σ.im_pos
        rw [← coe_im, hz] at this
        simpa using this
      refine ⟨⟨z, hasFDeriv_im_of_hasDerivAt⟩, ?_, rfl⟩
      show T ^ n • (⟨z, hasFDeriv_im_of_hasDerivAt⟩ : ℍ) ∈ A
      have heq : T ^ n • (⟨z, hasFDeriv_im_of_hasDerivAt⟩ : ℍ) = σ := by
        apply UpperHalfPlane.ext
        rw [coe_T_zpow_smul_eq, hz]
      rw [heq]
      exact hσ
  rw [h_set_eq_singleton, measure_preimage_add_right]

private lemma t_invariant_function_t_power (g : ℍ → ℂ) (hg : ∀ τ : ℍ, g (T • τ) = g τ) (n : ℤ) (τ : ℍ) :
    g (T ^ n • τ) = g τ := by
  induction n using Int.induction_on generalizing τ with
  | zero => simp
  | succ k ih => rw [zpow_add_one, mul_smul, ih, hg]
  | pred k ih =>
    rw [zpow_sub_one, mul_smul, ih, ← hg (T⁻¹ • τ), smul_inv_smul]

theorem modular_integral_t_power_image_eq (g : ℍ → ℂ) (hg : ∀ τ : ℍ, g (T • τ) = g τ) (n : ℤ) (s : Set ℍ) :
    squared_norm_integral g ((fun τ => T ^ n • τ) '' s) = squared_norm_integral g s := by
  rw [modular_integral_definition, modular_integral_definition,
    ← (measure_preserving_t_power_action n).setLIntegral_comp_emb (measurable_embedding_t_power_action n)]
  simp only [t_invariant_function_t_power g hg n]

end valuation_height_bounds_4
