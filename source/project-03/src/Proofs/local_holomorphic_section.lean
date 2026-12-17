module
public import Proofs.smooth_function_subalgebra
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

noncomputable section

namespace bounded_height_framework.ring_localization_derivation

theorem smooth_function_subalgebra_ring_localization_derivation.local_section_for_open_cover {ι : Type} [Fintype ι] [DecidableEq ι] {U : TopologicalSpace.Opens (ι → ℂ)}
    (f : ι → smooth_function_subalgebra_ring_localization_derivation U) (x₀ : U) (h : (smooth_function_subalgebra_ring_localization_derivation.det_ratio_def f).1 x₀ ≠ 0) :
    ∃ (r : ℝ) (ψ : (ι → ℂ) → ι → ℂ), 0 < r ∧ DifferentiableOn ℂ ψ (Metric.ball (fun i => (f i).1 x₀) r) ∧
      ψ (fun i => (f i).1 x₀) = x₀.1 ∧ ∀ v ∈ Metric.ball (fun i => (f i).1 x₀) r,
        ∃ boolean_component_weight : ψ v ∈ U, ∀ i, (f i).1 ⟨ψ v, boolean_component_weight⟩ = v i := by
  let F : (ι → ℂ) → ι → ℂ := fun x i => smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension (f i) x
  have h_main_13 : ContDiffOn ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) F U := contDiffOn_pi.2 fun i => smooth_function_subalgebra_ring_localization_derivation.extend_contDiff (f i)
  have spectrum_map_composition_2 : ContDiffAt ℂ 1 F x₀ := (h_main_13.contDiffAt (U.isOpen.mem_nhds x₀.2)).of_le (by exact_mod_cast le_top)
  have hdiff : ∀ i, DifferentiableAt ℂ (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension (f i)) x₀ :=
    fun i => smooth_function_subalgebra_ring_localization_derivation.extend_differentiable (f i) x₀.2
  have det_bound_divisibility : LinearMap.det (fderiv ℂ F x₀ : (ι → ℂ) →ₗ[ℂ] ι → ℂ) ≠ 0 := by
    rw [smooth_function_subalgebra_ring_localization_derivation.wronskian_determinant_eval] at h
    rw [← LinearMap.det_toMatrix']
    convert h using 2
    ext s t
    simp [LinearMap.toMatrix'_apply, F, fderiv_pi hdiff]
  let e : (ι → ℂ) ≃L[ℂ] ι → ℂ := (LinearMap.equivOfDetNeZero _ det_bound_divisibility).toContinuousLinearEquiv
  have he : (e : (ι → ℂ) →L[ℂ] ι → ℂ) = fderiv ℂ F x₀ := rfl
  have hF' : HasFDerivAt F (e : (ι → ℂ) →L[ℂ] ι → ℂ) x₀ := by
    rw [he]
    exact (spectrum_map_composition_2.differentiableAt one_ne_zero).hasFDerivAt
  have hs : HasStrictFDerivAt F (e : (ι → ℂ) →L[ℂ] ι → ℂ) x₀ := spectrum_map_composition_2.hasStrictFDerivAt' hF' one_ne_zero
  have h_cont_diff_local_inverse : ContDiffAt ℂ 1 (hs.localInverse F e x₀) (F x₀) := spectrum_map_composition_2.to_localInverse hF' one_ne_zero
  have hx₀ : F x₀ = fun i => (f i).1 x₀ := funext fun i => smooth_function_subalgebra_ring_localization_derivation.extend_coe_x (f i) x₀
  have hU : hs.localInverse F e x₀ ⁻¹' U ∈ nhds (F x₀) := by
    apply hs.localInverse_continuousAt.preimage_mem_nhds
    rw [hs.localInverse_apply_image]
    exact U.isOpen.mem_nhds x₀.2
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ y in nhds (F x₀), DifferentiableAt ℂ (hs.localInverse F e x₀) y ∧
      hs.localInverse F e x₀ y ∈ U ∧ F (hs.localInverse F e x₀ y) = y := by
    filter_upwards [h_cont_diff_local_inverse.eventually (by simp), hs.eventually_right_inverse, hU] with y h₁ h₂ h₃
    exact ⟨h₁.differentiableAt one_ne_zero, h₃, h₂⟩
  rw [hx₀] at homogeneous_form_eval_diophantine_approximation_main_2
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 homogeneous_form_eval_diophantine_approximation_main_2
  refine ⟨r, hs.localInverse F e x₀, hr, fun y hy => (hball y hy).1.differentiableWithinAt, ?_,
    fun v boolean_component_weight => ⟨(hball v boolean_component_weight).2.1, fun i => ?_⟩⟩
  · rw [← hx₀]
    exact hs.localInverse_apply_image
  · rw [← smooth_function_subalgebra_ring_localization_derivation.extend_coe_x]
    exact congrFun (hball v boolean_component_weight).2.2 i

end bounded_height_framework.ring_localization_derivation
