import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex ContinuousLinearMap
open scoped ContDiff Convolution

namespace bounded_height_framework.main_multivariable_approximation.convolution_smoothness_integrability

variable {n : ℕ} {ρ : complex_vector_main_multivariable_approximation n → ℝ} {f : complex_vector_main_multivariable_approximation n → ℂ}

theorem convolution_kernel_integrable (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (y : complex_vector_main_multivariable_approximation n) :
    compact_support_test_function univ (fun x => ((ρ (y - x) : ℝ) : ℂ)) := by
  refine ⟨ofRealCLM.contDiff.comp (hρ.comp (contDiff_const.sub contDiff_id)), ?_, subset_univ _⟩
  have h1 : HasCompactSupport (fun x => ρ (y - x)) := hc.comp_homeomorph (Homeomorph.subLeft y)
  exact h1.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)

theorem convolution_pointwise_formula (y : complex_vector_main_multivariable_approximation n) :
    (ρ ⋆[lsmul ℝ ℝ, volume] f) y = ∫ x, f x * ((ρ (y - x) : ℝ) : ℂ) := by
  rw [convolution_lsmul_swap]
  congr 1
  ext x
  rw [Complex.real_smul, mul_comm]

private theorem fderiv_kernel_negation (hρ : ContDiff ℝ ∞ ρ) (y x w : complex_vector_main_multivariable_approximation n) :
    fderiv ℝ (fun x => ((ρ (y - x) : ℝ) : ℂ)) x w = -((fderiv ℝ ρ (y - x) w : ℝ) : ℂ) := by
  have hd : HasFDerivAt ρ (fderiv ℝ ρ (y - x)) (y - x) :=
    ((hρ.differentiable (by simp)) (y - x)).hasFDerivAt
  have hs : HasFDerivAt (fun x : complex_vector_main_multivariable_approximation n => y - x) (-ContinuousLinearMap.id ℝ (complex_vector_main_multivariable_approximation n)) x := by
    simpa using (hasFDerivAt_id (𝕜 := ℝ) x).const_sub y
  have h : HasFDerivAt (fun x => ((ρ (y - x) : ℝ) : ℂ)) _ x :=
    (ofRealCLM.hasFDerivAt (x := ρ (y - x))).comp x (hd.comp x hs)
  rw [h.fderiv]
  simp

private theorem locally_integrable_mul_compact_support_integrable (hf : LocallyIntegrable f volume) {g : complex_vector_main_multivariable_approximation n → ℂ}
    (hg : Continuous g) (hcg : HasCompactSupport g) : Integrable (fun x => f x * g x) := by
  simpa [smul_eq_mul] using hf.integrable_smul_right_of_hasCompactSupport hg hcg

theorem integrable_f_times_directional_derivative (hf : LocallyIntegrable f volume) {θ : complex_vector_main_multivariable_approximation n → ℂ} (hθ : compact_support_test_function univ θ)
    (v : complex_vector_main_multivariable_approximation n) : Integrable (fun x => f x * complex_anti_holomorphic_derivative θ x v) := by
  have hd : Continuous (fderiv ℝ θ) := hθ.1.continuous_fderiv (by simp)
  refine locally_integrable_mul_compact_support_integrable hf ?_ ?_
  · unfold complex_anti_holomorphic_derivative
    fun_prop
  · exact (hθ.2.1.fderiv ℝ).comp_left
      (g := fun T : complex_vector_main_multivariable_approximation n →L[ℝ] ℂ => (T v - I * T (I • v)) / 2) (by simp)

theorem integrable_kernel_product (hf : LocallyIntegrable f volume) {θ : complex_vector_main_multivariable_approximation n → ℂ} (hθ : compact_support_test_function univ θ)
    (v : complex_vector_main_multivariable_approximation n) : Integrable (fun x => f x * complex_holomorphic_derivative θ x v) := by
  have hd : Continuous (fderiv ℝ θ) := hθ.1.continuous_fderiv (by simp)
  refine locally_integrable_mul_compact_support_integrable hf ?_ ?_
  · unfold complex_holomorphic_derivative
    fun_prop
  · exact (hθ.2.1.fderiv ℝ).comp_left
      (g := fun T : complex_vector_main_multivariable_approximation n →L[ℝ] ℂ => (T v + I * T (I • v)) / 2) (by simp)

theorem linear_gaussian_integrable (hf : LocallyIntegrable f volume) {θ : complex_vector_main_multivariable_approximation n → ℂ} (hθ : compact_support_test_function univ θ) :
    Integrable (fun x => f x * θ x) :=
  locally_integrable_mul_compact_support_integrable hf hθ.1.continuous hθ.2.1

theorem convolution_smooth (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) : ContDiff ℝ ∞ (ρ ⋆[lsmul ℝ ℝ, volume] f) :=
  hc.contDiff_convolution_left (lsmul ℝ ℝ) hρ hf

private theorem fderiv_convolution_formula (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) (y w : complex_vector_main_multivariable_approximation n) :
    fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, volume] f) y w = ∫ x, f x * ((fderiv ℝ ρ (y - x) w : ℝ) : ℂ) := by
  have rho_cont_diff : ContDiff ℝ 1 ρ := hρ.of_le (by simp)
  have hI : ConvolutionExistsAt (fderiv ℝ ρ) f y ((lsmul ℝ ℝ).precompL (complex_vector_main_multivariable_approximation n)) volume :=
    (hc.fderiv ℝ).convolutionExists_left _ (hρ.continuous_fderiv (by simp)) hf y
  rw [(hc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) rho_cont_diff hf y).fderiv, convolution_def,
    ContinuousLinearMap.integral_apply (show Integrable (fun t =>
      (lsmul ℝ ℝ).precompL (complex_vector_main_multivariable_approximation n) (fderiv ℝ ρ t) (f (y - t))) volume from hI)]
  simp only [precompL_apply, lsmul_apply]
  rw [← integral_sub_left_eq_self _ volume y]
  congr 1
  ext x
  rw [sub_sub_cancel, Complex.real_smul, mul_comm]

private theorem integrable_f_times_fderiv_kernel (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) (y w : complex_vector_main_multivariable_approximation n) :
    Integrable (fun x => f x * ((fderiv ℝ ρ (y - x) w : ℝ) : ℂ)) := by
  have hd : Continuous (fderiv ℝ ρ) := hρ.continuous_fderiv (by simp)
  refine locally_integrable_mul_compact_support_integrable hf (by fun_prop) ?_
  have h1 : HasCompactSupport (fun x => fderiv ℝ ρ (y - x)) :=
    (hc.fderiv ℝ).comp_homeomorph (Homeomorph.subLeft y)
  exact h1.comp_left (g := fun T : complex_vector_main_multivariable_approximation n →L[ℝ] ℝ => ((T w : ℝ) : ℂ)) (by simp)

theorem directional_derivative_convolution_first (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) (y v : complex_vector_main_multivariable_approximation n) :
    complex_anti_holomorphic_derivative (ρ ⋆[lsmul ℝ ℝ, volume] f) y v = -∫ x, f x * complex_anti_holomorphic_derivative (fun x => ((ρ (y - x) : ℝ) : ℂ)) x v := by
  have ha := integrable_f_times_fderiv_kernel hρ hc hf y v
  have hb := (integrable_f_times_fderiv_kernel hρ hc hf y (I • v)).const_mul I
  unfold complex_anti_holomorphic_derivative
  simp only [fderiv_kernel_negation hρ, fderiv_convolution_formula hρ hc hf]
  rw [← integral_const_mul, ← integral_sub ha hb, ← integral_div, ← integral_neg]
  congr 1
  ext x
  ring

theorem directional_derivative_convolution_second (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) (y v : complex_vector_main_multivariable_approximation n) :
    complex_holomorphic_derivative (ρ ⋆[lsmul ℝ ℝ, volume] f) y v = -∫ x, f x * complex_holomorphic_derivative (fun x => ((ρ (y - x) : ℝ) : ℂ)) x v := by
  have ha := integrable_f_times_fderiv_kernel hρ hc hf y v
  have hb := (integrable_f_times_fderiv_kernel hρ hc hf y (I • v)).const_mul I
  unfold complex_holomorphic_derivative
  simp only [fderiv_kernel_negation hρ, fderiv_convolution_formula hρ hc hf]
  rw [← integral_const_mul, ← integral_add ha hb, ← integral_div, ← integral_neg]
  congr 1
  ext x
  ring

theorem convolution_vanishes_outside_support {r R : ℝ} (hρ : ∀ t : complex_vector_main_multivariable_approximation n, r ≤ ‖t‖ → ρ t = 0)
    (hf : ∀ x : complex_vector_main_multivariable_approximation n, R < ‖x‖ → f x = 0) (y : complex_vector_main_multivariable_approximation n) (hy : R + r < ‖y‖) :
    (ρ ⋆[lsmul ℝ ℝ, volume] f) y = 0 := by
  rw [convolution_lsmul]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : r ≤ ‖t‖
  · simp [hρ t ht]
  · have h1 : R < ‖y - t‖ := by
      have := norm_sub_norm_le y t
      linarith [not_le.mp ht]
    simp [hf _ h1]

end bounded_height_framework.main_multivariable_approximation.convolution_smoothness_integrability
