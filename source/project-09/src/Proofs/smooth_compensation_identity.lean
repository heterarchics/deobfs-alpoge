import Proofs.subharmonic_viscosity

noncomputable section

open MeasureTheory Complex ComplexConjugate
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation.compensation_identity

open bounded_height_framework.main_multivariable_approximation

variable {n : ℕ}

theorem compensation_identity_smooth {φ : complex_vector_main_multivariable_approximation n → ℝ} {A G : complex_vector_main_multivariable_approximation n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hA : ContDiff ℝ ∞ A) (h_chart_def : HasCompactSupport A) (hG : ContDiff ℝ ∞ G) (u : complex_vector_main_multivariable_approximation n) :
    ∫ y, (complex_anti_holomorphic_derivative A y u - complex_anti_holomorphic_derivative (fun z => (φ z : ℂ)) y u * A y) * conj (G y) * (Real.exp (-φ y) : ℂ) =
      -∫ y, A y * conj (complex_holomorphic_derivative G y u) * (Real.exp (-φ y) : ℂ) := by
  set W : complex_vector_main_multivariable_approximation n → ℂ := fun y => ((Real.exp (-φ y) : ℝ) : ℂ) with hW
  set F : complex_vector_main_multivariable_approximation n → ℂ := fun y => A y * W y with hF
  set g : complex_vector_main_multivariable_approximation n → ℂ := fun y => conjCLE (G y) with hg
  have h_phi_4 : ∀ y, HasFDerivAt φ (fderiv ℝ φ y) y := fun y =>
    (hφ.differentiable (by simp) y).hasFDerivAt
  have h_scaled_weight : ∀ y, HasFDerivAt W (ofRealCLM.comp (Real.exp (-φ y) • -(fderiv ℝ φ y))) y := fun y =>
    ofRealCLM.hasFDerivAt.comp y ((h_phi_4 y).neg.exp)
  have h_remaining_4 : ∀ y, HasFDerivAt A (fderiv ℝ A y) y := fun y =>
    (hA.differentiable (by simp) y).hasFDerivAt
  have h_f_prop : ∀ y, HasFDerivAt F (A y • ofRealCLM.comp (Real.exp (-φ y) • -(fderiv ℝ φ y)) +
      W y • fderiv ℝ A y) y := fun y => (h_remaining_4 y).mul (h_scaled_weight y)
  have hgh : ∀ y, HasFDerivAt g ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ G y)) y := fun y =>
    (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp y ((hG.differentiable (by simp) y).hasFDerivAt)
  have hφc : ∀ y v, fderiv ℝ (fun z => (φ z : ℂ)) y v = (fderiv ℝ φ y v : ℂ) := fun y v => by
    have h : HasFDerivAt (fun z => (φ z : ℂ)) (ofRealCLM.comp (fderiv ℝ φ y)) y :=
      ofRealCLM.hasFDerivAt.comp y (h_phi_4 y)
    rw [h.fderiv]; rfl
  have h_g_bound_2 : ∀ y v, fderiv ℝ F y v = fderiv ℝ A y v * W y - A y * (fderiv ℝ φ y v : ℂ) * W y := by
    intro y v; rw [(h_f_prop y).fderiv]; simp [hW]; ring
  have main_theorem_assembly_3 : ∀ y v, fderiv ℝ g y v = conj (fderiv ℝ G y v) := by
    intro y v; rw [(hgh y).fderiv]; simp
  have zero_le_w_mul_d : ContDiff ℝ ∞ W := ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hφ.neg)
  have h_exists_f : ContDiff ℝ ∞ F := hA.mul zero_le_w_mul_d
  have hgd : ContDiff ℝ ∞ g := (conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hG
  have hFc : HasCompactSupport F := h_chart_def.mul_right
  have hf_decomp : Continuous (fderiv ℝ F) := h_exists_f.continuous_fderiv (by simp)
  have h_cont_fderiv : Continuous (fderiv ℝ g) := hgd.continuous_fderiv (by simp)
  have integration_by_parts : ∀ v, ∫ y, F y * fderiv ℝ g y v = -∫ y, fderiv ℝ F y v * g y := fun v =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (((hf_decomp.clm_apply continuous_const).mul hgd.continuous).integrable_of_hasCompactSupport
        ((hFc.fderiv_apply (𝕜 := ℝ) v).mul_right))
      ((h_exists_f.continuous.mul (h_cont_fderiv.clm_apply continuous_const)).integrable_of_hasCompactSupport
        hFc.mul_right)
      ((h_exists_f.continuous.mul hgd.continuous).integrable_of_hasCompactSupport hFc.mul_right)
      (fun x _ => (h_f_prop x).differentiableAt) (fun x _ => (hgh x).differentiableAt)
  have e1 : ∀ y, (complex_anti_holomorphic_derivative A y u - complex_anti_holomorphic_derivative (fun z => (φ z : ℂ)) y u * A y) * conj (G y) * ((Real.exp (-φ y) : ℝ) : ℂ) =
      (fderiv ℝ F y u * g y - I * (fderiv ℝ F y (I • u) * g y)) / 2 := by
    intro y; simp only [complex_anti_holomorphic_derivative, hφc, h_g_bound_2, hg, hW, conjCLE_apply]; ring
  have e2 : ∀ y, A y * conj (complex_holomorphic_derivative G y u) * ((Real.exp (-φ y) : ℝ) : ℂ) =
      (F y * fderiv ℝ g y u - I * (F y * fderiv ℝ g y (I • u))) / 2 := by
    intro y; simp only [complex_holomorphic_derivative, main_theorem_assembly_3, hF, hW, map_div₀, map_add, map_mul, conj_I, map_ofNat]; ring
  have choice_I2_lower_bound : ∀ v, Integrable (fun y => fderiv ℝ F y v * g y) :=  fun v =>
    ((hf_decomp.clm_apply continuous_const).mul hgd.continuous).integrable_of_hasCompactSupport
        ((hFc.fderiv_apply (𝕜 := ℝ) v).mul_right)
  have choice_alpha_exponential_bound : ∀ v, Integrable (fun y => F y * fderiv ℝ g y v) := fun v =>
    (h_exists_f.continuous.mul (h_cont_fderiv.clm_apply continuous_const)).integrable_of_hasCompactSupport
        hFc.mul_right
  simp_rw [e1, e2]
  rw [integral_div, integral_div, integral_sub (choice_I2_lower_bound u) ((choice_I2_lower_bound _).const_mul I),
    integral_sub (choice_alpha_exponential_bound u) ((choice_alpha_exponential_bound _).const_mul I), integral_const_mul, integral_const_mul, integration_by_parts, integration_by_parts]
  ring

end bounded_height_framework.main_multivariable_approximation.compensation_identity
