import Proofs.second_deriv_analysis
set_option autoImplicit false

open Topology Filter derivation_frame_existence.second_derivative_analysis
open Complex (I)

namespace ideal_saturation_main_theorems.hessian_local_max_bound
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem poly_g_nonvanishing {ψ : E → ℝ} {y : E} (hψ : ContDiffAt ℝ 2 ψ y) (u : E) :
    second_deriv_exists_at (fun t => ψ (y + t • u)) (fderiv ℝ (fderiv ℝ ψ) y u u) := by
  have l : ∀ t : ℝ, HasDerivAt (fun t : ℝ => y + t • u) u t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const u).const_add y
  have integral_operator_analytic : y + (0 : ℝ) • u = y := by simp
  have t : Tendsto (fun t : ℝ => y + t • u) (𝓝 0) (𝓝 y) := by simpa using (l 0).continuousAt.tendsto
  refine ⟨fun t => fderiv ℝ ψ (y + t • u) u, (t.eventually (hψ.eventually (by simp))).mono fun t h =>
    (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (l t), ?_⟩
  have := (((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 (l 0)
    integral_operator_analytic.symm).clm_apply (hasDerivAt_const 0 u)
  simpa using this

theorem indicator_is_good {w ψ : E → ℝ} {y : E} (hψ : ContDiffAt ℝ 2 ψ y) (m : IsLocalMax (w - ψ) y) (v : E) {h : ℂ → ℂ}
    (recursive_sequence_def : AnalyticAt ℂ h 0) {κ C : ℝ} (e : Real.exp (h 0).re = Real.exp (w (y + (0 : ℂ) • v)))
    (H : ∀ᶠ s : ℂ in 𝓝 0, Real.exp ((h s).re + κ * ‖s - 0‖ ^ 2 - C * ‖s - 0‖ ^ 3) ≤ Real.exp (w (y + s • v))) :
    κ ≤ (fderiv ℝ (fderiv ℝ ψ) y v v + fderiv ℝ (fderiv ℝ ψ) y (I • v) (I • v)) / 4 := by
  refine le_of_forall_lt_imp_le_of_dense fun κ' l => ?_
  have t : Tendsto (fun s : ℂ => y + s • v) (𝓝 0) (𝓝 y) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 y (by simp)
  rw [Real.exp_eq_exp, zero_smul, add_zero] at e
  have H' : ∀ᶠ s : ℂ in 𝓝 0, ψ y - (h 0).re + κ' * ‖s‖ ^ 2 ≤ ψ (y + s • v) - (h s).re := by
    have c : Tendsto (fun s : ℂ => C * ‖s‖) (𝓝 0) (𝓝 0) := (continuous_const.mul continuous_norm).tendsto' 0 0 (by simp)
    filter_upwards [H, c.eventually (eventually_lt_nhds (sub_pos.2 l)), t.eventually m] with s u a b
    rw [Real.exp_le_exp, sub_zero] at u
    simp only [Pi.sub_apply] at b
    nlinarith [mul_le_mul_of_nonneg_right a.le (sq_nonneg ‖s‖)]
  have := ((((poly_g_nonvanishing hψ v).sub_2 (second_deriv_analytic_real_part recursive_sequence_def 1)).add ((poly_g_nonvanishing hψ (I • v)).sub_2 (second_deriv_analytic_real_part recursive_sequence_def I))).sub_2 (second_deriv_quadratic (2 * κ'))).nonneg_s (by
    filter_upwards [(poly_size_bound 1).eventually H', (poly_size_bound I).eventually H'] with t u w
    rw [mul_smul, Complex.coe_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs] at u w
    rw [norm_one, mul_one, sq_abs, one_smul] at u
    rw [Complex.norm_I, mul_one, sq_abs] at w
    simp only [Pi.sub_apply, Pi.add_apply, zero_smul, add_zero, Complex.ofReal_zero, zero_mul]
    linarith)
  rw [mul_assoc _ I, Complex.I_mul_I, mul_one, mul_one, mul_neg_one, Complex.neg_re] at this
  linarith

end ideal_saturation_main_theorems.hessian_local_max_bound
