import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.circle_average_estimates.circle_average_bound_3

open bounded_height_framework.main_multivariable_approximation

theorem squared_norm_derivative_at_one (z : ℂ) : complex_hessian_quadratic_form_main_multivariable_approximation (fun w : ℂ => ‖w‖ ^ 2) z 1 = 1 := by
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  have hc : (2 • ⇑(innerSL ℝ (E := ℂ)) : ℂ → ℂ →L[ℝ] ℝ) = ⇑(2 • innerSL ℝ (E := ℂ)) := by
    ext
    simp
  rw [fderiv_norm_sq, hc, ContinuousLinearMap.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_one]
  rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    norm_one, Complex.norm_I]
  norm_num

theorem derivative_linearity_subtraction {f q : ℂ → ℝ} {z : ℂ} (M : ℝ) (hf : ContDiffAt ℝ 2 f z)
    (hq : ContDiffAt ℝ 2 q z) (v : ℂ) :
    complex_hessian_quadratic_form_main_multivariable_approximation (fun w => f w - M * q w) z v = complex_hessian_quadratic_form_main_multivariable_approximation f z v - M * complex_hessian_quadratic_form_main_multivariable_approximation q z v := by
  have h1 : fderiv ℝ (fun w => f w - M * q w) =ᶠ[𝓝 z] fun w => fderiv ℝ f w - M • fderiv ℝ q w := by
    filter_upwards [hf.eventually (by simp), hq.eventually (by simp)] with w hfw hqw
    have bilinear_form_action_on_basis : DifferentiableAt ℝ f w := hfw.differentiableAt (by simp)
    have h_q_in_omega_set : DifferentiableAt ℝ q w := hqw.differentiableAt (by simp)
    rw [fderiv_fun_sub bilinear_form_action_on_basis (h_q_in_omega_set.const_mul M), fderiv_const_mul h_q_in_omega_set]
  have h_diff_at_2 : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h_diff_at_3 : DifferentiableAt ℝ (fderiv ℝ q) z :=
    (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  have hsub : HasFDerivAt (fun w => fderiv ℝ f w - M • fderiv ℝ q w)
      (fderiv ℝ (fderiv ℝ f) z - M • fderiv ℝ (fderiv ℝ q) z) z :=
    h_diff_at_2.hasFDerivAt.sub (h_diff_at_3.hasFDerivAt.const_smul M)
  rw [h1.fderiv_eq, hsub.fderiv]
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem circle_average_bound_2 (hG : circle_average_identities) (f : ℂ → ℝ) (M : ℝ)
    (hf : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 f z) (hle : ∀ z ∈ ball (0 : ℂ) 1, complex_hessian_quadratic_form_main_multivariable_approximation f z 1 ≤ M) :
    Real.circleAverage f 0 1 - f 0 ≤ M := by
  have hq : ContDiff ℝ 2 (fun z : ℂ => ‖z‖ ^ 2) := contDiff_norm_sq ℝ
  have alg_elem_in_bot_over_alg_closed : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun w => f w - M * ‖w‖ ^ 2) z :=
    fun z hz => (hf z hz).sub (contDiffAt_const.mul hq.contDiffAt)
  have wronskian_valuation_bounds_2 := hG.1 (fun w => f w - M * ‖w‖ ^ 2) alg_elem_in_bot_over_alg_closed
  have hint : ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) *
      complex_hessian_quadratic_form_main_multivariable_approximation (fun w => f w - M * ‖w‖ ^ 2) z 1 ≤ 0 := by
    apply setIntegral_nonpos measurableSet_ball
    intro z hz
    have hz' : ‖z‖ < 1 := by simpa using hz
    rw [derivative_linearity_subtraction M (hf z (ball_subset_closedBall hz)) hq.contDiffAt, squared_norm_derivative_at_one]
    have h1 : 0 ≤ 2 / Real.pi * (-Real.log ‖z‖) :=
      mul_nonneg (by positivity) (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) hz'.le))
    have h2 : complex_hessian_quadratic_form_main_multivariable_approximation f z 1 - M * 1 ≤ 0 := by linarith [hle z hz]
    exact mul_nonpos_of_nonneg_of_nonpos h1 h2
  have hfc : CircleIntegrable f 0 1 := by
    apply ContinuousOn.circleIntegrable zero_le_one
    intro z hz
    exact (hf z (sphere_subset_closedBall hz)).continuousAt.continuousWithinAt
  have hqc : CircleIntegrable (fun w : ℂ => M * ‖w‖ ^ 2) 0 1 :=
    (continuous_const.mul (continuous_norm.pow 2)).continuousOn.circleIntegrable zero_le_one
  have hav : Real.circleAverage (fun w => f w - M * ‖w‖ ^ 2) 0 1 = Real.circleAverage f 0 1 - M := by
    rw [Real.circleAverage_fun_sub hfc hqc]
    congr 1
    apply Real.circleAverage_const_on_circle
    intro x hx
    have hx1 : ‖x‖ = 1 := by simpa using hx
    simp [hx1]
  rw [hav] at wronskian_valuation_bounds_2
  simp only [norm_zero] at wronskian_valuation_bounds_2
  linarith

end bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.circle_average_estimates.circle_average_bound_3
