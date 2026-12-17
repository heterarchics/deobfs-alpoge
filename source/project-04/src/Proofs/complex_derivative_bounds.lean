import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation.complex_derivative_and_laplacian_on_unit_ball

private def complex_linear_map_pq (D : ℂ → ℝ) (z : ℂ) : ℂ := (fderiv ℝ D z 1 : ℂ) - I * (fderiv ℝ D z I : ℂ)

private theorem fderiv_cont_diff_one {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) :
    ContDiffAt ℝ 1 (fderiv ℝ D) z :=
  hD.fderiv_right (by norm_num)

private theorem complex_derivative_cont_diff_one {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) : ContDiffAt ℝ 1 (complex_linear_map_pq D) z := by
  have h1 := fderiv_cont_diff_one hD
  have ha : ContDiffAt ℝ 1 (fun w => (fderiv ℝ D w 1 : ℂ)) z :=
    ofRealCLM.contDiff.contDiffAt.comp z (h1.clm_apply contDiffAt_const)
  have hb : ContDiffAt ℝ 1 (fun w => (fderiv ℝ D w I : ℂ)) z :=
    ofRealCLM.contDiff.contDiffAt.comp z (h1.clm_apply contDiffAt_const)
  exact ha.sub (contDiffAt_const.mul hb)

private theorem second_derivative_has_fderiv {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) (u : ℂ) :
    HasFDerivAt (fun w => (fderiv ℝ D w u : ℂ))
      (ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ D) z))) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ D) z := (fderiv_cont_diff_one hD).differentiableAt (by norm_num)
  exact ofRealCLM.hasFDerivAt.comp z ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp z hd.hasFDerivAt)

private theorem complex_derivative_second_order_formula {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) :
    complex_holomorphic_derivative (complex_linear_map_pq D) z 1 = ((2 * complex_hessian_quadratic_form_main_multivariable_approximation D z 1 : ℝ) : ℂ) := by
  have hsymm := hD.isSymmSndFDerivAt (by simp)
  have h := (second_derivative_has_fderiv hD 1).sub ((second_derivative_has_fderiv hD I).const_mul I)
  have hg : fderiv ℝ (complex_linear_map_pq D) z = _ := h.fderiv
  simp only [complex_holomorphic_derivative, complex_hessian_quadratic_form_main_multivariable_approximation, hg]
  simp
  rw [hsymm I 1]
  linear_combination (-(fderiv ℝ (fderiv ℝ D) z I I : ℂ) / 2) * I_sq

private theorem complex_derivative_real_part_identity {D : ℂ → ℝ} (z : ℂ) : (complex_linear_map_pq D z * z).re = fderiv ℝ D z z := by
  have hz : z = z.re • (1 : ℂ) + z.im • I := by
    apply Complex.ext <;> simp
  have : fderiv ℝ D z z = z.re * fderiv ℝ D z 1 + z.im * fderiv ℝ D z I := by
    rw [congrArg (fderiv ℝ D z) hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [this, complex_linear_map_pq]
  simp [Complex.mul_re]
  ring

private theorem fderiv_nonpos_at_max_on_unit_sphere {D : ℂ → ℝ} {z : ℂ} (hD : ContDiffAt ℝ 2 D z) (hz : z ∈ sphere (0 : ℂ) 1)
    (exists_orthogonal_nilpotent_element : ∀ w ∈ closedBall (0 : ℂ) 1, D z ≤ D w) : fderiv ℝ D z z ≤ 0 := by
  have coeff_complex_height_bound : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  have hloc : IsLocalMinOn D (closedBall (0 : ℂ) 1) z := (show IsMinOn D _ z from exists_orthogonal_nilpotent_element).isLocalMinOn
  have hcone : -z ∈ posTangentConeAt (closedBall (0 : ℂ) 1) z := by
    apply mem_posTangentConeAt_of_segment_subset
    exact (convex_closedBall 0 1).segment_subset coeff_complex_height_bound (by simp)
  have hdiff : DifferentiableAt ℝ D z := hD.differentiableAt (by norm_num)
  have := hloc.hasFDerivWithinAt_nonneg hdiff.hasFDerivAt.hasFDerivWithinAt hcone
  rw [map_neg] at this
  linarith

theorem integral_laplacian_nonpositive_on_unit_ball (hG : circle_average_identities) {D : ℂ → ℝ} (hD : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 D z)
    (hpos : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ D z) (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ z ∈ sphere (0 : ℂ) 1, D z = 0) :
    ∫ z in ball (0 : ℂ) 1, complex_hessian_quadratic_form_main_multivariable_approximation D z 1 ≤ 0 := by
  have h_cont_diff_7 := hG.2 (complex_linear_map_pq D) fun z hz => complex_derivative_cont_diff_one (hD z hz)
  rw [setIntegral_congr_fun measurableSet_ball
    (fun z hz => complex_derivative_second_order_formula (hD z (ball_subset_closedBall hz))), integral_complex_ofReal,
    integral_const_mul] at h_cont_diff_7
  have hcont : ContinuousOn (fun z => complex_linear_map_pq D z * z) (sphere (0 : ℂ) 1) := fun z hz =>
    ((complex_derivative_cont_diff_one (hD z (sphere_subset_closedBall hz))).continuousAt.mul continuousAt_id).continuousWithinAt
  have hint : CircleIntegrable (fun z => complex_linear_map_pq D z * z) 0 1 := hcont.circleIntegrable zero_le_one
  have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re h_cont_diff_7
  rw [ofReal_re, re_ofReal_mul, ← reCLM_apply, ← reCLM.circleAverage_comp_comm hint] at hasFDeriv_re_of_hasDerivAt
  suffices h : Real.pi * Real.circleAverage (reCLM ∘ fun z => complex_linear_map_pq D z * z) 0 1 ≤ 0 by linarith
  apply mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le
  apply Real.circleAverage_mono_on_of_le_circle
  · exact (reCLM.continuous.comp_continuousOn hcont).circleIntegrable zero_le_one
  · intro z hz
    rw [abs_one] at hz
    have exists_orthogonal_nilpotent_element : ∀ w ∈ closedBall (0 : ℂ) 1, D z ≤ D w := by
      intro w hw
      rw [house_zero_eq_zero_house_function_and_theta_polynomials z hz]
      rcases (mem_closedBall.1 hw).lt_or_eq with h | h
      · exact hpos w (mem_ball.2 h)
      · exact (house_zero_eq_zero_house_function_and_theta_polynomials w (mem_sphere.2 h)).ge
    have := fderiv_nonpos_at_max_on_unit_sphere (hD z (sphere_subset_closedBall hz)) hz exists_orthogonal_nilpotent_element
    simp only [Function.comp_apply, reCLM_apply, complex_derivative_real_part_identity]
    linarith

private theorem quadratic_defect_subtractive {u w : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) (hw : ContDiffAt ℝ 2 w z) :
    complex_hessian_quadratic_form_main_multivariable_approximation (fun x => u x - w x) z 1 = complex_hessian_quadratic_form_main_multivariable_approximation u z 1 - complex_hessian_quadratic_form_main_multivariable_approximation w z 1 := by
  have aeval_height_bound_height_valuation_bounds : fderiv ℝ (fun x => u x - w x) =ᶠ[𝓝 z] fderiv ℝ u - fderiv ℝ w := by
    filter_upwards [hu.eventually (by simp), hw.eventually (by simp)] with x h_tendsto_sum hwx
    exact fderiv_sub (h_tendsto_sum.differentiableAt (by norm_num)) (hwx.differentiableAt (by norm_num))
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) z := (fderiv_cont_diff_one hu).differentiableAt (by norm_num)
  have diagonal_neg_x : DifferentiableAt ℝ (fderiv ℝ w) z := (fderiv_cont_diff_one hw).differentiableAt (by norm_num)
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  rw [aeval_height_bound_height_valuation_bounds.fderiv_eq, fderiv_sub hdu diagonal_neg_x]
  simp only [sub_apply]
  ring

private theorem laplacian_integrable_on_ball {u : ℂ → ℝ} (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) :
    IntegrableOn (fun z => complex_hessian_quadratic_form_main_multivariable_approximation u z 1) (ball (0 : ℂ) 1) := by
  refine (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1) ?_).mono_set ball_subset_closedBall
  intro z hz
  have h2 : ContinuousAt (fderiv ℝ (fderiv ℝ u)) z :=
    ((fderiv_cont_diff_one (hu z hz)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have : ContinuousAt (fun x => complex_hessian_quadratic_form_main_multivariable_approximation u x 1) z := by
    unfold complex_hessian_quadratic_form_main_multivariable_approximation
    exact (((h2.clm_apply continuousAt_const).clm_apply continuousAt_const).add
      ((h2.clm_apply continuousAt_const).clm_apply continuousAt_const)).div_const 4
  exact this.continuousWithinAt

theorem integral_monotone_comparison (hG : circle_average_identities) {u w : ℂ → ℝ} (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z)
    (hw : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 w z) (hle : ∀ z ∈ ball (0 : ℂ) 1, w z ≤ u z)
    (heq : ∀ z ∈ sphere (0 : ℂ) 1, u z = w z) :
    ∫ z in ball (0 : ℂ) 1, complex_hessian_quadratic_form_main_multivariable_approximation u z 1 ≤ ∫ z in ball (0 : ℂ) 1, complex_hessian_quadratic_form_main_multivariable_approximation w z 1 := by
  have h := integral_laplacian_nonpositive_on_unit_ball hG (D := fun x => u x - w x) (fun z hz => (hu z hz).sub (hw z hz))
    (fun z hz => sub_nonneg.2 (hle z hz)) (fun z hz => sub_eq_zero.2 (heq z hz))
  rw [setIntegral_congr_fun measurableSet_ball
    (fun z hz => quadratic_defect_subtractive (hu z (ball_subset_closedBall hz)) (hw z (ball_subset_closedBall hz))),
    integral_sub (laplacian_integrable_on_ball hu) (laplacian_integrable_on_ball hw)] at h
  linarith

end bounded_height_framework.main_multivariable_approximation.complex_derivative_and_laplacian_on_unit_ball
