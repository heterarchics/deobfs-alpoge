import Proofs.second_derivative_properties

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.smooth_approximation_tools.quadratic_defect_estimates

open bounded_height_framework.main_multivariable_approximation bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.smooth_approximation_tools.second_derivative_properties

variable {n : ℕ}

theorem norm_sq_smooth : ContDiff ℝ ∞ (fun v : complex_vector_main_multivariable_approximation n => squared_norm_sum_main_multivariable_approximation v) := by
  unfold squared_norm_sum_main_multivariable_approximation
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℂ).comp (contDiff_apply ℝ ℂ i)

theorem continuous_on_implies_opaque_property {Ω : Set (complex_vector_main_multivariable_approximation n)} {w : complex_vector_main_multivariable_approximation n → ℝ} (sym_implies : IsOpen Ω)
    (hw : ContinuousOn w Ω) : usc_locally_bounded_below Ω w := by
  refine ⟨hw.upperSemicontinuousOn, fun y hy => ⟨w y - 1, ?_⟩⟩
  exact ((hw.continuousAt (sym_implies.mem_nhds hy)).eventually (lt_mem_nhds (sub_one_lt (w y)))).mono
    fun z hz => hz.le

theorem convex_on_open_set (hP : equiv_two_solution_concepts) {Ω : Set (complex_vector_main_multivariable_approximation n)} {w : complex_vector_main_multivariable_approximation n → ℝ} (sym_implies : IsOpen Ω)
    (hw : ContDiffOn ℝ ∞ w Ω) (h_main_hypothesis_2 : ∀ y ∈ Ω, ∀ u, 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation w y u) : subharmonic_on_domain Ω w := by
  refine (hP n Ω w sym_implies (continuous_on_implies_opaque_property sym_implies hw.continuousOn)).1 ?_
  intro y hy ψ hψ hmax u
  have hwy : ContDiffAt ℝ 2 w y := (hw.contDiffAt (sym_implies.mem_nhds hy)).of_le (by simp)
  exact (h_main_hypothesis_2 y hy u).trans (second_order_local_max_inequality hwy (hψ.contDiffAt.of_le (by simp)) hmax u)

theorem translation_invariant_quadratic_defect_estimates (hL : second_derivative_axioms) (y x u : complex_vector_main_multivariable_approximation n) : complex_hessian_quadratic_form_main_multivariable_approximation (fun z => squared_norm_sum_main_multivariable_approximation (z - y)) x u = squared_norm_sum_main_multivariable_approximation u := by
  have h := hL.2.1 (complex_vector_main_multivariable_approximation n) (complex_vector_main_multivariable_approximation n) squared_norm_sum_main_multivariable_approximation (fun z => z - y) x u
    ((norm_sq_smooth (n := n)).contDiffAt.of_le (by simp)) (analyticAt_id.sub analyticAt_const)
  have hd : fderiv ℂ (fun z : complex_vector_main_multivariable_approximation n => z - y) x = ContinuousLinearMap.id ℂ (complex_vector_main_multivariable_approximation n) := by
    rw [fderiv_sub_const, fderiv_fun_id]
  rw [hd] at h
  simpa [Function.comp_def, hL.2.2.2 n] using h

theorem cauchy_schwarz_ineq (x u : complex_vector_main_multivariable_approximation n) : ‖star x ⬝ᵥ u‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation x * squared_norm_sum_main_multivariable_approximation u := by
  have h1 : ‖star x ⬝ᵥ u‖ ≤ ∑ i, ‖x i‖ * ‖u i‖ := by
    unfold dotProduct
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have h3 : (∑ i, ‖x i‖ * ‖u i‖) ^ 2 ≤ squared_norm_sum_main_multivariable_approximation x * squared_norm_sum_main_multivariable_approximation u := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun i => ‖x i‖) (fun i => ‖u i‖)
    simpa [squared_norm_sum_main_multivariable_approximation] using this
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h3

theorem log_regularization_nonneg (hL : second_derivative_axioms) {ε : ℝ} (hε : 0 < ε) (x u : complex_vector_main_multivariable_approximation n) :
    0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation (fun z => Real.log (squared_norm_sum_main_multivariable_approximation z + ε ^ 2)) x u := by
  have hN : 0 ≤ squared_norm_sum_main_multivariable_approximation x := Finset.sum_nonneg fun i _ => by positivity
  have hpos : 0 < squared_norm_sum_main_multivariable_approximation x + ε ^ 2 := by positivity
  have hχ : ContDiffAt ℝ 2 (fun t : ℝ => Real.log (t + ε ^ 2)) (squared_norm_sum_main_multivariable_approximation x) :=
    (Real.contDiffAt_log.mpr hpos.ne').comp (squared_norm_sum_main_multivariable_approximation x) (contDiffAt_id.add contDiffAt_const)
  have h := hL.2.2.1 (complex_vector_main_multivariable_approximation n) (fun t : ℝ => Real.log (t + ε ^ 2)) squared_norm_sum_main_multivariable_approximation x u
    ((norm_sq_smooth (n := n)).contDiffAt.of_le (by simp)) hχ
  have moller_column_decomposition : deriv (fun t : ℝ => Real.log (t + ε ^ 2)) = fun t => (t + ε ^ 2)⁻¹ := by
    funext t
    rw [deriv_comp_add_const, Real.deriv_log]
  have modular_difference_expression_derivative : deriv (deriv fun t : ℝ => Real.log (t + ε ^ 2)) (squared_norm_sum_main_multivariable_approximation x) = -((squared_norm_sum_main_multivariable_approximation x + ε ^ 2) ^ 2)⁻¹ := by
    rw [moller_column_decomposition, deriv_comp_add_const, deriv_inv]
  rw [show (fun z => Real.log (squared_norm_sum_main_multivariable_approximation z + ε ^ 2)) = (fun t : ℝ => Real.log (t + ε ^ 2)) ∘ squared_norm_sum_main_multivariable_approximation from rfl, h,
    modular_difference_expression_derivative, moller_column_decomposition, (hL.2.2.2 n x u).1, (hL.2.2.2 n x u).2]
  have hcs := cauchy_schwarz_ineq x u
  have hu : 0 ≤ squared_norm_sum_main_multivariable_approximation u := Finset.sum_nonneg fun i _ => by positivity
  have key : squared_norm_sum_main_multivariable_approximation x * squared_norm_sum_main_multivariable_approximation u ≤ (squared_norm_sum_main_multivariable_approximation x + ε ^ 2) * squared_norm_sum_main_multivariable_approximation u := by nlinarith
  rw [neg_mul, ← sub_eq_add_neg, sub_nonneg]
  calc ((squared_norm_sum_main_multivariable_approximation x + ε ^ 2) ^ 2)⁻¹ * ‖star x ⬝ᵥ u‖ ^ 2 ≤ ((squared_norm_sum_main_multivariable_approximation x + ε ^ 2) ^ 2)⁻¹ * ((squared_norm_sum_main_multivariable_approximation x + ε ^ 2) * squared_norm_sum_main_multivariable_approximation u) :=
        mul_le_mul_of_nonneg_left (hcs.trans key) (by positivity)
    _ = (squared_norm_sum_main_multivariable_approximation x + ε ^ 2)⁻¹ * squared_norm_sum_main_multivariable_approximation u := by field_simp

theorem local_congruence_quadratic_defect_and_norm_estimates {f₁ f₂ : complex_vector_main_multivariable_approximation n → ℝ} {y : complex_vector_main_multivariable_approximation n} (h : f₁ =ᶠ[𝓝 y] f₂) (u : complex_vector_main_multivariable_approximation n) :
    complex_hessian_quadratic_form_main_multivariable_approximation f₁ y u = complex_hessian_quadratic_form_main_multivariable_approximation f₂ y u := by
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  rw [h.fderiv.fderiv_eq]

private def complex_pi_identity_map : ℂ →L[ℂ] complex_vector_main_multivariable_approximation 1 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ ℂ

theorem log_norm_sq_fderiv_zero (hL : second_derivative_axioms) {w : ℂ} (hw : w ≠ 0) (c : ℂ) :
    complex_hessian_quadratic_form_main_multivariable_approximation (fun z : ℂ => Real.log (‖z‖ ^ 2)) w c = 0 := by
  set ι := complex_pi_identity_map
  have hN : (fun z : ℂ => ‖z‖ ^ 2) = squared_norm_sum_main_multivariable_approximation ∘ ι := by
    funext z
    simp [squared_norm_sum_main_multivariable_approximation, ι, complex_pi_identity_map]
  have h_main_hypothesis_2 : complex_hessian_quadratic_form_main_multivariable_approximation (fun z : ℂ => ‖z‖ ^ 2) w c = ‖c‖ ^ 2 := by
    rw [hN, hL.2.1 ℂ (complex_vector_main_multivariable_approximation 1) squared_norm_sum_main_multivariable_approximation ι w c ((norm_sq_smooth (n := 1)).contDiffAt.of_le (by simp))
      (ι.analyticAt w), ι.fderiv, (hL.2.2.2 1 (ι w) (ι c)).1]
    simp [squared_norm_sum_main_multivariable_approximation, ι, complex_pi_identity_map]
  have hG : Differentiable ℝ (fun p : complex_vector_main_multivariable_approximation 1 => (squared_norm_sum_main_multivariable_approximation p : ℂ)) :=
    (ofRealCLM.contDiff.comp (norm_sq_smooth (n := 1))).differentiable (by simp)
  have h_deriv_formula : pderiv_addMonoidHom (fun z : ℂ => ((‖z‖ ^ 2 : ℝ) : ℂ)) w c = star (ι w) ⬝ᵥ ι c := by
    rw [← (hL.2.2.2 1 (ι w) (ι c)).2]
    have hcomp : (fun z : ℂ => ((‖z‖ ^ 2 : ℝ) : ℂ)) = (fun p : complex_vector_main_multivariable_approximation 1 => (squared_norm_sum_main_multivariable_approximation p : ℂ)) ∘ (ι.restrictScalars ℝ) := by
      funext z
      simp [squared_norm_sum_main_multivariable_approximation, ι, complex_pi_identity_map]
    unfold pderiv_addMonoidHom
    rw [hcomp, fderiv_comp w (hG _) (ι.restrictScalars ℝ).differentiableAt, ContinuousLinearMap.fderiv]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      map_smul]
  have complex_sign_to_zmod2 : ‖star (ι w) ⬝ᵥ ι c‖ ^ 2 = ‖w‖ ^ 2 * ‖c‖ ^ 2 := by
    simp [dotProduct, ι, complex_pi_identity_map, mul_pow]
  have hpos : 0 < ‖w‖ ^ 2 := by positivity
  have h := hL.2.2.1 ℂ Real.log (fun z : ℂ => ‖z‖ ^ 2) w c ((contDiff_norm_sq ℂ).contDiffAt)
    (Real.contDiffAt_log.mpr hpos.ne')
  rw [show (fun z : ℂ => Real.log (‖z‖ ^ 2)) = Real.log ∘ (fun z : ℂ => ‖z‖ ^ 2) from rfl, h, h_main_hypothesis_2]
  rw [h_deriv_formula, complex_sign_to_zmod2, Real.deriv_log', deriv_inv]
  field_simp
  ring

theorem main_estimate_with_exponential_weight (hL : second_derivative_axioms) (hH : cauchy_integral_torus) (hP : equiv_two_solution_concepts) {Ω : Set (complex_vector_main_multivariable_approximation n)}
    (sym_implies : IsOpen Ω) {h : complex_vector_main_multivariable_approximation n → ℂ} (hh : DifferentiableOn ℂ h Ω) {v : complex_vector_main_multivariable_approximation n → ℝ}
    (fatou_component : ContDiffOn ℝ ∞ v Ω) {Λ : ℝ} (hΛ : ∀ x ∈ Ω, ∀ u, complex_hessian_quadratic_form_main_multivariable_approximation v x u ≤ Λ * squared_norm_sum_main_multivariable_approximation u) (y : complex_vector_main_multivariable_approximation n) :
    subharmonic_on_domain Ω (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * squared_norm_sum_main_multivariable_approximation (z - y))) := by
  have han : AnalyticOnNhd ℂ h Ω := ((hH n Ω sym_implies).1 h hh).1
  have h_total_degree : ContDiffOn ℝ ∞ h Ω := fun z hz =>
    ((han z hz).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  have analytic_at_squared_norm : ContDiff ℝ ∞ (fun z : complex_vector_main_multivariable_approximation n => squared_norm_sum_main_multivariable_approximation (z - y)) := norm_sq_smooth.comp (contDiff_id.sub contDiff_const)
  have hE : ContDiffOn ℝ ∞ (fun z => -v z + Λ * squared_norm_sum_main_multivariable_approximation (z - y)) Ω :=
    fatou_component.neg.add (contDiffOn_const.mul analytic_at_squared_norm.contDiffOn)
  have hW : ContDiffOn ℝ ∞ (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * squared_norm_sum_main_multivariable_approximation (z - y))) Ω :=
    ((contDiff_norm_sq ℂ).comp_contDiffOn h_total_degree).mul (Real.contDiff_exp.comp_contDiffOn hE)
  refine convex_on_open_set hP sym_implies hW fun z hz u => ?_
  have h_z_eq_neg_sum : Ω ∈ 𝓝 z := sym_implies.mem_nhds hz
  have h_final_5 : ContDiffAt ℝ 2 (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * squared_norm_sum_main_multivariable_approximation (z - y))) z :=
    (hW.contDiffAt h_z_eq_neg_sum).of_le (by simp)
  by_cases h0 : h z = 0
  · refine local_min_second_form_nonneg h_final_5 (Filter.Eventually.of_forall fun x => ?_) u
    dsimp only
    rw [h0, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    positivity
  · set f₁ : complex_vector_main_multivariable_approximation n → ℝ := fun x => Real.log (‖h x‖ ^ 2)
    set f₂ : complex_vector_main_multivariable_approximation n → ℝ := fun x => (-1) * v x
    set f₃ : complex_vector_main_multivariable_approximation n → ℝ := fun x => Λ * squared_norm_sum_main_multivariable_approximation (x - y)
    have h_diff_3 : ContDiffAt ℝ 2 h z := (h_total_degree.contDiffAt h_z_eq_neg_sum).of_le (by simp)
    have hpos : 0 < ‖h z‖ ^ 2 := by positivity
    have h_cont_diff_log_norm : ContDiffAt ℝ 2 (fun w : ℂ => Real.log (‖w‖ ^ 2)) (h z) :=
      (Real.contDiffAt_log.mpr hpos.ne').comp (h z) (contDiff_norm_sq ℂ).contDiffAt
    have h₁ : ContDiffAt ℝ 2 f₁ z := h_cont_diff_log_norm.comp z h_diff_3
    have h_val_bound_7 : ContDiffAt ℝ 2 v z := (fatou_component.contDiffAt h_z_eq_neg_sum).of_le (by simp)
    have h₂ : ContDiffAt ℝ 2 f₂ z := contDiffAt_const.mul h_val_bound_7
    have h₃ : ContDiffAt ℝ 2 f₃ z := contDiffAt_const.mul (analytic_at_squared_norm.contDiffAt.of_le (by simp))
    have heq : (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * squared_norm_sum_main_multivariable_approximation (z - y))) =ᶠ[𝓝 z]
        Real.exp ∘ (f₁ + (f₂ + f₃)) := by
      filter_upwards [(han z hz).continuousAt.eventually_ne h0] with x hx
      have hx2 : 0 < ‖h x‖ ^ 2 := by positivity
      simp only [Function.comp_apply, Pi.add_apply, f₁, f₂, f₃, Real.exp_add, Real.exp_log hx2]
      congr 2
      ring_nf
    rw [local_congruence_quadratic_defect_and_norm_estimates heq u, hL.2.2.1 (complex_vector_main_multivariable_approximation n) Real.exp (f₁ + (f₂ + f₃)) z u (h₁.add (h₂.add h₃)) Real.contDiff_exp.contDiffAt,
      Real.deriv_exp, Real.deriv_exp, quadratic_defect_additive (g := f₂ + f₃) h₁ (h₂.add h₃), quadratic_defect_additive h₂ h₃]
    have l₁ : complex_hessian_quadratic_form_main_multivariable_approximation f₁ z u = 0 := by
      rw [show f₁ = (fun w : ℂ => Real.log (‖w‖ ^ 2)) ∘ h from rfl,
        hL.2.1 (complex_vector_main_multivariable_approximation n) ℂ _ h z u h_cont_diff_log_norm (han z hz), log_norm_sq_fderiv_zero hL h0]
    have l₂ : complex_hessian_quadratic_form_main_multivariable_approximation f₂ z u = -complex_hessian_quadratic_form_main_multivariable_approximation v z u := by
      rw [lebesgue_measure_scalar_mult h_val_bound_7]; ring
    have l₃ : complex_hessian_quadratic_form_main_multivariable_approximation f₃ z u = Λ * squared_norm_sum_main_multivariable_approximation u := by
      rw [lebesgue_measure_scalar_mult (analytic_at_squared_norm.contDiffAt.of_le (by simp)), translation_invariant_quadratic_defect_estimates hL]
    rw [l₁, l₂, l₃]
    have := hΛ z hz u
    have hex := Real.exp_pos ((f₁ + (f₂ + f₃)) z)
    have : 0 ≤ Real.exp ((f₁ + (f₂ + f₃)) z) * (0 + (-complex_hessian_quadratic_form_main_multivariable_approximation v z u + Λ * squared_norm_sum_main_multivariable_approximation u)) :=
      mul_nonneg hex.le (by linarith)
    nlinarith [sq_nonneg ‖pderiv_addMonoidHom (fun x => (((f₁ + (f₂ + f₃)) x : ℝ) : ℂ)) z u‖]

end bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.smooth_approximation_tools.quadratic_defect_estimates
