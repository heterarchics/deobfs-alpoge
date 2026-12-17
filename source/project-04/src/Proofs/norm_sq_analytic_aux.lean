import Proofs.viscosity_solution_equiv
import Proofs.subharmonic_max_principle

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.norm_sq_and_quadratic_defect_auxiliary

private lemma norm_sq_smul_norm_sq_properties_and_scaling {N : ℕ} (c : ℂ) (v : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (c • v) = ‖c‖ ^ 2 * squared_norm_sum_main_multivariable_approximation v := by
  simp only [squared_norm_sum_main_multivariable_approximation, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma norm_sq_real_analytic_composition {N : ℕ} {φ : ℂ → complex_vector_main_multivariable_approximation N} {x : ℂ} (hφ : AnalyticAt ℂ φ x) :
    AnalyticAt ℝ (fun y => squared_norm_sum_main_multivariable_approximation (φ y)) x := by
  unfold squared_norm_sum_main_multivariable_approximation
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have hi : AnalyticAt ℝ (fun y => φ y i) x :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt _ |>.comp hφ).restrictScalars
  have hasFDeriv_re_of_hasDerivAt : AnalyticAt ℝ (fun y => (φ y i).re) x := (Complex.reCLM.analyticAt _).comp hi
  have hasFDeriv_im_of_hasDerivAt : AnalyticAt ℝ (fun y => (φ y i).im) x := (Complex.imCLM.analyticAt _).comp hi
  have : (fun y => ‖φ y i‖ ^ 2) = fun y => (φ y i).re * (φ y i).re + (φ y i).im * (φ y i).im := by
    funext y; rw [Complex.sq_norm, Complex.normSq_apply]
  rw [this]
  exact (hasFDeriv_re_of_hasDerivAt.mul hasFDeriv_re_of_hasDerivAt).add (hasFDeriv_im_of_hasDerivAt.mul hasFDeriv_im_of_hasDerivAt)

private lemma norm_sq_smooth {N : ℕ} : ContDiff ℝ 2 (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation N → ℝ) := by
  unfold squared_norm_sum_main_multivariable_approximation
  refine ContDiff.sum fun i _ => ?_
  exact (contDiff_norm_sq ℝ).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) i).contDiff

private lemma norm_pos_on_sphere {N : ℕ} {v : complex_vector_main_multivariable_approximation N} (fatou_component : v ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; exact fatou_component (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
  unfold squared_norm_sum_main_multivariable_approximation
  exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i))

private lemma quadratic_defect_subtractive {f₁ f₂ : ℂ → ℝ} {z : ℂ} (h₁ : ContDiffAt ℝ 2 f₁ z) (h₂ : ContDiffAt ℝ 2 f₂ z)
    (v : ℂ) : complex_hessian_quadratic_form_main_multivariable_approximation (f₁ - f₂) z v = complex_hessian_quadratic_form_main_multivariable_approximation f₁ z v - complex_hessian_quadratic_form_main_multivariable_approximation f₂ z v := by
  have e : fderiv ℝ (f₁ - f₂) =ᶠ[𝓝 z] fderiv ℝ f₁ - fderiv ℝ f₂ := by
    filter_upwards [h₁.eventually (by simp), h₂.eventually (by simp)] with y hy₁ hy₂
    exact fderiv_sub (hy₁.differentiableAt (by norm_num)) (hy₂.differentiableAt (by norm_num))
  have d₁ : DifferentiableAt ℝ (fderiv ℝ f₁) z :=
    (h₁.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have d₂ : DifferentiableAt ℝ (fderiv ℝ f₂) z :=
    (h₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have : fderiv ℝ (fderiv ℝ (f₁ - f₂)) z = fderiv ℝ (fderiv ℝ f₁) z - fderiv ℝ (fderiv ℝ f₂) z := by
    rw [e.fderiv_eq]; exact fderiv_sub d₁ d₂
  simp only [complex_hessian_quadratic_form_main_multivariable_approximation, this]
  simp
  ring

private lemma second_derivative_linear_composition (hL : second_derivative_axioms) (c d : ℝ) (z : ℂ) :
    complex_hessian_quadratic_form_main_multivariable_approximation ((fun t : ℝ => c * (t - d)) ∘ fun y : ℂ => ‖y‖ ^ 2) z 1 = c := by
  have aeval_homogeneous_scaling_span_integrality_transcendence : ContDiffAt ℝ 2 (fun y : ℂ => ‖y‖ ^ 2) z := (contDiff_norm_sq ℝ).contDiffAt
  have hχ : ContDiffAt ℝ 2 (fun t : ℝ => c * (t - d)) (‖z‖ ^ 2) := by fun_prop
  rw [hL.2.2.1 ℂ (fun t : ℝ => c * (t - d)) (fun y : ℂ => ‖y‖ ^ 2) z 1 aeval_homogeneous_scaling_span_integrality_transcendence hχ]
  have hd : deriv (fun t : ℝ => c * (t - d)) = fun _ => c := by
    funext t
    have : HasDerivAt (fun t : ℝ => c * (t - d)) (c * 1) t := ((hasDerivAt_id t).sub_const d).const_mul c
    simp [this.deriv]
  have emb : (fun y : ℂ => ‖y‖ ^ 2) = (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation 1 → ℝ) ∘
      (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℂ ℂ) := by
    funext y; simp [squared_norm_sum_main_multivariable_approximation]
  have hl : complex_hessian_quadratic_form_main_multivariable_approximation (fun y : ℂ => ‖y‖ ^ 2) z 1 = 1 := by
    rw [emb, hL.2.1 ℂ (complex_vector_main_multivariable_approximation 1) squared_norm_sum_main_multivariable_approximation _ z 1 (norm_sq_smooth.contDiffAt)
      (ContinuousLinearMap.analyticAt _ _), (hL.2.2.2 1 _ _).1, ContinuousLinearMap.fderiv]
    simp [squared_norm_sum_main_multivariable_approximation]
  rw [hd, hl]
  simp

theorem auxiliary_main_theorem (hL : second_derivative_axioms) (hG : weight_bound_properties) (h_finrank_le_s : analytic_real_to_complex_decomposition) {N : ℕ}
    {S : Set (complex_vector_main_multivariable_approximation N)} (hS : 0 ∉ S) {r R B : ℝ} (hr : 0 < r) (hrR : r < R) (hB : 0 ≤ B) {g : ℂ → complex_vector_main_multivariable_approximation N}
    (hg : DifferentiableOn ℂ g (ball 0 R)) (h_bound_instance : ∀ z ∈ ball (0 : ℂ) R, g z ∈ S)
    (schur_complement_nonneg : ∀ z ∈ ball (0 : ℂ) R, normalized_schur_complement (g z) (deriv g z) ≤ B) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 r) ∧ (h 0).im = 0 ∧ ∀ z ∈ ball (0 : ℂ) r,
      Real.exp (-(B + 1) * r ^ 2) ≤ squared_norm_sum_main_multivariable_approximation (exp (h z) • g z) ∧ squared_norm_sum_main_multivariable_approximation (exp (h z) • g z) ≤ N := by
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  have hgA : AnalyticOnNhd ℂ g (ball 0 R) := hg.analyticOnNhd isOpen_ball
  have hg0 : ∀ z ∈ ball (0 : ℂ) R, g z ≠ 0 := fun z hz h0 => hS (h0 ▸ h_bound_instance z hz)
  have pow_g_plus_one_pos : ∀ z ∈ ball (0 : ℂ) R, 0 < squared_norm_sum_main_multivariable_approximation (g z) := fun z hz => norm_pos_on_sphere (hg0 z hz)
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set f : ℂ → ℂ := fun ζ => ((-(1 / 2) * Real.log (squared_norm_sum_main_multivariable_approximation (g ((r : ℂ) * ζ))) : ℝ) : ℂ) with h_def_f
  have hmem : ∀ ζ ∈ sphere (0 : ℂ) 1, (r : ℂ) * ζ ∈ ball (0 : ℂ) R := by
    intro ζ hζ
    rw [mem_sphere_zero_iff_norm] at hζ
    rw [mem_ball_zero_iff, norm_mul, hζ, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_one]
    exact hrR
  have hfA : AnalyticOnNhd ℝ f (sphere 0 1) := by
    intro ζ hζ
    have h1 : AnalyticAt ℂ (fun ζ => g ((r : ℂ) * ζ)) ζ :=
      (hgA _ (hmem ζ hζ)).comp (f := fun ζ : ℂ => (r : ℂ) * ζ) (by fun_prop)
    have h3 : AnalyticAt ℝ (fun ζ => Real.log (squared_norm_sum_main_multivariable_approximation (g ((r : ℂ) * ζ)))) ζ :=
      (_root_.analyticAt_log (pow_g_plus_one_pos _ (hmem ζ hζ))).comp
        (f := fun ζ => squared_norm_sum_main_multivariable_approximation (g ((r : ℂ) * ζ))) (norm_sq_real_analytic_composition h1)
    exact (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.mul h3)
  obtain ⟨a, b, ha, hb, hab⟩ := h_finrank_le_s f hfA
  set h₀ : ℂ → ℂ := fun z => a (z / r) + b (z / r) with hh₀
  set h : ℂ → ℂ := fun z => h₀ z - ((h₀ 0).im : ℂ) * I with hh
  have hdiff : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ h z := by
    intro z hz
    have hz' : z / r ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff] at hz ⊢
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_le_one hr]; exact hz
    have hq : DifferentiableAt ℂ (fun z : ℂ => z / r) z := by fun_prop
    exact (((ha _ hz').differentiableAt.comp z hq).add
      ((hb _ hz').differentiableAt.comp z hq)).sub_const _
  have hasFDeriv_re_of_hasDerivAt : ∀ z ∈ sphere (0 : ℂ) r, (h z).re = -(1 / 2) * Real.log (squared_norm_sum_main_multivariable_approximation (g z)) := by
    intro z hz
    have coordinate_satisfies_H : z / r ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm] at hz ⊢
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, hz, div_self hr.ne']
    have e := congrArg Complex.re (hab _ coordinate_satisfies_H)
    have h_log_deriv_eq_2 : (r : ℂ) * (z / r) = z := by field_simp
    simp only [h_def_f, h_log_deriv_eq_2, Complex.ofReal_re, Complex.add_re, Complex.star_def,
      Complex.conj_re] at e
    simp only [hh, hh₀, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linarith
  set G : ℂ → complex_vector_main_multivariable_approximation N := fun z => exp (h z) • g z with h_indicator_def
  have hgd : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ g z := fun z hz =>
    hg.differentiableAt (isOpen_ball.mem_nhds (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hz))
  have h_log_height_bound_10 : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ G z := fun z hz =>
    ((hdiff z hz).cexp).smul (hgd z hz)
  have h_diff_on_ball : DifferentiableOn ℂ G (ball 0 r) := fun z hz =>
    (h_log_height_bound_10 z (ball_subset_closedBall hz)).differentiableWithinAt
  have h_norm_sum_eq_2 : ∀ z, squared_norm_sum_main_multivariable_approximation (G z) = Real.exp (2 * (h z).re) * squared_norm_sum_main_multivariable_approximation (g z) := by
    intro z
    rw [h_indicator_def, norm_sq_smul_norm_sq_properties_and_scaling, Complex.norm_exp, ← Real.exp_nat_mul]
    norm_num
  have norm_pos_2 : ∀ z ∈ closedBall (0 : ℂ) r, 0 < squared_norm_sum_main_multivariable_approximation (G z) := fun z hz => by
    rw [h_norm_sum_eq_2]; exact mul_pos (Real.exp_pos _) (pow_g_plus_one_pos z (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hz))
  have h_sphere_subset : ∀ z ∈ sphere (0 : ℂ) r, squared_norm_sum_main_multivariable_approximation (G z) = 1 := by
    intro z hz
    have hp := pow_g_plus_one_pos z (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (sphere_subset_closedBall hz))
    rw [h_norm_sum_eq_2, hasFDeriv_re_of_hasDerivAt z hz, show 2 * (-(1 / 2) * Real.log (squared_norm_sum_main_multivariable_approximation (g z))) = -Real.log (squared_norm_sum_main_multivariable_approximation (g z)) by ring,
      Real.exp_neg, Real.exp_log hp, inv_mul_cancel₀ hp.ne']
  have hypothesis_name : ∀ i, ∀ z ∈ ball (0 : ℂ) r, ‖G z i‖ ≤ 1 := by
    intro i z hz
    have hD : DiffContOnCl ℂ (fun z => G z i) (ball 0 r) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball 0 hr.ne']
      intro w hw
      exact (differentiableAt_pi.1 (h_log_height_bound_10 w hw) i).differentiableWithinAt
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hD (fun w hw => ?_)
      (subset_closure hz)
    rw [frontier_ball 0 hr.ne'] at hw
    have h1 : ‖G w i‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation (G w) := Finset.single_le_sum (f := fun j => ‖G w j‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i)
    rw [h_sphere_subset w hw] at h1
    nlinarith [norm_nonneg (G w i)]
  set v : ℂ → ℝ := (fun z => Real.log (squared_norm_sum_main_multivariable_approximation (G z))) -
    ((fun t : ℝ => (B + 1) * (t - r ^ 2)) ∘ fun y : ℂ => ‖y‖ ^ 2) with h_composed_bound
  have cone_witt_cond : ∀ z, ContDiffAt ℝ 2 ((fun t : ℝ => (B + 1) * (t - r ^ 2)) ∘ fun y : ℂ => ‖y‖ ^ 2) z :=
    fun z => ((contDiff_const.mul (contDiff_id.sub contDiff_const)).comp (contDiff_norm_sq ℝ)).contDiffAt
  have first_map_eq : ∀ z ∈ ball (0 : ℂ) r, ContDiffAt ℝ 2 (fun z => Real.log (squared_norm_sum_main_multivariable_approximation (G z))) z := by
    intro z hz
    have h_continuous_on_6 : ContDiffAt ℝ 2 G z :=
      ((h_diff_on_ball.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hz)).restrict_scalars ℝ
    exact (norm_sq_smooth.contDiffAt.comp z h_continuous_on_6).log (norm_pos_2 z (ball_subset_closedBall hz)).ne'
  have hvc : ∀ z ∈ ball (0 : ℂ) r, ContDiffAt ℝ 2 v z := fun z hz => (first_map_eq z hz).sub (cone_witt_cond z)
  have hneg : ∀ z ∈ ball (0 : ℂ) r, complex_hessian_quadratic_form_main_multivariable_approximation v z 1 < 0 := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have gz_nonzero : G z ≠ 0 := fun h0 => by simpa [h0, squared_norm_sum_main_multivariable_approximation] using norm_pos_2 z hz'
    rw [h_composed_bound, quadratic_defect_subtractive (first_map_eq z hz) (cone_witt_cond z), second_derivative_linear_composition hL]
    have norm_inv_two_complex_le_one : ContDiffAt ℝ 2 (fun w : complex_vector_main_multivariable_approximation N => Real.log (squared_norm_sum_main_multivariable_approximation w)) (G z) :=
      norm_sq_smooth.contDiffAt.log (norm_pos_2 z hz').ne'
    have analytic_at_g : AnalyticAt ℂ G z := h_diff_on_ball.analyticOnNhd isOpen_ball z hz
    have e1 := hL.2.1 ℂ (complex_vector_main_multivariable_approximation N) (fun w : complex_vector_main_multivariable_approximation N => Real.log (squared_norm_sum_main_multivariable_approximation w)) G z 1 norm_inv_two_complex_le_one analytic_at_g
    have e2 := (((hG N 0).2 (G z) gz_nonzero).2 (fderiv ℂ G z 1)).1
    have homogeneous_poly_deriv_at_zero : HasDerivAt G (exp (h z) • deriv g z + (exp (h z) * deriv h z) • g z) z :=
      ((hdiff z hz').hasDerivAt.cexp).smul (hgd z hz').hasDerivAt
    have eval_rename_sum_inr_eq_aeval_map : fderiv ℂ G z 1 = exp (h z) • deriv g z + (exp (h z) * deriv h z) • g z :=
      homogeneous_poly_deriv_at_zero.deriv
    have bounded_rational_projection_with_lifting_main_implication_chains := (((hG N 0).2 (g z) (hg0 z (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hz'))).2 (deriv g z)).2.2.2 (exp (h z))
      (exp (h z) * deriv h z) (exp_ne_zero _)
    have main_implication_chain_main_implication_chains_2 : complex_hessian_quadratic_form_main_multivariable_approximation (fun z => Real.log (squared_norm_sum_main_multivariable_approximation (G z))) z 1 = normalized_schur_complement (g z) (deriv g z) := by
      change complex_hessian_quadratic_form_main_multivariable_approximation ((fun w : complex_vector_main_multivariable_approximation N => Real.log (squared_norm_sum_main_multivariable_approximation w)) ∘ G) z 1 = _
      rw [e1, e2, eval_rename_sum_inr_eq_aeval_map]; exact bounded_rational_projection_with_lifting_main_implication_chains
    rw [main_implication_chain_main_implication_chains_2]
    linarith [schur_complement_nonneg z (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hz')]
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ z ∈ sphere (0 : ℂ) r, 0 ≤ v z := by
    intro z hz
    have hn : ‖z‖ = r := by simpa using hz
    simp [h_composed_bound, h_sphere_subset z hz, hn]
  have hcont : ContinuousOn v (closedBall 0 r) := by
    have h_continuous_on_6 : ContinuousOn G (closedBall 0 r) := fun z hz => (h_log_height_bound_10 z hz).continuousAt.continuousWithinAt
    refine ContinuousOn.sub ?_ ?_
    · exact ((norm_sq_smooth.continuous.comp_continuousOn h_continuous_on_6)).log (fun z hz => (norm_pos_2 z hz).ne')
    · exact ((continuous_const.mul (continuous_id.sub continuous_const)).comp
        (continuous_norm.pow 2)).continuousOn
  have exists_orthogonal_nilpotent_element := maximum_principle_subharmonic_2.maximum_principle_subharmonic hvc hcont hneg homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  refine ⟨h, fun z hz => (hdiff z (ball_subset_closedBall hz)).differentiableWithinAt, by simp [hh],
    fun z hz => ⟨?_, ?_⟩⟩
  · have hz' := ball_subset_closedBall hz
    have h0 := exists_orthogonal_nilpotent_element z hz'
    simp only [h_composed_bound, Pi.sub_apply, Function.comp_apply] at h0
    have hle : -(B + 1) * r ^ 2 ≤ Real.log (squared_norm_sum_main_multivariable_approximation (G z)) := by nlinarith [norm_nonneg z]
    calc Real.exp (-(B + 1) * r ^ 2) ≤ Real.exp (Real.log (squared_norm_sum_main_multivariable_approximation (G z))) := Real.exp_le_exp.2 hle
      _ = squared_norm_sum_main_multivariable_approximation (G z) := Real.exp_log (norm_pos_2 z hz')
  · change squared_norm_sum_main_multivariable_approximation (G z) ≤ N
    unfold squared_norm_sum_main_multivariable_approximation
    calc ∑ i, ‖G z i‖ ^ 2 ≤ ∑ _i : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => pow_le_one₀ (norm_nonneg _) (hypothesis_name i z hz)
      _ = N := by simp

end bounded_height_framework.main_multivariable_approximation.norm_sq_and_quadratic_defect_auxiliary
