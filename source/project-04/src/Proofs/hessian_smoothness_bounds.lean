import Proofs.subharmonic_viscosity

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation.hessian_and_smoothness

open bounded_height_framework.main_multivariable_approximation

section section_start_22

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma contDiff_two_implies_fderiv_differentiable {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (fderiv ℝ f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

private lemma quadratic_defect_additive {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (y v : E) :
    complex_hessian_quadratic_form_main_multivariable_approximation (fun z => f z + g z) y v = complex_hessian_quadratic_form_main_multivariable_approximation f y v + complex_hessian_quadratic_form_main_multivariable_approximation g y v := by
  have h : (fderiv ℝ fun z => f z + g z) = fun z => fderiv ℝ f z + fderiv ℝ g z :=
    funext fun z => fderiv_add (hf.differentiable (by norm_num) z) (hg.differentiable (by norm_num) z)
  have h2 : fderiv ℝ (fun z => fderiv ℝ f z + fderiv ℝ g z) y =
      fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y :=
    fderiv_add (contDiff_two_implies_fderiv_differentiable hf y) (contDiff_two_implies_fderiv_differentiable hg y)
  simp only [complex_hessian_quadratic_form_main_multivariable_approximation, h, h2, add_apply]
  ring

private lemma lebesgue_measure_scalar_mult {f : E → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (y v : E) :
    complex_hessian_quadratic_form_main_multivariable_approximation (fun z => c * f z) y v = c * complex_hessian_quadratic_form_main_multivariable_approximation f y v := by
  have h : (fderiv ℝ fun z => c * f z) = fun z => c • fderiv ℝ f z :=
    funext fun z => fderiv_const_mul (hf.differentiable (by norm_num) z) c
  have h2 : fderiv ℝ (fun z => c • fderiv ℝ f z) y = c • fderiv ℝ (fderiv ℝ f) y :=
    fderiv_const_smul (contDiff_two_implies_fderiv_differentiable hf y) c
  simp only [complex_hessian_quadratic_form_main_multivariable_approximation, h, h2, smul_apply, smul_eq_mul]
  ring

private lemma second_deriv_const_add (f : E → ℝ) (c : ℝ) (y v : E) :
    complex_hessian_quadratic_form_main_multivariable_approximation (fun z => f z + c) y v = complex_hessian_quadratic_form_main_multivariable_approximation f y v := by
  have h : (fderiv ℝ fun z => f z + c) = fderiv ℝ f := funext fun z => fderiv_add_const c
  simp only [complex_hessian_quadratic_form_main_multivariable_approximation, h]

private lemma re_as_continuous_linear_map : (fun c : ℂ => c.re) = ⇑reCLM := funext fun c => (reCLM_apply c).symm

private lemma second_derivative_of_re_is_zero (x u : ℂ) : complex_hessian_quadratic_form_main_multivariable_approximation (fun c : ℂ => c.re) x u = 0 := by
  have h : fderiv ℝ (fun c : ℂ => c.re) = fun _ => reCLM := by
    rw [re_as_continuous_linear_map]; exact funext fun _ => reCLM.fderiv
  simp [complex_hessian_quadratic_form_main_multivariable_approximation, h]

end section_start_22

private lemma cone_squared_norm_nonnegativity {ι : Type} [Fintype ι] (u : ι → ℂ) : 0 ≤ squared_norm_sum_main_multivariable_approximation u :=
  Finset.sum_nonneg fun i _ => by positivity

private lemma norm_squared_upper_bound_norm_integral_bounds_2 {n : ℕ} (u : complex_vector_main_multivariable_approximation n) : ‖u‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation u := by
  have h : ‖u‖ ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation u) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun k => ‖u k‖ ^ 2) (fun k _ => by positivity) (Finset.mem_univ i)
  calc ‖u‖ ^ 2 ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation u) ^ 2 := by gcongr
    _ = squared_norm_sum_main_multivariable_approximation u := Real.sq_sqrt (cone_squared_norm_nonnegativity u)

private lemma singleton_hessian_and_smoothness (c : ℂ) : squared_norm_sum_main_multivariable_approximation (fun _ : Fin 1 => c) = ‖c‖ ^ 2 := by
  simp [squared_norm_sum_main_multivariable_approximation]

private lemma norm_sq_smooth {ι : Type} [Fintype ι] : ContDiff ℝ ∞ (squared_norm_sum_main_multivariable_approximation : (ι → ℂ) → ℝ) := by
  unfold squared_norm_sum_main_multivariable_approximation
  refine ContDiff.sum fun i _ => ?_
  exact (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private lemma two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := by
  exact WithTop.coe_le_coe.2 le_top

theorem maximum_principle_polynomial_bound (hL : second_derivative_axioms) {n : ℕ} {Ω : Set (complex_vector_main_multivariable_approximation n)} {w : complex_vector_main_multivariable_approximation n → ℝ}
    (sym_implies : IsOpen Ω) (hw : usc_locally_bounded_below Ω w) (ht : viscosity_subsolution Ω w) {y v : complex_vector_main_multivariable_approximation n} (fatou_component : v ≠ 0)
    (hD : ∀ ζ ∈ closedBall (0 : ℂ) 1, y + ζ • v ∈ Ω) (P : Polynomial ℂ)
    (hP : ∀ ζ ∈ sphere (0 : ℂ) 1, w (y + ζ • v) ≤ (P.eval ζ).re) : w y ≤ (P.eval 0).re := by
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    exact fatou_component (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  set L : complex_vector_main_multivariable_approximation n →L[ℂ] ℂ := (v j)⁻¹ • ContinuousLinearMap.proj j with hessian_def
  have h_fderiv_dot : L v = 1 := by simp [hessian_def, hj]
  set T : complex_vector_main_multivariable_approximation n →L[ℂ] complex_vector_main_multivariable_approximation n := ContinuousLinearMap.id ℂ (complex_vector_main_multivariable_approximation n) - L.smulRight v with ht_def
  have h_moller_condition : T v = 0 := by simp [ht_def, h_fderiv_dot]
  set Lp : complex_vector_main_multivariable_approximation n →L[ℂ] complex_vector_main_multivariable_approximation 1 := ContinuousLinearMap.pi fun _ => L with lp_def
  have hsub : ∀ z, z - y = (L z - L y) • v + (T z - T y) := by
    intro z
    simp only [ht_def, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, sub_smul]
    abel
  have hdist : ∀ z, dist z (y + (L z - L y) • v) = ‖T z - T y‖ := by
    intro z
    rw [dist_eq_norm]
    congr 1
    rw [sub_add_eq_sub_sub, hsub z]
    abel
  have hLp : ∀ z, squared_norm_sum_main_multivariable_approximation (Lp z - Lp y) = ‖L z - L y‖ ^ 2 := by
    intro z
    have : Lp z - Lp y = fun _ => L z - L y := funext fun _ => by simp [lp_def]
    rw [this, singleton_hessian_and_smoothness]
  set m := (w y - (P.eval 0).re) / 2 with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  have hdc_2 : IsCompact ((fun ζ : ℂ => y + ζ • v) '' closedBall 0 1) :=
    (isCompact_closedBall 0 1).image (by fun_prop)
  have h_image_subset_2 : (fun ζ : ℂ => y + ζ • v) '' closedBall 0 1 ⊆ Ω := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact hD ζ hζ
  obtain ⟨δ0, h_delta_nonneg, h_coefficient_nonneg⟩ := hdc_2.exists_thickening_subset_open sym_implies h_image_subset_2
  set G : complex_vector_main_multivariable_approximation n → ℝ := fun z => (P.eval (L z - L y)).re with hG
  have h_continuous_on_6 : Continuous G := Complex.continuous_re.comp (P.continuous.comp (by fun_prop))
  have h_im_pos_2 : UpperSemicontinuousOn (fun z => w z + -G z) Ω :=
    hw.1.add h_continuous_on_6.neg.continuousOn.upperSemicontinuousOn
  obtain ⟨u, hu, h_preimage_mem_4⟩ := upperSemicontinuousOn_iff_preimage_Iio.1 h_im_pos_2 m
  have h_divisibility_2 : IsCompact ((fun ζ : ℂ => y + ζ • v) '' sphere 0 1) :=
    (isCompact_sphere 0 1).image (by fun_prop)
  have h_exists_13 : (fun ζ : ℂ => y + ζ • v) '' sphere 0 1 ⊆ Ω ∩ u := by
    rintro _ ⟨ζ, hζ, rfl⟩
    rw [← h_preimage_mem_4]
    refine ⟨hD ζ (sphere_subset_closedBall hζ), ?_⟩
    have h_mem_l : L (y + ζ • v) - L y = ζ := by simp [h_fderiv_dot]
    show w _ + -G _ < m
    simp only [hG, h_mem_l]
    linarith [hP ζ hζ]
  obtain ⟨intermediate_field_witness, hδ1, coeff_one_eq⟩ := h_divisibility_2.exists_thickening_subset_open (sym_implies.inter hu) h_exists_13
  set η := min δ0 intermediate_field_witness / 2 with eta_def_2
  have h_cc_nonzero : 0 < η := by rw [eta_def_2]; exact half_pos (lt_min h_delta_nonneg hδ1)
  have eta_lt_delta0 : η < δ0 := by rw [eta_def_2]; linarith [min_le_left δ0 intermediate_field_witness]
  have h_eta_lt : η < intermediate_field_witness := by rw [eta_def_2]; linarith [min_le_right δ0 intermediate_field_witness]
  set K := {z : complex_vector_main_multivariable_approximation n | ‖L z - L y‖ ≤ 1 ∧ ‖T z - T y‖ ≤ η} with h_k_def_2
  have y_hyp : y ∈ K := by simp [h_k_def_2, h_cc_nonzero.le]
  have tsupport_subset_x : K ⊆ Ω := by
    intro z hz
    apply h_coefficient_nonneg
    rw [mem_thickening_iff]
    exact ⟨y + (L z - L y) • v, ⟨L z - L y, by simpa using hz.1, rfl⟩, by rw [hdist]; linarith [hz.2]⟩
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · show IsClosed ({z : complex_vector_main_multivariable_approximation n | ‖L z - L y‖ ≤ 1} ∩ {z : complex_vector_main_multivariable_approximation n | ‖T z - T y‖ ≤ η})
      exact (isClosed_le (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) continuous_const)
    · refine (isBounded_closedBall (x := y) (r := ‖v‖ + η)).subset fun z hz => ?_
      rw [mem_closedBall, dist_eq_norm, hsub z]
      calc ‖(L z - L y) • v + (T z - T y)‖ ≤ ‖L z - L y‖ * ‖v‖ + ‖T z - T y‖ :=
            (norm_add_le _ _).trans (by rw [norm_smul])
        _ ≤ 1 * ‖v‖ + η := by gcongr; exacts [hz.1, hz.2]
        _ = ‖v‖ + η := by ring
  obtain ⟨q, h_q_eval_y_in_k, hq⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨y, y_hyp⟩ hKc (hw.1.mono tsupport_subset_x)
  obtain ⟨R, hR⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    P.continuous.continuousOn
  have hGK : ∀ z ∈ K, -R ≤ G z := by
    intro z hz
    have h1 := hR (L z - L y) (by simpa using hz.1)
    have h2 := Complex.abs_re_le_norm (P.eval (L z - L y))
    simp only [hG]
    linarith [neg_abs_le (P.eval (L z - L y)).re]
  set ε := m / 2 with hε
  set A := (|w q| + |R| + m) / η ^ 2 with hA
  have h_poly_coeff_nonneg : 0 ≤ A := by rw [hA]; positivity
  have eta_sq_eq_sum : A * η ^ 2 = |w q| + |R| + m := by rw [hA]; field_simp
  set f2 : complex_vector_main_multivariable_approximation n → ℝ := fun z => squared_norm_sum_main_multivariable_approximation (Lp z - Lp y) with hf2
  set parametric_hypotheses_imply_cardinality_bound : complex_vector_main_multivariable_approximation n → ℝ := fun z => squared_norm_sum_main_multivariable_approximation (T z - T y) with degree_bound_result
  set ψ : complex_vector_main_multivariable_approximation n → ℝ := fun z => G z + -ε * f2 z + A * parametric_hypotheses_imply_cardinality_bound z + ε with hψ
  have hPs : ContDiff ℝ ∞ (fun c : ℂ => P.eval c) := (P.differentiable.contDiff).restrict_scalars ℝ
  have h_q_2 : ContDiff ℝ ∞ G := by
    have h1 : ContDiff ℝ ∞ (fun z : complex_vector_main_multivariable_approximation n => L z - L y) :=
      (L.restrictScalars ℝ).contDiff.sub contDiff_const
    exact reCLM.contDiff.comp (hPs.comp h1)
  have h_cont_diff_8 : ContDiff ℝ ∞ f2 := norm_sq_smooth.comp ((Lp.restrictScalars ℝ).contDiff.sub contDiff_const)
  have h_smooth_31 : ContDiff ℝ ∞ parametric_hypotheses_imply_cardinality_bound := norm_sq_smooth.comp ((T.restrictScalars ℝ).contDiff.sub contDiff_const)
  have hψs : ContDiff ℝ ∞ ψ := ((h_q_2.add (contDiff_const.mul h_cont_diff_8)).add (contDiff_const.mul h_smooth_31)).add
    contDiff_const
  have h_main_hypothesis_2 : ∀ p, complex_hessian_quadratic_form_main_multivariable_approximation ψ p v = -ε := by
    intro p
    have two : ∀ f : complex_vector_main_multivariable_approximation n → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ 2 f := fun f hf => hf.of_le two_le_infty
    have h_min_spec : complex_hessian_quadratic_form_main_multivariable_approximation G p v = 0 := by
      have hga : AnalyticAt ℂ ((fun c => P.eval c) ∘ fun z : complex_vector_main_multivariable_approximation n => L z - L y) p :=
        (P.differentiable.analyticAt _).comp ((L.analyticAt p).sub analyticAt_const)
      have := hL.2.1 (complex_vector_main_multivariable_approximation n) ℂ (fun c : ℂ => c.re) (fun z => P.eval (L z - L y)) p v
        (reCLM.contDiff.contDiffAt.of_le two_le_infty |>.congr_of_eventuallyEq
          (Eventually.of_forall fun c => (reCLM_apply c))) hga
      rw [second_derivative_of_re_is_zero] at this
      exact this
    have h_hessian_eq_2 : complex_hessian_quadratic_form_main_multivariable_approximation f2 p v = 1 := by
      change complex_hessian_quadratic_form_main_multivariable_approximation (squared_norm_sum_main_multivariable_approximation ∘ fun z => Lp z - Lp y) p v = 1
      have hga : AnalyticAt ℂ (fun z : complex_vector_main_multivariable_approximation n => Lp z - Lp y) p := (Lp.analyticAt p).sub analyticAt_const
      have := hL.2.1 (complex_vector_main_multivariable_approximation n) (complex_vector_main_multivariable_approximation 1) squared_norm_sum_main_multivariable_approximation (fun z => Lp z - Lp y) p v
        ((norm_sq_smooth.of_le two_le_infty).contDiffAt) hga
      have hd : fderiv ℂ (fun z : complex_vector_main_multivariable_approximation n => Lp z - Lp y) p v = fun _ => 1 := by
        rw [fderiv_sub_const, Lp.fderiv]
        funext i
        simp [lp_def, h_fderiv_dot]
      rw [hd, (hL.2.2.2 1 _ _).1, singleton_hessian_and_smoothness] at this
      simpa using this
    have h_hessian_zero : complex_hessian_quadratic_form_main_multivariable_approximation parametric_hypotheses_imply_cardinality_bound p v = 0 := by
      change complex_hessian_quadratic_form_main_multivariable_approximation (squared_norm_sum_main_multivariable_approximation ∘ fun z => T z - T y) p v = 0
      have hga : AnalyticAt ℂ (fun z : complex_vector_main_multivariable_approximation n => T z - T y) p := (T.analyticAt p).sub analyticAt_const
      have := hL.2.1 (complex_vector_main_multivariable_approximation n) (complex_vector_main_multivariable_approximation n) squared_norm_sum_main_multivariable_approximation (fun z => T z - T y) p v
        ((two _ norm_sq_smooth).contDiffAt) hga
      have hd : fderiv ℂ (fun z : complex_vector_main_multivariable_approximation n => T z - T y) p v = 0 := by
        rw [fderiv_sub_const, T.fderiv, h_moller_condition]
      rw [hd, (hL.2.2.2 n _ _).1] at this
      simpa [squared_norm_sum_main_multivariable_approximation] using this
    rw [hψ, second_deriv_const_add, quadratic_defect_additive (two _ (h_q_2.add (contDiff_const.mul h_cont_diff_8))) (two _ (contDiff_const.mul h_smooth_31)),
      quadratic_defect_additive (two _ h_q_2) (two _ (contDiff_const.mul h_cont_diff_8)), lebesgue_measure_scalar_mult (two _ h_cont_diff_8),
      lebesgue_measure_scalar_mult (two _ h_smooth_31), h_min_spec, h_hessian_eq_2, h_hessian_zero]
    ring
  have h_tendsto_6 : (w - ψ) = fun z => w z + -ψ z := funext fun z => by simp [sub_eq_add_neg]
  have h_upper_semicontinuous : UpperSemicontinuousOn (fun z => w z + -ψ z) K :=
    (hw.1.mono tsupport_subset_x).add hψs.continuous.neg.continuousOn.upperSemicontinuousOn
  obtain ⟨p, hp_w, hp⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨y, y_hyp⟩ hKc h_upper_semicontinuous
  have hy_component : ψ y = (P.eval 0).re + ε := by simp [hψ, hG, hf2, degree_bound_result, squared_norm_sum_main_multivariable_approximation]
  have hpy : w y + -ψ y ≤ w p + -ψ p := isMaxOn_iff.1 hp y y_hyp
  have h_psi_eq : G p + -ε * ‖L p - L y‖ ^ 2 + A * squared_norm_sum_main_multivariable_approximation (T p - T y) + ε = ψ p := by simp [hψ, hf2, degree_bound_result, hLp]
  have h_sum_nonneg_5 := cone_squared_norm_nonnegativity (T p - T y)
  have hζ1 : ‖L p - L y‖ < 1 := by
    refine lt_of_le_of_ne hp_w.1 fun heq => ?_
    have hpV : p ∈ Ω ∩ u := by
      apply coeff_one_eq
      rw [mem_thickening_iff]
      exact ⟨y + (L p - L y) • v, ⟨L p - L y, by simpa using heq, rfl⟩, by rw [hdist]; linarith [hp_w.2]⟩
    have hlt' : w p + -G p < m := by
      have : p ∈ Ω ∩ (fun z => w z + -G z) ⁻¹' Iio m := by rw [h_preimage_mem_4]; exact hpV
      exact this.2
    rw [heq, one_pow, mul_one] at h_psi_eq
    have h_sub_ne_zero := mul_nonneg h_poly_coeff_nonneg h_sum_nonneg_5
    linarith
  have analytic_approx : ‖T p - T y‖ < η := by
    refine lt_of_le_of_ne hp_w.2 fun heq => ?_
    have h1 : η ^ 2 ≤ squared_norm_sum_main_multivariable_approximation (T p - T y) := heq ▸ norm_squared_upper_bound_norm_integral_bounds_2 _
    have h2 : A * η ^ 2 ≤ A * squared_norm_sum_main_multivariable_approximation (T p - T y) := mul_le_mul_of_nonneg_left h1 h_poly_coeff_nonneg
    have h3 : ‖L p - L y‖ ^ 2 ≤ 1 := by
      have := hp_w.1
      nlinarith [norm_nonneg (L p - L y)]
    have h4 := hGK p hp_w
    have h5 : w p ≤ w q := isMaxOn_iff.1 hq p hp_w
    have reduction_coordinate_height_dichotomy := le_abs_self (w q)
    have h7 := le_abs_self R
    have z_sub_x_ne_zero : ε * ‖L p - L y‖ ^ 2 ≤ ε * 1 := mul_le_mul_of_nonneg_left h3 (by rw [hε]; linarith)
    rw [neg_mul] at h_psi_eq
    linarith
  have is_min_on_point : K ∈ 𝓝 p := by
    have hUo : IsOpen ({z : complex_vector_main_multivariable_approximation n | ‖L z - L y‖ < 1} ∩ {z : complex_vector_main_multivariable_approximation n | ‖T z - T y‖ < η}) :=
      (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)
    exact Filter.mem_of_superset (hUo.mem_nhds ⟨hζ1, analytic_approx⟩) fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hloc : IsLocalMax (w - ψ) p := by rw [h_tendsto_6]; exact hp.isLocalMax is_min_on_point
  have := ht p (tsupport_subset_x hp_w) ψ hψs hloc v
  rw [h_main_hypothesis_2 p] at this
  linarith

end bounded_height_framework.main_multivariable_approximation.hessian_and_smoothness
