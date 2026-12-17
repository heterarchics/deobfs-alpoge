import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation.derivative_norm_integrability

variable {n : ℕ}

theorem aes_strongly_measurable_composition_with_smooth_function {Ω : Set (complex_vector_main_multivariable_approximation n)} (sym_implies : IsOpen Ω) {f : complex_vector_main_multivariable_approximation n → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    {v : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n} (boolean_component_weight : AEStronglyMeasurable v (volume.restrict Ω)) :
    AEStronglyMeasurable (fun y => complex_hessian_quadratic_form_main_multivariable_approximation f y (v y)) (volume.restrict Ω) := by
  have h1 : ContDiffOn ℝ 1 (fun y => fderiv ℝ f y) Ω := hf.fderiv_of_isOpen sym_implies (WithTop.coe_le_coe.2 le_top)
  have h2 : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ f) y) Ω := h1.continuousOn_fderiv_of_isOpen sym_implies le_rfl
  have hD := h2.aestronglyMeasurable (μ := volume) sym_implies.measurableSet
  have hc1 : Continuous (fun p : (complex_vector_main_multivariable_approximation n →L[ℝ] complex_vector_main_multivariable_approximation n →L[ℝ] ℝ) × complex_vector_main_multivariable_approximation n => p.1 p.2 p.2) :=
    (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
  have norm_inv_two_complex_le_one : Continuous (fun p : (complex_vector_main_multivariable_approximation n →L[ℝ] complex_vector_main_multivariable_approximation n →L[ℝ] ℝ) × complex_vector_main_multivariable_approximation n => p.1 (I • p.2) (I • p.2)) :=
    (continuous_fst.clm_apply (continuous_snd.const_smul I)).clm_apply (continuous_snd.const_smul I)
  exact ((hc1.add norm_inv_two_complex_le_one).div_const 4).comp_aestronglyMeasurable (hD.prodMk boolean_component_weight)

theorem standard_basis_unit_norm (j : Fin n) : ‖(standard_basis_vector_main_multivariable_approximation j : complex_vector_main_multivariable_approximation n)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  by_cases h : i = j
  · subst h; simp [standard_basis_vector_main_multivariable_approximation]
  · simp [standard_basis_vector_main_multivariable_approximation, h]

theorem fderiv_real_to_complex_derivative_norm_integrability {f : complex_vector_main_multivariable_approximation n → ℝ} {y : complex_vector_main_multivariable_approximation n} (hf : DifferentiableAt ℝ f y) :
    fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) :=
  (ofRealCLM.hasFDerivAt.comp y hf.hasFDerivAt).fderiv

theorem complex_derivative_norm_bound_real_valued {f : complex_vector_main_multivariable_approximation n → ℝ} {y : complex_vector_main_multivariable_approximation n} (hf : DifferentiableAt ℝ f y) (v : complex_vector_main_multivariable_approximation n) :
    ‖complex_anti_holomorphic_derivative (fun z => (f z : ℂ)) y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := by
  have h1 : ‖fderiv ℝ f y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := (fderiv ℝ f y).le_opNorm v
  have h2 : ‖fderiv ℝ f y (I • v)‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := by
    simpa [norm_smul] using (fderiv ℝ f y).le_opNorm (I • v)
  simp only [complex_anti_holomorphic_derivative, fderiv_real_to_complex_derivative_norm_integrability hf, ContinuousLinearMap.comp_apply, ofRealCLM_apply]
  rw [norm_div]
  have h3 := norm_sub_le ((fderiv ℝ f y v : ℂ)) (I * (fderiv ℝ f y (I • v) : ℂ))
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real] at h3
  simp only [Complex.norm_ofNat]
  linarith

theorem holomorphic_derivative_norm_bound_real_valued {f : complex_vector_main_multivariable_approximation n → ℝ} {y : complex_vector_main_multivariable_approximation n} (hf : DifferentiableAt ℝ f y) (v : complex_vector_main_multivariable_approximation n) :
    ‖complex_holomorphic_derivative (fun z => (f z : ℂ)) y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := by
  have h1 : ‖fderiv ℝ f y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := (fderiv ℝ f y).le_opNorm v
  have h2 : ‖fderiv ℝ f y (I • v)‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := by
    simpa [norm_smul] using (fderiv ℝ f y).le_opNorm (I • v)
  simp only [complex_holomorphic_derivative, fderiv_real_to_complex_derivative_norm_integrability hf, ContinuousLinearMap.comp_apply, ofRealCLM_apply]
  rw [norm_div]
  have h3 := norm_add_le ((fderiv ℝ f y v : ℂ)) (I * (fderiv ℝ f y (I • v) : ℂ))
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real] at h3
  simp only [Complex.norm_ofNat]
  linarith

theorem finite_cauchy_schwarz_inequality (a c : Fin n → ℂ) : ‖∑ j, a j * c j‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation a * squared_norm_sum_main_multivariable_approximation c := by
  unfold squared_norm_sum_main_multivariable_approximation
  calc ‖∑ j, a j * c j‖ ^ 2 ≤ (∑ j, ‖a j‖ * ‖c j‖) ^ 2 := by
        gcongr; exact (norm_sum_le _ _).trans (by simp)
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem norm_sub_sq_bound (a c : ℂ) : ‖a - c‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
  nlinarith [norm_sub_le a c, norm_nonneg a, norm_nonneg c, norm_nonneg (a - c), sq_nonneg (‖a‖ - ‖c‖)]

theorem entry_bounded_by_norm (v : complex_vector_main_multivariable_approximation n) (l : Fin n) : ‖v l‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation v := by
  unfold squared_norm_sum_main_multivariable_approximation
  exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ l)

theorem integrable_of_compact_support_bound_derivative_norm_integrability {Ω K : Set (complex_vector_main_multivariable_approximation n)} (hK : IsCompact K)
    {f : complex_vector_main_multivariable_approximation n → ℂ} (hf : AEStronglyMeasurable f (volume.restrict Ω)) (h0 : ∀ y ∉ K, f y = 0)
    {g : complex_vector_main_multivariable_approximation n → ℝ} (hg0 : ∀ y, 0 ≤ g y) (hg : ∫⁻ y in Ω, ENNReal.ofReal (g y) ≠ ⊤) {M : ℝ}
    (hfg : ∀ y ∈ K, ‖f y‖ ≤ M * (g y + 1)) : Integrable f (volume.restrict Ω) := by
  refine ⟨hf, ?_⟩
  have hM : ∀ y, ‖f y‖ₑ ≤ ENNReal.ofReal M * (ENNReal.ofReal (g y) + K.indicator 1 y) := by
    intro y
    by_cases hy : y ∈ K
    · rw [← ofReal_norm, indicator_of_mem hy, Pi.one_apply, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (hg0 y) zero_le_one, ← ENNReal.ofReal_mul' (by linarith [hg0 y])]
      exact ENNReal.ofReal_le_ofReal (hfg y hy)
    · simp [h0 y hy]
  have term_hrcbtm : MeasurableSet K := hK.measurableSet
  calc ∫⁻ y, ‖f y‖ₑ ∂(volume.restrict Ω) ≤ ∫⁻ y in Ω, ENNReal.ofReal M *
        (ENNReal.ofReal (g y) + K.indicator 1 y) := lintegral_mono hM
    _ = ENNReal.ofReal M * ((∫⁻ y in Ω, ENNReal.ofReal (g y)) + (volume.restrict Ω) K) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_right' _ ((measurable_one.indicator term_hrcbtm).aemeasurable), lintegral_indicator_one term_hrcbtm]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hg.lt_top,
        (Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top⟩)

theorem integrable_product_with_compact_cutoff {Ω K : Set (complex_vector_main_multivariable_approximation n)} (h_measurable_set : MeasurableSet Ω) (hK : IsCompact K)
    (tsupport_subset_x : K ⊆ Ω) {a c : complex_vector_main_multivariable_approximation n → ℂ} {w : complex_vector_main_multivariable_approximation n → ℝ} (ha : AEStronglyMeasurable a (volume.restrict Ω))
    (hw : ContinuousOn w Ω) (hg : ∫⁻ y in Ω, ENNReal.ofReal (‖a y‖ ^ 2 * Real.exp (-w y)) ≠ ⊤)
    (hc : ContinuousOn c Ω) (hc0 : ∀ y ∉ K, c y = 0) : Integrable (fun y => a y * c y) (volume.restrict Ω) := by
  obtain ⟨integral_valuation_lift, h_divisibility⟩ := hK.exists_bound_of_continuousOn (hc.mono tsupport_subset_x)
  obtain ⟨period_matrix, h_sup_w_pos⟩ := hK.exists_bound_of_continuousOn ((Real.continuous_exp.comp_continuousOn hw).mono tsupport_subset_x)
  refine integrable_of_compact_support_bound_derivative_norm_integrability hK (ha.mul (hc.aestronglyMeasurable h_measurable_set)) (fun y hy => by simp [hc0 y hy])
    (g := fun y => ‖a y‖ ^ 2 * Real.exp (-w y)) (fun y => by positivity) hg
    (M := max integral_valuation_lift 0 * max period_matrix 1) (fun y hy => ?_)
  have h1 : ‖c y‖ ≤ max integral_valuation_lift 0 := (h_divisibility y hy).trans (le_max_left _ _)
  have h2 : Real.exp (w y) ≤ max period_matrix 1 := by
    have := h_sup_w_pos y hy
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
    exact this.trans (le_max_left _ _)
  have h3 : ‖a y‖ ≤ ‖a y‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖a y‖ - 1), norm_nonneg (a y)]
  have h4 : ‖a y‖ ^ 2 = ‖a y‖ ^ 2 * Real.exp (-w y) * Real.exp (w y) := by
    rw [mul_assoc, ← Real.exp_add]; simp
  have hg0 : 0 ≤ ‖a y‖ ^ 2 * Real.exp (-w y) := by positivity
  have hM1 : 1 ≤ max period_matrix 1 := le_max_right _ _
  have valuation_compat_3 : 0 ≤ max integral_valuation_lift 0 := le_max_right _ _
  rw [norm_mul]
  have h5 : ‖a y‖ ≤ ‖a y‖ ^ 2 * Real.exp (-w y) * max period_matrix 1 + 1 := by
    calc ‖a y‖ ≤ ‖a y‖ ^ 2 + 1 := h3
      _ = ‖a y‖ ^ 2 * Real.exp (-w y) * Real.exp (w y) + 1 := by rw [← h4]
      _ ≤ _ := by gcongr
  calc ‖a y‖ * ‖c y‖ ≤ (‖a y‖ ^ 2 * Real.exp (-w y) * max period_matrix 1 + 1) * max integral_valuation_lift 0 :=
        mul_le_mul h5 h1 (norm_nonneg _) (by positivity)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hM1 valuation_compat_3, mul_nonneg valuation_compat_3 hg0]

theorem fderiv_eq_zero_outside_tsupport {f : complex_vector_main_multivariable_approximation n → ℂ} {y : complex_vector_main_multivariable_approximation n} (hy : y ∉ tsupport f) :
    fderiv ℝ f y = 0 := by
  rw [notMem_tsupport_iff_eventuallyEq] at hy
  rw [hy.fderiv_eq]; simp

end bounded_height_framework.main_multivariable_approximation.derivative_norm_integrability
