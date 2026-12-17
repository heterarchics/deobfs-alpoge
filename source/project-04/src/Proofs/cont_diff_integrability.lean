import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

namespace continuity_integrability_and_derivatives

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation complex_hessian_quadratic_form_main_multivariable_approximation pderiv_addMonoidHom complex_holomorphic_derivative pigeonhole_large_coordinate compact_support_test_function)

variable {n : ℕ}

lemma continuous_bilinear_map_complex (g : complex_vector_main_multivariable_approximation n → ℂ) (hg : Continuous (fderiv ℝ g)) :
    Continuous (fun p : complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation n => pderiv_addMonoidHom g p.1 p.2) := by
  unfold pderiv_addMonoidHom; fun_prop

lemma continuous_bilinear_map_real (f : complex_vector_main_multivariable_approximation n → ℝ) (hf : Continuous (fderiv ℝ (fderiv ℝ f))) :
    Continuous (fun p : complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation n => complex_hessian_quadratic_form_main_multivariable_approximation f p.1 p.2) := by
  unfold complex_hessian_quadratic_form_main_multivariable_approximation; fun_prop

lemma aes_strongly_meas_comp_continuous {E : Type} [TopologicalSpace E] (F : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n → E)
    (hF : Continuous (fun p : complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation n => F p.1 p.2)) {a : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n}
    (ha : AEStronglyMeasurable a volume) : AEStronglyMeasurable (fun y => F y (a y)) volume :=
  hF.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk ha)

lemma cont_diff_real_to_complex_coe (f : complex_vector_main_multivariable_approximation n → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z => (f z : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf

lemma continuous_second_fderiv_real (f : complex_vector_main_multivariable_approximation n → ℝ) (hf : ContDiff ℝ ∞ f) :
    Continuous (fderiv ℝ (fderiv ℝ f)) :=
  (contDiff_infty_iff_fderiv.1 hf).2.continuous_fderiv (by simp)

lemma norm_fderiv_apply_bound (g : complex_vector_main_multivariable_approximation n → ℂ) (y v : complex_vector_main_multivariable_approximation n) : ‖pderiv_addMonoidHom g y v‖ ≤ ‖fderiv ℝ g y‖ * ‖v‖ := by
  unfold pderiv_addMonoidHom
  have h1 := (fderiv ℝ g y).le_opNorm v
  have h2 := (fderiv ℝ g y).le_opNorm (Complex.I • v)
  have h3 : ‖(Complex.I • v : complex_vector_main_multivariable_approximation n)‖ = ‖v‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have h4 := norm_sub_le (fderiv ℝ g y v) (Complex.I * fderiv ℝ g y (Complex.I • v))
  rw [norm_mul, Complex.norm_I, one_mul] at h4
  rw [h3] at h2
  have h5 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [norm_div, h5, div_le_iff₀ (by norm_num)]
  linarith

lemma integrable_of_compact_support_bound_continuity_integrability_and_derivatives {E : Type} [NormedAddCommGroup E] {R C : ℝ} (Q : complex_vector_main_multivariable_approximation n → ℝ)
    (hQ : Integrable Q) (g : complex_vector_main_multivariable_approximation n → E) (hg : AEStronglyMeasurable g volume)
    (hout : ∀ y, R < ‖y‖ → g y = 0) (opaque_X_property_from_group_data : ∀ y, ‖y‖ ≤ R → ‖g y‖ ≤ C * (1 + Q y)) :
    Integrable g := by
  have hI : Integrable ((closedBall (0 : complex_vector_main_multivariable_approximation n) R).indicator (fun y => C * (1 + Q y))) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_closedBall
    exact Integrable.const_mul
      ((integrableOn_const (C := (1 : ℝ)) measure_closedBall_lt_top.ne).add hQ.integrableOn) C
  refine hI.mono' hg (Eventually.of_forall fun y => ?_)
  by_cases hy : ‖y‖ ≤ R
  · rw [indicator_of_mem (by simpa using hy)]
    exact opaque_X_property_from_group_data y hy
  · rw [hout y (lt_of_not_ge hy)]
    simp [indicator, hy]

lemma mem_Lp_of_compact_support_bound {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] {R C : ℝ}
    (h : complex_vector_main_multivariable_approximation n → F) (hh : MemLp h 2) (g : complex_vector_main_multivariable_approximation n → E) (hg : AEStronglyMeasurable g volume)
    (hout : ∀ y, R < ‖y‖ → g y = 0) (opaque_X_property_from_group_data : ∀ y, ‖y‖ ≤ R → ‖g y‖ ≤ C * ‖h y‖) :
    MemLp g 2 := by
  refine (hh.norm.const_smul |C|).of_le hg (Eventually.of_forall fun y => ?_)
  have hC : C * ‖h y‖ ≤ |C| * ‖h y‖ := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_abs, abs_norm]
  by_cases hy : ‖y‖ ≤ R
  · exact (opaque_X_property_from_group_data y hy).trans hC
  · rw [hout y (lt_of_not_ge hy), norm_zero]; positivity

lemma continuous_bounded_on_ball_continuity_integrability_and_derivatives {E : Type} [NormedAddCommGroup E] (R : ℝ) (f : complex_vector_main_multivariable_approximation n → E) (hf : Continuous f) :
    ∃ c, 0 ≤ c ∧ ∀ y, ‖y‖ ≤ R → ‖f y‖ ≤ c := by
  obtain ⟨c, hc⟩ := (isCompact_closedBall (0 : complex_vector_main_multivariable_approximation n) R).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max c 0, le_max_right _ _, fun y hy => (hc y (by simpa using hy)).trans (le_max_left _ _)⟩

lemma algebraic_identity_TEPQ (T E L M P Q Γ : ℝ) (B r : ℂ) (hs : T + E ≠ 0) (hPQ : P * Q = 1) (hΓ : T * Γ = 0) :
    (L - ((T + E)⁻¹ * M + -((T + E) ^ 2)⁻¹ * ‖r‖ ^ 2)) * ((T + E) * P) -
      (‖(Q : ℂ) * B + ((T + E)⁻¹ : ℝ) * r‖ ^ 2 + Γ / 2) * ((T + E) * P) =
    ((T * L - M) * P - T * ‖B‖ ^ 2 * Q - 2 * (B * conj r).re) +
      E * (L * P - ‖B‖ ^ 2 * Q - Γ / 2 * P) := by
  set s := T + E with h_sigma_over_sqrt_m
  set u := s⁻¹ with hu_def
  have hu : u * s = 1 := inv_mul_cancel₀ hs
  have hu2 : (s ^ 2)⁻¹ = u ^ 2 := by rw [hu_def, inv_pow]
  rw [hu2]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im]
  linear_combination (-M * P - 2 * (B.re * r.re + B.im * r.im) * Q * P) * hu +
    (-s * (B.re * B.re + B.im * B.im) * Q - 2 * (B.re * r.re + B.im * r.im)) * hPQ +
    (-P / 2) * hΓ

end continuity_integrability_and_derivatives

namespace continuity_integrability_and_derivatives

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation complex_hessian_quadratic_form_main_multivariable_approximation pderiv_addMonoidHom complex_holomorphic_derivative pigeonhole_large_coordinate compact_support_test_function)

variable {n : ℕ}

lemma fderiv_apply_zero (g : complex_vector_main_multivariable_approximation n → ℂ) (y : complex_vector_main_multivariable_approximation n) : pderiv_addMonoidHom g y 0 = 0 := by simp [pderiv_addMonoidHom]

lemma real_fderiv_apply_zero (f : complex_vector_main_multivariable_approximation n → ℝ) (y : complex_vector_main_multivariable_approximation n) : complex_hessian_quadratic_form_main_multivariable_approximation f y 0 = 0 := by simp [complex_hessian_quadratic_form_main_multivariable_approximation]

lemma le_one_plus_sq (x : ℝ) : x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1)]

lemma deriv_log_shift_continuity_integrability_and_derivatives (ε : ℝ) : deriv (fun t => Real.log (t + ε)) = fun t => (t + ε)⁻¹ :=
  funext fun t => by rw [deriv_comp_add_const Real.log ε t, Real.deriv_log]

lemma deriv_inv_shift (ε t : ℝ) : deriv (fun t => (t + ε)⁻¹) t = -((t + ε) ^ 2)⁻¹ := by
  have h := deriv_comp_add_const (fun x : ℝ => x⁻¹) ε t
  beta_reduce at h
  rw [h, deriv_inv]

lemma second_fderiv_log_shift (full_closure_structure_instance : full_closure_properties_bundle) (φ τ : complex_vector_main_multivariable_approximation n → ℝ) (ε : ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hτ : ContDiff ℝ ∞ τ) (hpos : ∀ z, 0 < τ z + ε) (y v : complex_vector_main_multivariable_approximation n) :
    complex_hessian_quadratic_form_main_multivariable_approximation (fun z => φ z - Real.log (τ z + ε)) y v =
      complex_hessian_quadratic_form_main_multivariable_approximation φ y v - ((τ y + ε)⁻¹ * complex_hessian_quadratic_form_main_multivariable_approximation τ y v + -((τ y + ε) ^ 2)⁻¹ * ‖complex_derivative_of_real τ y v‖ ^ 2) := by
  have hg : ContDiff ℝ ∞ (fun z => Real.log (τ z + ε)) :=
    (hτ.add contDiff_const).log fun z => (hpos z).ne'
  have h1 := (full_closure_structure_instance.second.cont_diff_product n φ (fun z => Real.log (τ z + ε)) 0 y v
    (hφ.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))).2.1
  rw [h1]
  congr 1
  have hl : ContDiffAt ℝ 2 Real.log (τ y + ε) := Real.contDiffAt_log.2 (hpos y).ne'
  have hχ : ContDiffAt ℝ 2 (fun t => Real.log (t + ε)) (τ y) :=
    hl.comp (τ y) (contDiffAt_id.add contDiffAt_const)
  have h2 := full_closure_structure_instance.complex_hessian_quadratic_form_main_multivariable_approximation.2.2.1 (complex_vector_main_multivariable_approximation n) (fun t => Real.log (t + ε)) τ y v
    (hτ.contDiffAt.of_le (by simp)) hχ
  rw [deriv_log_shift_continuity_integrability_and_derivatives, deriv_inv_shift] at h2
  exact h2

lemma fderiv_complex_log_shift (full_closure_structure_instance : full_closure_properties_bundle) (φ τ : complex_vector_main_multivariable_approximation n → ℝ) (ε : ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hτ : ContDiff ℝ ∞ τ) (hpos : ∀ z, 0 < τ z + ε) (y v : complex_vector_main_multivariable_approximation n) :
    pderiv_addMonoidHom (fun z => ((φ z - Real.log (τ z + ε) : ℝ) : ℂ)) y v =
      complex_derivative_of_real φ y v - (((τ y + ε)⁻¹ : ℝ) : ℂ) * complex_derivative_of_real τ y v := by
  have hg : ContDiff ℝ ∞ (fun z => Real.log (τ z + ε)) :=
    (hτ.add contDiff_const).log fun z => (hpos z).ne'
  have e : (fun z => ((φ z - Real.log (τ z + ε) : ℝ) : ℂ)) =
      fun z => (φ z : ℂ) - (Real.log (τ z + ε) : ℂ) := funext fun z => by push_cast; ring
  rw [e, (full_closure_structure_instance.first.ring n _ _ y v ((cont_diff_real_to_complex_coe φ hφ).differentiable (by simp) y)
    ((cont_diff_real_to_complex_coe _ hg).differentiable (by simp) y)).2.2.1]
  have h3 := full_closure_structure_instance.first.real n (fun t => Real.log (t + ε)) τ y v (hτ.differentiable (by simp) y)
    ((differentiableAt_id.add_const ε).log (hpos y).ne')
  rw [deriv_log_shift_continuity_integrability_and_derivatives] at h3
  have h_g3_fixed : pderiv_addMonoidHom (fun z => ((Real.log (τ z + ε) : ℝ) : ℂ)) y v =
      (((τ y + ε)⁻¹ : ℝ) : ℂ) * complex_derivative_of_real τ y v := h3
  rw [h_g3_fixed]
  rfl

lemma integration_by_parts_exp_log (full_closure_structure_instance : full_closure_properties_bundle) (φ : complex_vector_main_multivariable_approximation n → ℝ) (α : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n) (b θ : complex_vector_main_multivariable_approximation n → ℂ)
    (R : ℝ) (hφ : ContDiff ℝ ∞ φ) (hα : MemLp α 2) (hb : MemLp b 2)
    (hR : ∀ y, R < ‖y‖ → α y = 0 ∧ b y = 0)
    (log_height_division_bound : divergence_type_condition univ (fun y => Real.exp (-φ y) • α y) b) (hθ : compact_support_test_function univ θ) :
    ∫ y, ((Real.exp (φ y) : ℂ) * b y + complex_derivative_of_real φ y (α y)) * θ y =
      -∫ y, ∑ j, α y j * pderiv_addMonoidHom θ y (pigeonhole_large_coordinate j) := by
  have hE : ContDiff ℝ ∞ (fun z => ((Real.exp (φ z) : ℝ) : ℂ)) :=
    cont_diff_real_to_complex_coe _ (Real.contDiff_exp.comp hφ)
  have h_cubic_bound := full_closure_structure_instance.second.parts n univ (fun z => ((Real.exp (φ z) : ℝ) : ℂ)) θ 0 isOpen_univ
    hE.contDiffOn hθ
  have h_gaussian_diff : ContDiff ℝ ∞ θ := hθ.1
  have h1 := log_height_division_bound _ h_cubic_bound.1
  rw [Measure.restrict_univ] at h1
  beta_reduce at h1
  have h_analytic_at_3 : ∀ y v, pderiv_addMonoidHom θ y v = ∑ j, v j * pderiv_addMonoidHom θ y (pigeonhole_large_coordinate j) :=
    fun y v => (full_closure_structure_instance.first.coords n θ y v).1
  have existence_special_eigenvector : ∀ y, ∑ j, (Real.exp (-φ y) • α y) j *
      pderiv_addMonoidHom (fun z => ((Real.exp (φ z) : ℝ) : ℂ) * θ z) y (pigeonhole_large_coordinate j) =
      ∑ j, α y j * pderiv_addMonoidHom θ y (pigeonhole_large_coordinate j) + θ y * complex_derivative_of_real φ y (α y) := by
    intro y
    have hm : ∀ v, pderiv_addMonoidHom (fun z => ((Real.exp (φ z) : ℝ) : ℂ) * θ z) y v =
        (Real.exp (φ y) : ℂ) * pderiv_addMonoidHom θ y v + pderiv_addMonoidHom (fun z => ((Real.exp (φ z) : ℝ) : ℂ)) y v * θ y :=
      fun v => (full_closure_structure_instance.first.ring n _ θ y v (hE.differentiable (by simp) y)
        (h_gaussian_diff.differentiable (by simp) y)).2.2.2.2.1
    have hr : ∀ v, pderiv_addMonoidHom (fun z => ((Real.exp (φ z) : ℝ) : ℂ)) y v =
        (Real.exp (φ y) : ℂ) * complex_derivative_of_real φ y v := fun v => by
      have := full_closure_structure_instance.first.real n Real.exp φ y v (hφ.differentiable (by simp) y)
        Real.differentiableAt_exp
      rw [Real.deriv_exp] at this
      exact this
    have hc : complex_derivative_of_real φ y (α y) = ∑ j, α y j * complex_derivative_of_real φ y (pigeonhole_large_coordinate j) :=
      (full_closure_structure_instance.first.coords n (fun z => (φ z : ℂ)) y (α y)).1
    have exp_nilpotent_intertiner : ((Real.exp (-φ y) : ℝ) : ℂ) * ((Real.exp (φ y) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    simp only [hm, hr, Pi.smul_apply, Complex.real_smul]
    rw [hc, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination (α y j * pderiv_addMonoidHom θ y (pigeonhole_large_coordinate j) +
      α y j * complex_derivative_of_real φ y (pigeonhole_large_coordinate j) * θ y) * exp_nilpotent_intertiner
  have hS : ∀ y, ∑ j, α y j * pderiv_addMonoidHom θ y (pigeonhole_large_coordinate j) = pderiv_addMonoidHom θ y (α y) := fun y => (h_analytic_at_3 y _).symm
  set Q : complex_vector_main_multivariable_approximation n → ℝ := fun y => ‖α y‖ ^ 2 + ‖b y‖ ^ 2 with q_zero_eq
  have hQ : Integrable Q := ((memLp_two_iff_integrable_sq_norm hα.aestronglyMeasurable).1 hα).add
    ((memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).1 hb)
  have imaginary_part_inequality : ∀ y, ‖α y‖ ≤ 1 + Q y := fun y => by
    have := le_one_plus_sq ‖α y‖; have := sq_nonneg ‖b y‖; simp only [q_zero_eq]; linarith
  have hb1 : ∀ y, ‖b y‖ ≤ 1 + Q y := fun y => by
    have := le_one_plus_sq ‖b y‖; have := sq_nonneg ‖α y‖; simp only [q_zero_eq]; linarith
  have h_continuous_exp_theta : Continuous (fun z => ((Real.exp (φ z) : ℝ) : ℂ) * θ z) := h_cubic_bound.1.1.continuous
  obtain ⟨large_exponent_constant, from_membership, h_one_le_k⟩ := continuous_bounded_on_ball_continuity_integrability_and_derivatives R _ h_continuous_exp_theta
  obtain ⟨degree_formula_local_embedding_approximation, transfer_prop_a, pow_bound_q⟩ := continuous_bounded_on_ball_continuity_integrability_and_derivatives R _ h_gaussian_diff.continuous
  obtain ⟨unit_shift_lemma, k_at_least_three, two_k_le_38kq⟩ := continuous_bounded_on_ball_continuity_integrability_and_derivatives R _ (hφ.continuous_fderiv (by simp))
  obtain ⟨pair_four_eq_neg, tk_plus_one_le, h_deriv_cond⟩ := continuous_bounded_on_ball_continuity_integrability_and_derivatives R _ (h_gaussian_diff.continuous_fderiv (by simp))
  have hI1 : Integrable (fun y => b y * (((Real.exp (φ y) : ℝ) : ℂ) * θ y)) := by
    refine integrable_of_compact_support_bound_continuity_integrability_and_derivatives (R := R) (C := large_exponent_constant) Q hQ _
      (hb.aestronglyMeasurable.mul h_continuous_exp_theta.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).2]) (fun y hy => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul (h_one_le_k y hy) (hb1 y) (norm_nonneg _) from_membership
  have h_r_eq_phi0 : Continuous (fun p : complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation n => complex_derivative_of_real φ p.1 p.2) :=
    continuous_bilinear_map_complex _ ((cont_diff_real_to_complex_coe φ hφ).continuous_fderiv (by simp))
  have hI2 : Integrable (fun y => θ y * complex_derivative_of_real φ y (α y)) := by
    refine integrable_of_compact_support_bound_continuity_integrability_and_derivatives (R := R) (C := degree_formula_local_embedding_approximation * unit_shift_lemma) Q hQ _ (by
        have h1 := aes_strongly_meas_comp_continuous (complex_derivative_of_real φ) h_r_eq_phi0 hα.aestronglyMeasurable
        exact h_gaussian_diff.continuous.aestronglyMeasurable.mul h1)
      (fun y hy => by simp [(hR y hy).1, complex_derivative_of_real, fderiv_apply_zero]) (fun y hy => ?_)
    rw [norm_mul, mul_assoc]
    refine mul_le_mul (pow_bound_q y hy) ?_ (norm_nonneg _) transfer_prop_a
    calc ‖complex_derivative_of_real φ y (α y)‖ ≤ ‖fderiv ℝ φ y‖ * ‖α y‖ := (full_closure_structure_instance.first.bound n φ y (α y) 0).1
      _ ≤ unit_shift_lemma * (1 + Q y) := mul_le_mul (two_k_le_38kq y hy) (imaginary_part_inequality y) (norm_nonneg _) k_at_least_three
  have I_cubed_eq_neg_I : Integrable (fun y => ∑ j, α y j * pderiv_addMonoidHom θ y (pigeonhole_large_coordinate j)) := by
    refine Integrable.congr ?_ (Eventually.of_forall fun y => (hS y).symm)
    refine integrable_of_compact_support_bound_continuity_integrability_and_derivatives (R := R) (C := pair_four_eq_neg) Q hQ _
      (aes_strongly_meas_comp_continuous (pderiv_addMonoidHom θ) (continuous_bilinear_map_complex θ (h_gaussian_diff.continuous_fderiv (by simp))) hα.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).1, fderiv_apply_zero]) (fun y hy => ?_)
    exact (norm_fderiv_apply_bound θ y (α y)).trans (mul_le_mul (h_deriv_cond y hy) (imaginary_part_inequality y) (norm_nonneg _) tk_plus_one_le)
  have h_eq_exp : ∀ y, ((Real.exp (φ y) : ℂ) * b y + complex_derivative_of_real φ y (α y)) * θ y =
      b y * (((Real.exp (φ y) : ℝ) : ℂ) * θ y) + θ y * complex_derivative_of_real φ y (α y) := fun y => by ring
  rw [integral_congr_ae (Eventually.of_forall h_eq_exp), integral_add hI1 hI2, h1,
    integral_congr_ae (Eventually.of_forall existence_special_eigenvector)]
  rw [integral_add I_cubed_eq_neg_I hI2]
  ring

end continuity_integrability_and_derivatives

namespace continuity_integrability_and_derivatives

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation complex_hessian_quadratic_form_main_multivariable_approximation pderiv_addMonoidHom complex_holomorphic_derivative pigeonhole_large_coordinate compact_support_test_function)

theorem rank_bound_induction : base_implies_chain_a_main_implication_framework_2 := by
  intro full_closure_structure_instance hW n φ τ α b γ R hφ hτ g_nonzero_tau hα hb hγ hR congruence_bound_3 h_extra_46 log_height_division_bound
  have h_alpha_snd := hα.aestronglyMeasurable
  have main_result_assembled_ultrametric_germ_davenport := hb.aestronglyMeasurable
  have alpha_eq_zero : Integrable (fun y => ‖α y‖ ^ 2) := (memLp_two_iff_integrable_sq_norm h_alpha_snd).1 hα
  have main_hypothesis_chain_two_unconditional : Integrable (fun y => ‖b y‖ ^ 2) := (memLp_two_iff_integrable_sq_norm main_result_assembled_ultrametric_germ_davenport).1 hb
  have h_integrable_sum : Integrable (fun y => ∑ j, ∑ k, ‖γ j k y‖ ^ 2) :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      (memLp_two_iff_integrable_sq_norm (hγ j k).aestronglyMeasurable).1 (hγ j k)
  set Q : complex_vector_main_multivariable_approximation n → ℝ := fun y => ‖α y‖ ^ 2 + ‖b y‖ ^ 2 + ∑ j, ∑ k, ‖γ j k y‖ ^ 2 with q_zero_eq
  have hQ : Integrable Q := (alpha_eq_zero.add main_hypothesis_chain_two_unconditional).add h_integrable_sum
  have h_conj_product : ∀ y, 0 ≤ ∑ j, ∑ k, ‖γ j k y‖ ^ 2 := fun y =>
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hA : ∀ y, ‖α y‖ ^ 2 ≤ 1 + Q y := fun y => by
    have := sq_nonneg ‖b y‖; have := h_conj_product y; simp only [q_zero_eq]; linarith
  have hB : ∀ y, ‖b y‖ ^ 2 ≤ 1 + Q y := fun y => by
    have := sq_nonneg ‖α y‖; have := h_conj_product y; simp only [q_zero_eq]; linarith
  have hG : ∀ y, ∑ j, ∑ k, ‖γ j k y‖ ^ 2 ≤ 1 + Q y := fun y => by
    have := sq_nonneg ‖α y‖; have := sq_nonneg ‖b y‖; simp only [q_zero_eq]; linarith
  have hAB : ∀ y, ‖b y‖ * ‖α y‖ ≤ 1 + Q y := fun y => by
    have := h_conj_product y; simp only [q_zero_eq]; nlinarith [sq_nonneg (‖α y‖ - ‖b y‖)]
  have hφ2 := continuous_second_fderiv_real φ hφ
  have hτ2 := continuous_second_fderiv_real τ hτ
  have hPc : Continuous (fun y => Real.exp (-φ y)) := Real.continuous_exp.comp hφ.continuous.neg
  have h_special_derivation : Continuous (fun y => Real.exp (φ y)) := Real.continuous_exp.comp hφ.continuous
  obtain ⟨c1, hc1, h_geom_decay_ne_zero⟩ := continuous_bounded_on_ball_continuity_integrability_and_derivatives R _ hφ2
  obtain ⟨c2, norm_inv_two_complex_le_one, h_c_sq_bound_2⟩ := continuous_bounded_on_ball_continuity_integrability_and_derivatives R _ hτ2
  obtain ⟨matrix_divisibility_implies_subspace_preservation, hc3, h_deriv_bound_2⟩ := continuous_bounded_on_ball_continuity_integrability_and_derivatives R _ (hτ.continuous_fderiv (by simp))
  obtain ⟨four_element_fin_vector, h_c_sq_bound, abs_le_deq⟩ := continuous_bounded_on_ball_continuity_integrability_and_derivatives R _ hτ.continuous
  obtain ⟨shifted_cl_index, h_applied_5, deriv_integrability⟩ := continuous_bounded_on_ball_continuity_integrability_and_derivatives R _ h_special_derivation
  obtain ⟨main_result_101, h_c6_eq, abs_le_bound⟩ := continuous_bounded_on_ball_continuity_integrability_and_derivatives R _ hPc
  have alg_indep_result_2 : ∀ y, ‖y‖ ≤ R → |τ y| ≤ four_element_fin_vector := fun y hy => by
    have := abs_le_deq y hy; rwa [Real.norm_eq_abs] at this
  have hPb : ∀ y, ‖y‖ ≤ R → Real.exp (-φ y) ≤ main_result_101 := fun y hy => by
    have := abs_le_bound y hy; rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
  have h_sum_elim_comp : ∀ y, ‖y‖ ≤ R → Real.exp (φ y) ≤ shifted_cl_index := fun y hy => by
    have := deriv_integrability y hy; rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
  have h_good_structure_bound : ∀ y, ‖y‖ ≤ R → |complex_hessian_quadratic_form_main_multivariable_approximation φ y (α y)| ≤ c1 * ‖α y‖ ^ 2 := fun y hy =>
    (full_closure_structure_instance.second.deriv_prop n φ φ y (α y)).1.trans
      (mul_le_mul_of_nonneg_right (h_geom_decay_ne_zero y hy) (sq_nonneg _))
  have hMb : ∀ y, ‖y‖ ≤ R → |complex_hessian_quadratic_form_main_multivariable_approximation τ y (α y)| ≤ c2 * ‖α y‖ ^ 2 := fun y hy =>
    (full_closure_structure_instance.second.deriv_prop n τ τ y (α y)).1.trans
      (mul_le_mul_of_nonneg_right (h_c_sq_bound_2 y hy) (sq_nonneg _))
  have computable_bound_existence_established : ∀ y, ‖y‖ ≤ R → ‖complex_derivative_of_real τ y (α y)‖ ≤ matrix_divisibility_implies_subspace_preservation * ‖α y‖ := fun y hy =>
    (full_closure_structure_instance.first.bound n τ y (α y) 0).1.trans
      (mul_le_mul_of_nonneg_right (h_deriv_bound_2 y hy) (norm_nonneg _))
  have h_support_finite_4 := aes_strongly_meas_comp_continuous (complex_hessian_quadratic_form_main_multivariable_approximation φ) (continuous_bilinear_map_real φ hφ2) h_alpha_snd
  have m_le_threshold := aes_strongly_meas_comp_continuous (complex_hessian_quadratic_form_main_multivariable_approximation τ) (continuous_bilinear_map_real τ hτ2) h_alpha_snd
  have hrm := aes_strongly_meas_comp_continuous (complex_derivative_of_real τ)
    (continuous_bilinear_map_complex _ ((cont_diff_real_to_complex_coe τ hτ).continuous_fderiv (by simp))) h_alpha_snd
  have choice_I2_lower_bound : Integrable (fun y => τ y * complex_hessian_quadratic_form_main_multivariable_approximation φ y (α y) * Real.exp (-φ y)) := by
    refine integrable_of_compact_support_bound_continuity_integrability_and_derivatives (R := R) (C := four_element_fin_vector * c1 * main_result_101) Q hQ _
      ((hτ.continuous.aestronglyMeasurable.mul h_support_finite_4).mul hPc.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).1, real_fderiv_apply_zero]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |τ y| * |complex_hessian_quadratic_form_main_multivariable_approximation φ y (α y)| * Real.exp (-φ y) ≤ four_element_fin_vector * (c1 * ‖α y‖ ^ 2) * main_result_101 :=
          mul_le_mul (mul_le_mul (alg_indep_result_2 y hy) (h_good_structure_bound y hy) (abs_nonneg _) h_c_sq_bound) (hPb y hy)
            (Real.exp_pos _).le (mul_nonneg h_c_sq_bound (mul_nonneg hc1 (sq_nonneg _)))
      _ = four_element_fin_vector * c1 * main_result_101 * ‖α y‖ ^ 2 := by ring
      _ ≤ four_element_fin_vector * c1 * main_result_101 * (1 + Q y) :=
          mul_le_mul_of_nonneg_left (hA y) (mul_nonneg (mul_nonneg h_c_sq_bound hc1) h_c6_eq)
  have choice_alpha_exponential_bound : Integrable (fun y => complex_hessian_quadratic_form_main_multivariable_approximation τ y (α y) * Real.exp (-φ y)) := by
    refine integrable_of_compact_support_bound_continuity_integrability_and_derivatives (R := R) (C := c2 * main_result_101) Q hQ _ (m_le_threshold.mul hPc.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).1, real_fderiv_apply_zero]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |complex_hessian_quadratic_form_main_multivariable_approximation τ y (α y)| * Real.exp (-φ y) ≤ (c2 * ‖α y‖ ^ 2) * main_result_101 :=
          mul_le_mul (hMb y hy) (hPb y hy) (Real.exp_pos _).le (mul_nonneg norm_inv_two_complex_le_one (sq_nonneg _))
      _ = c2 * main_result_101 * ‖α y‖ ^ 2 := by ring
      _ ≤ c2 * main_result_101 * (1 + Q y) := mul_le_mul_of_nonneg_left (hA y) (mul_nonneg norm_inv_two_complex_le_one h_c6_eq)
  have choice_lower_bound : Integrable (fun y => τ y * ‖b y‖ ^ 2 * Real.exp (φ y)) := by
    refine integrable_of_compact_support_bound_continuity_integrability_and_derivatives (R := R) (C := four_element_fin_vector * shifted_cl_index) Q hQ _
      ((hτ.continuous.aestronglyMeasurable.mul (main_result_assembled_ultrametric_germ_davenport.norm.pow 2)).mul h_special_derivation.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).2.1]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (sq_nonneg ‖b y‖)]
    calc |τ y| * ‖b y‖ ^ 2 * Real.exp (φ y) ≤ four_element_fin_vector * ‖b y‖ ^ 2 * shifted_cl_index :=
          mul_le_mul (mul_le_mul_of_nonneg_right (alg_indep_result_2 y hy) (sq_nonneg _)) (h_sum_elim_comp y hy)
            (Real.exp_pos _).le (mul_nonneg h_c_sq_bound (sq_nonneg _))
      _ = four_element_fin_vector * shifted_cl_index * ‖b y‖ ^ 2 := by ring
      _ ≤ four_element_fin_vector * shifted_cl_index * (1 + Q y) := mul_le_mul_of_nonneg_left (hB y) (mul_nonneg h_c_sq_bound h_applied_5)
  have choice_K_times_bound_choice_cardinality_bounds_2 : Integrable (fun y => (b y * conj (complex_derivative_of_real τ y (α y))).re) := by
    refine integrable_of_compact_support_bound_continuity_integrability_and_derivatives (R := R) (C := matrix_divisibility_implies_subspace_preservation) Q hQ _
      (Complex.continuous_re.comp_aestronglyMeasurable
        (main_result_assembled_ultrametric_germ_davenport.mul (Complex.continuous_conj.comp_aestronglyMeasurable hrm)))
      (fun y hy => by simp [(hR y hy).2.1]) (fun y hy => ?_)
    rw [Real.norm_eq_abs]
    calc |(b y * conj (complex_derivative_of_real τ y (α y))).re| ≤ ‖b y * conj (complex_derivative_of_real τ y (α y))‖ :=
          Complex.abs_re_le_norm _
      _ = ‖b y‖ * ‖complex_derivative_of_real τ y (α y)‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ ‖b y‖ * (matrix_divisibility_implies_subspace_preservation * ‖α y‖) := mul_le_mul_of_nonneg_left (computable_bound_existence_established y hy) (norm_nonneg _)
      _ = matrix_divisibility_implies_subspace_preservation * (‖b y‖ * ‖α y‖) := by ring
      _ ≤ matrix_divisibility_implies_subspace_preservation * (1 + Q y) := mul_le_mul_of_nonneg_left (hAB y) hc3
  have choice_n0_cubic_bound : Integrable (fun y => complex_hessian_quadratic_form_main_multivariable_approximation φ y (α y) * Real.exp (-φ y)) := by
    refine integrable_of_compact_support_bound_continuity_integrability_and_derivatives (R := R) (C := c1 * main_result_101) Q hQ _ (h_support_finite_4.mul hPc.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).1, real_fderiv_apply_zero]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |complex_hessian_quadratic_form_main_multivariable_approximation φ y (α y)| * Real.exp (-φ y) ≤ (c1 * ‖α y‖ ^ 2) * main_result_101 :=
          mul_le_mul (h_good_structure_bound y hy) (hPb y hy) (Real.exp_pos _).le (mul_nonneg hc1 (sq_nonneg _))
      _ = c1 * main_result_101 * ‖α y‖ ^ 2 := by ring
      _ ≤ c1 * main_result_101 * (1 + Q y) := mul_le_mul_of_nonneg_left (hA y) (mul_nonneg hc1 h_c6_eq)
  have choice_divides_power_of_two : Integrable (fun y => ‖b y‖ ^ 2 * Real.exp (φ y)) := by
    refine integrable_of_compact_support_bound_continuity_integrability_and_derivatives (R := R) (C := shifted_cl_index) Q hQ _
      ((main_result_assembled_ultrametric_germ_davenport.norm.pow 2).mul h_special_derivation.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).2.1]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg ‖b y‖)]
    calc ‖b y‖ ^ 2 * Real.exp (φ y) ≤ (1 + Q y) * shifted_cl_index :=
          mul_le_mul (hB y) (h_sum_elim_comp y hy) (Real.exp_pos _).le (by linarith [hB y, sq_nonneg ‖b y‖])
      _ = shifted_cl_index * (1 + Q y) := by ring
  have choice_K_times_bound_choice_cardinality_bounds_3 : Integrable (fun y => (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2 * Real.exp (-φ y)) := by
    refine integrable_of_compact_support_bound_continuity_integrability_and_derivatives (R := R) (C := main_result_101) Q hQ _
      ((h_integrable_sum.div_const 2).aestronglyMeasurable.mul hPc.aestronglyMeasurable)
      (fun y hy => by simp [(hR y hy).2.2]) (fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (h_conj_product y) zero_le_two)
      (Real.exp_pos _).le)]
    nlinarith [mul_le_mul_of_nonneg_left (hPb y hy) (h_conj_product y),
      mul_le_mul_of_nonneg_right (hG y) h_c6_eq, Real.exp_pos (-φ y), h_conj_product y]
  set D : complex_vector_main_multivariable_approximation n → ℝ := fun y => log_matrix_defect τ φ y (α y) (b y) with hd_def
  set Y : complex_vector_main_multivariable_approximation n → ℝ := fun y => complex_hessian_quadratic_form_main_multivariable_approximation φ y (α y) * Real.exp (-φ y) - ‖b y‖ ^ 2 * Real.exp (φ y) -
    (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2 * Real.exp (-φ y) with h_y_def_4
  have d_is_integral : Integrable D := by
    refine (((choice_I2_lower_bound.sub choice_alpha_exponential_bound).sub choice_lower_bound).sub (choice_K_times_bound_choice_cardinality_bounds_2.const_mul 2)).congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply, hd_def, log_matrix_defect]
    ring
  have h_diag_nonneg : Integrable Y := ((choice_n0_cubic_bound.sub choice_divides_power_of_two).sub choice_K_times_bound_choice_cardinality_bounds_3).congr (Eventually.of_forall fun y => rfl)
  have h_continuous_15 : Continuous (fun p : complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation n => complex_derivative_of_real φ p.1 p.2) :=
    continuous_bilinear_map_complex _ ((cont_diff_real_to_complex_coe φ hφ).continuous_fderiv (by simp))
  obtain ⟨main_classification_result, h_cost_monotone, h_derivatives⟩ := continuous_bounded_on_ball_continuity_integrability_and_derivatives R _ (hφ.continuous_fderiv (by simp))
  set β : complex_vector_main_multivariable_approximation n → ℂ := fun y => ((Real.exp (φ y) : ℝ) : ℂ) * b y + complex_derivative_of_real φ y (α y) with h_degree_bound_26
  have hβ : MemLp β 2 := by
    have h1 : MemLp (fun y => ((Real.exp (φ y) : ℝ) : ℂ) * b y) 2 :=
      mem_Lp_of_compact_support_bound (R := R) (C := shifted_cl_index) b hb _
        ((Complex.continuous_ofReal.comp h_special_derivation).aestronglyMeasurable.mul main_result_assembled_ultrametric_germ_davenport)
        (fun y hy => by simp [(hR y hy).2.1]) (fun y hy => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (h_sum_elim_comp y hy) (norm_nonneg _))
    have h2 : MemLp (fun y => complex_derivative_of_real φ y (α y)) 2 :=
      mem_Lp_of_compact_support_bound (R := R) (C := main_classification_result) α hα _ (aes_strongly_meas_comp_continuous (complex_derivative_of_real φ) h_continuous_15 h_alpha_snd)
        (fun y hy => by simp [(hR y hy).1, complex_derivative_of_real, fderiv_apply_zero])
        (fun y hy => (full_closure_structure_instance.first.bound n φ y (α y) 0).1.trans
          (mul_le_mul_of_nonneg_right (h_derivatives y hy) (norm_nonneg _)))
    exact h1.add h2
  have hα' : ∀ j, MemLp (fun y => α y j) 2 := fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp_memLp' hα
  have hsupp : ∀ y, R < ‖y‖ → β y = 0 ∧ ∀ j, α y j = 0 ∧ ∀ k, γ j k y = 0 := fun y hy => by
    obtain ⟨h1, h2, h3⟩ := hR y hy
    exact ⟨by simp [h_degree_bound_26, h1, h2, complex_derivative_of_real, fderiv_apply_zero], fun j => ⟨by simp [h1], fun k => h3 j k⟩⟩
  have h_weighted_integral_zero : ∀ θ, compact_support_test_function univ θ → ∫ y, β y * θ y = -∫ y, ∑ j, α y j * pderiv_addMonoidHom θ y (pigeonhole_large_coordinate j) ∧
      ∀ j k, ∫ y, γ j k y * θ y =
        -∫ y, (α y k * complex_holomorphic_derivative θ y (pigeonhole_large_coordinate j) - α y j * complex_holomorphic_derivative θ y (pigeonhole_large_coordinate k)) := by
    intro θ hθ
    refine ⟨integration_by_parts_exp_log full_closure_structure_instance φ α b θ R hφ hα hb (fun y hy => ⟨(hR y hy).1, (hR y hy).2.1⟩) log_height_division_bound hθ,
      fun j k => ?_⟩
    have h := h_extra_46 θ hθ j k
    rw [Measure.restrict_univ] at h
    exact h
  have step : ∀ ε > (0 : ℝ), ∫ y, D y ≤ -(ε * ∫ y, Y y) := by
    intro ε hε
    have hpos : ∀ z, 0 < τ z + ε := fun z => by linarith [g_nonzero_tau z]
    obtain ⟨ψ, h_cod_restrict⟩ : ∃ ψ : complex_vector_main_multivariable_approximation n → ℝ, ψ = fun z => φ z - Real.log (τ z + ε) := ⟨_, rfl⟩
    have hψ : ContDiff ℝ ∞ ψ := by
      rw [h_cod_restrict]; exact hφ.sub ((hτ.add contDiff_const).log fun z => (hpos z).ne')
    set fL : complex_vector_main_multivariable_approximation n → ℝ := fun y => complex_hessian_quadratic_form_main_multivariable_approximation ψ y (α y) * Real.exp (-ψ y) with def_justification
    set cubic_polynomial_derivation_existence_localization : complex_vector_main_multivariable_approximation n → ℝ := fun y => (‖β y - ∑ j, pderiv_addMonoidHom (fun z => (ψ z : ℂ)) y (pigeonhole_large_coordinate j) * α y j‖ ^ 2 +
      (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-ψ y) with h_sum
    have h_w_le_lift : ∫ y, fL y ≤ ∫ y, cubic_polynomial_derivation_existence_localization y := hW n ψ (fun j y => α y j) β γ R hψ hα' hβ hγ hsupp h_weighted_integral_zero
    have existence_special_eigenvector : ∀ y, fL y - cubic_polynomial_derivation_existence_localization y = D y + ε * Y y := by
      intro y
      have hsum : ∑ j, pderiv_addMonoidHom (fun z => (ψ z : ℂ)) y (pigeonhole_large_coordinate j) * α y j =
          pderiv_addMonoidHom (fun z => (ψ z : ℂ)) y (α y) := by
        rw [(full_closure_structure_instance.first.coords n _ y (α y)).1]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have exp_nilpotent_intertiner : Real.exp (-ψ y) = (τ y + ε) * Real.exp (-φ y) := by
        rw [h_cod_restrict, show -(φ y - Real.log (τ y + ε)) = Real.log (τ y + ε) + -φ y by ring,
          Real.exp_add, Real.exp_log (hpos y)]
      have h_deriv_formula : pderiv_addMonoidHom (fun z => (ψ z : ℂ)) y (α y) =
          complex_derivative_of_real φ y (α y) - (((τ y + ε)⁻¹ : ℝ) : ℂ) * complex_derivative_of_real τ y (α y) := by
        rw [h_cod_restrict]; exact fderiv_complex_log_shift full_closure_structure_instance φ τ ε hφ hτ hpos y (α y)
      have h_main_hypothesis_2 : complex_hessian_quadratic_form_main_multivariable_approximation ψ y (α y) = complex_hessian_quadratic_form_main_multivariable_approximation φ y (α y) - ((τ y + ε)⁻¹ * complex_hessian_quadratic_form_main_multivariable_approximation τ y (α y) +
          -((τ y + ε) ^ 2)⁻¹ * ‖complex_derivative_of_real τ y (α y)‖ ^ 2) := by
        rw [h_cod_restrict]; exact second_fderiv_log_shift full_closure_structure_instance φ τ ε hφ hτ hpos y (α y)
      have h_beta_y_coord_eq : β y - (complex_derivative_of_real φ y (α y) - (((τ y + ε)⁻¹ : ℝ) : ℂ) * complex_derivative_of_real τ y (α y)) =
          ((Real.exp (φ y) : ℝ) : ℂ) * b y + (((τ y + ε)⁻¹ : ℝ) : ℂ) * complex_derivative_of_real τ y (α y) := by
        simp only [h_degree_bound_26]; ring
      have hPQ : Real.exp (-φ y) * Real.exp (φ y) = 1 := by rw [← Real.exp_add]; simp
      have hΓ : τ y * (∑ j, ∑ k, ‖γ j k y‖ ^ 2) = 0 := by
        by_cases h : τ y = 0
        · rw [h, zero_mul]
        · simp [congruence_bound_3 y h]
      simp only [def_justification, h_sum]
      rw [hsum, h_deriv_formula, h_beta_y_coord_eq, h_main_hypothesis_2, exp_nilpotent_intertiner]
      exact algebraic_identity_TEPQ (τ y) ε (complex_hessian_quadratic_form_main_multivariable_approximation φ y (α y)) (complex_hessian_quadratic_form_main_multivariable_approximation τ y (α y)) (Real.exp (-φ y)) (Real.exp (φ y))
        (∑ j, ∑ k, ‖γ j k y‖ ^ 2) (b y) (complex_derivative_of_real τ y (α y)) (hpos y).ne' hPQ hΓ
    have h_cont_diff_at := continuous_second_fderiv_real ψ hψ
    have h_compact_support_3 : Continuous (fun y => Real.exp (-ψ y)) := Real.continuous_exp.comp hψ.continuous.neg
    obtain ⟨d1, moller_column_decomposition, h_mul_le_mul_18⟩ := continuous_bounded_on_ball_continuity_integrability_and_derivatives R _ h_cont_diff_at
    obtain ⟨d2, modular_difference_expression_derivative, h_norm_bound_29⟩ := continuous_bounded_on_ball_continuity_integrability_and_derivatives R _ h_compact_support_3
    have h_diff_det_2 : Integrable fL := by
      refine integrable_of_compact_support_bound_continuity_integrability_and_derivatives (R := R) (C := d1 * d2) Q hQ _
        ((aes_strongly_meas_comp_continuous (complex_hessian_quadratic_form_main_multivariable_approximation ψ) (continuous_bilinear_map_real ψ h_cont_diff_at) h_alpha_snd).mul h_compact_support_3.aestronglyMeasurable)
        (fun y hy => by simp [def_justification, (hR y hy).1, real_fderiv_apply_zero]) (fun y hy => ?_)
      simp only [def_justification]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |complex_hessian_quadratic_form_main_multivariable_approximation ψ y (α y)| ≤ d1 * ‖α y‖ ^ 2 := (full_closure_structure_instance.second.deriv_prop n ψ ψ y (α y)).1.trans
        (mul_le_mul_of_nonneg_right (h_mul_le_mul_18 y hy) (sq_nonneg _))
      have h2 : Real.exp (-ψ y) ≤ d2 := by
        have := h_norm_bound_29 y hy; rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
      calc |complex_hessian_quadratic_form_main_multivariable_approximation ψ y (α y)| * Real.exp (-ψ y) ≤ (d1 * ‖α y‖ ^ 2) * d2 :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg moller_column_decomposition (sq_nonneg _))
        _ = d1 * d2 * ‖α y‖ ^ 2 := by ring
        _ ≤ d1 * d2 * (1 + Q y) := mul_le_mul_of_nonneg_left (hA y) (mul_nonneg moller_column_decomposition modular_difference_expression_derivative)
    have hfR : Integrable cubic_polynomial_derivation_existence_localization := by
      refine (h_diff_det_2.sub (d_is_integral.add (h_diag_nonneg.const_mul ε))).congr (Eventually.of_forall fun y => ?_)
      simp only [Pi.sub_apply, Pi.add_apply]
      linarith [existence_special_eigenvector y]
    have e1 : ∫ y, D y = ∫ y, ((fL y - cubic_polynomial_derivation_existence_localization y) - ε * Y y) :=
      integral_congr_ae (Eventually.of_forall fun y => by simp only; linarith [existence_special_eigenvector y])
    have e2 := integral_sub (h_diff_det_2.sub hfR) (h_diag_nonneg.const_mul ε)
    have eval_rename_sum_inr_eq_aeval_map := integral_sub h_diff_det_2 hfR
    try simp only [Pi.sub_apply] at e2
    rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, integral_const_mul]
    linarith
  refine ⟨d_is_integral, ?_⟩
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hq : 0 < |∫ y, Y y| + 1 := by positivity
  have h1 := step (δ / (|∫ y, Y y| + 1)) (by positivity)
  have h2 : -(δ / (|∫ y, Y y| + 1) * ∫ y, Y y) ≤ δ := by
    rw [div_mul_eq_mul_div, ← neg_div, div_le_iff₀ hq]
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (∫ y, Y y)) hδ.le]
  linarith

end continuity_integrability_and_derivatives

theorem continuity_integrability_and_derivatives : base_implies_chain_a_main_implication_framework_2 := by
  exact continuity_integrability_and_derivatives.rank_bound_induction

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
