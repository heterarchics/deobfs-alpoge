import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

theorem base_implies_exponential_hessian_inequality : base_implies_target_b := by
  intro extended_scheme_structure_instance n s y v L hs hs0
  set χ : ℝ → ℝ := fun x => 3 - x - Real.exp x with hχ
  have deriv_diff_at : deriv χ = fun x => -1 - Real.exp x := by
    funext x
    have h : HasDerivAt χ (0 - 1 - Real.exp x) x :=
      (((hasDerivAt_const x (3 : ℝ)).sub (hasDerivAt_id x)).sub (Real.hasDerivAt_exp x))
    rw [h.deriv]; ring
  have h_deriv_exp : deriv (deriv χ) = fun x => -Real.exp x := by
    rw [deriv_diff_at]
    funext x
    have h : HasDerivAt (fun x => -1 - Real.exp x) (0 - Real.exp x) x :=
      (hasDerivAt_const x (-1 : ℝ)).sub (Real.hasDerivAt_exp x)
    rw [h.deriv]; ring
  have hχs : ContDiff ℝ 2 χ := (contDiff_const.sub contDiff_id).sub Real.contDiff_exp
  have theorem_aux : DifferentiableAt ℝ s y := hs.differentiableAt (by norm_num)
  have h_main_hypothesis_2 : main_multivariable_approximation.complex_hessian_quadratic_form_main_multivariable_approximation (fun z => 3 - s z - Real.exp (s z)) y v =
      (-1 - Real.exp (s y)) * main_multivariable_approximation.complex_hessian_quadratic_form_main_multivariable_approximation s y v + (-Real.exp (s y)) * ‖real_function_inner_product s y v‖ ^ 2 := by
    have h := extended_scheme_structure_instance.complex_hessian_quadratic_form_main_multivariable_approximation.2.2.1 (main_multivariable_approximation.lifting_data_valuation_ring_axioms n) χ s y v hs hχs.contDiffAt
    rw [h_deriv_exp, deriv_diff_at] at h
    exact h
  have h_complex_deriv_eq : real_function_inner_product (fun z => 3 - s z - Real.exp (s z)) y v =
      ((-1 - Real.exp (s y) : ℝ) : ℂ) * real_function_inner_product s y v := by
    have h := extended_scheme_structure_instance.first.real n χ s y v theorem_aux (hχs.differentiable (by norm_num) _)
    rw [deriv_diff_at] at h
    exact h
  set σ := s y with hσ
  set E := Real.exp σ with hE
  have h_e_eq_zero : 0 < E := Real.exp_pos σ
  have fourier_parity : E ≤ 1 := Real.exp_le_one_iff.mpr hs0
  have hinv : Real.exp (-σ) = E⁻¹ := Real.exp_neg σ
  have hmul : E * Real.exp (-σ) = 1 := by rw [hinv]; exact mul_inv_cancel₀ h_e_eq_zero.ne'
  have h_witness_2 : -σ * E ≤ 1 - E := by
    have h1 := Real.add_one_le_exp (-σ)
    have h2 := mul_le_mul_of_nonneg_left h1 h_e_eq_zero.le
    nlinarith [hmul]
  refine ⟨?_, ?_⟩
  · have : E * (3 - σ - E + 4 * Real.exp (-σ)) = 3 * E + (-σ * E) - E ^ 2 + 4 := by
      have := hmul; ring_nf; ring_nf at this; linarith
    rw [this]; nlinarith
  · intro hL h_decomposition
    rw [h_main_hypothesis_2, h_complex_deriv_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hinv]
    set t := ‖real_function_inner_product s y v‖ ^ 2 with ht
    have height_of_finite_family_nonneg : 0 ≤ t := sq_nonneg _
    have gauss_valuation_on_polynomials : (-1 - E) ^ 2 * t / (4 * E⁻¹) = (1 + E) ^ 2 * t * E / 4 := by
      field_simp; ring
    rw [gauss_valuation_on_polynomials]
    have hq : 0 ≤ E * t * (1 - (1 + E) ^ 2 / 4) := by
      apply mul_nonneg (mul_nonneg h_e_eq_zero.le height_of_finite_family_nonneg); nlinarith
    have h_sigma_exists_2 : 0 ≤ -σ := by linarith
    nlinarith [mul_nonneg (show 0 ≤ 2 - σ - 2 * E by linarith) hL, mul_nonneg h_e_eq_zero.le h_decomposition]

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
