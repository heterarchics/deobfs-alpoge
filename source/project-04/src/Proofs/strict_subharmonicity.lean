import Proofs.viscosity_solution_equiv

noncomputable section

open Metric Set Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation.strict_subharmonicity

private lemma general_quadratic_scaling {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ)
    (y v : E) (t : ℝ) : complex_hessian_quadratic_form_main_multivariable_approximation f y (t • v) = t ^ 2 * complex_hessian_quadratic_form_main_multivariable_approximation f y v := by
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  have h : (I • (t • v) : E) = t • (I • v) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, mul_comm]
  rw [h]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma quadratic_form_nonneg_strict_subharmonicity {n : ℕ} {c : ℝ} (hc : 0 < c) {f : complex_vector_main_multivariable_approximation n → ℝ}
    {y : complex_vector_main_multivariable_approximation n} (hd : matrix_determinant_bound_main_multivariable_approximation c f y) (v : complex_vector_main_multivariable_approximation n) : 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation f y v := by
  by_contra hneg
  push Not at hneg
  set L := complex_hessian_quadratic_form_main_multivariable_approximation f y v with hessian_def
  have fatou_component : v ≠ 0 := by
    rintro rfl
    simp [L, complex_hessian_quadratic_form_main_multivariable_approximation] at hneg
  obtain ⟨j₀, sieve_bound⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact fatou_component (funext h)
  set S₀ := ∑ j ∈ Finset.univ.erase j₀, complex_hessian_quadratic_form_main_multivariable_approximation f y ((1 : Matrix (Fin n) (Fin n) ℂ) j)
  set a := ‖v j₀‖ ^ 2 with a_norm_sq
  have ha : 0 < a := by positivity
  have hL' : 0 < -L := by linarith
  set T : ℝ := 2 / (c * a) + (|S₀| + n + 1) / (-L) + 1 with hT
  have hA : 0 ≤ 2 / (c * a) := by positivity
  have hB : 0 ≤ (|S₀| + n + 1) / (-L) := by positivity
  have valuation_subring_integral_2 : 0 ≤ T := by linarith
  set t := Real.sqrt T
  have algebraic_integral_closure_valuation_characterization : t ^ 2 = T := Real.sq_sqrt valuation_subring_integral_2
  set M : Matrix (Fin n) (Fin n) ℂ := (1 : Matrix (Fin n) (Fin n) ℂ).updateRow j₀ ((t : ℂ) • v)
  have det_bound_divisibility : M.det = t * v j₀ := by
    have hv' : (∑ k, v k • (1 : Matrix (Fin n) (Fin n) ℂ) k) = v := by
      ext i
      simp [Matrix.one_apply, Finset.sum_apply]
    simp only [M]
    rw [Matrix.det_updateRow_smul]
    conv_lhs => rw [← hv']
    rw [Matrix.det_updateRow_sum]
    simp
  have hsum : ∑ j, complex_hessian_quadratic_form_main_multivariable_approximation f y (M j) = t ^ 2 * L + S₀ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have h1 : M j₀ = (t : ℂ) • v := by simp [M]
    have h2 : ∀ j ∈ Finset.univ.erase j₀, M j = (1 : Matrix (Fin n) (Fin n) ℂ) j := by
      intro j hj
      simp [M, Matrix.updateRow_ne (Finset.ne_of_mem_erase hj)]
    rw [Finset.sum_congr rfl (fun j hj => by rw [h2 j hj]), h1]
    have h3 : ((t : ℂ) • v) = t • v := by
      ext i
      simp
    rw [h3, general_quadratic_scaling]
  have h_det_norm_lower_bound : 1 < c * ‖M.det‖ ^ 2 := by
    rw [det_bound_divisibility, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, algebraic_integral_closure_valuation_characterization, ← a_norm_sq]
    have h2 : 2 / (c * a) * (c * a) = 2 := by field_simp
    have hca : 0 < c * a := by positivity
    have : 2 / (c * a) * (c * a) ≤ T * (c * a) := mul_le_mul_of_nonneg_right (by linarith) hca.le
    nlinarith
  have independent_on_Z := hd M h_det_norm_lower_bound
  rw [hsum, algebraic_integral_closure_valuation_characterization] at independent_on_Z
  have h_tl_upper_bound : T * L ≤ -(|S₀| + n + 1) := by
    have h4 := mul_le_mul_of_nonneg_right (show (|S₀| + n + 1) / (-L) ≤ T by linarith) hL'.le
    rw [div_mul_cancel₀ _ hL'.ne'] at h4
    linarith
  have := le_abs_self S₀
  linarith

theorem strict_subharmonicity_conclusion (hP : equiv_two_solution_concepts) {n : ℕ} {Ω : Set (complex_vector_main_multivariable_approximation n)} {w : complex_vector_main_multivariable_approximation n → ℝ} {c : ℝ}
    (sym_implies : IsOpen Ω) (hw : usc_locally_bounded_below Ω w) (hc : 0 < c) (hd : fully_nonlinear_subsolution Ω c w) : subharmonic_on_domain Ω w := by
  refine (hP n Ω w sym_implies hw).1 ?_
  intro y hy ψ hψ hmax v
  exact quadratic_form_nonneg_strict_subharmonicity hc (hd y hy ψ hψ hmax) v

end bounded_height_framework.main_multivariable_approximation.strict_subharmonicity
