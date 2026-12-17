import Proofs.viscosity_solution_equiv
import Proofs.sphere_norm_matrix_eval

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.analytic_log_derivative_bound_2

open matrix_constructions sphere_matrix_eval_smoothness

variable {N n : ℕ}

theorem analytic_log_derivative_bound (h_regularization : cone_regularization_property) (hLog : cone_positive_definite_log_bound) {C : cone_with_dual_gauss_kernel N n} {δ : ℝ}
    {φ : complex_vector_main_multivariable_approximation N → ℝ} {R e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.sos_certificate_condition δ φ e σ c) :
    ∃ b ≥ 0, ∀ (X : ℂ → complex_vector_main_multivariable_approximation N) (η : ℂ → complex_vector_main_multivariable_approximation R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z → η z ≠ 0 →
      X z ∈ C.cone_set → -b * normalized_schur_complement (X z) (deriv X z) ≤ complex_hessian_quadratic_form_main_multivariable_approximation (fun t => Real.log (product_upper_set (hermitian_matrix_from_polynomial c (X t)) (η t))) z 1 := by
  set K : Set (complex_vector_main_multivariable_approximation N) := {y ∈ C.cone_set | squared_norm_sum_main_multivariable_approximation y = 1} with h_k_def_2
  have hK : IsCompact K := (h_regularization N n C.toCone).1
  have h0 : (0 : complex_vector_main_multivariable_approximation N) ∉ K := fun h => h.1.1 rfl
  have h_product_bound_3 : ∀ y ∈ K, (Matrix.of ((fun y : complex_vector_main_multivariable_approximation N => fun i j => hermitian_matrix_from_polynomial c y i j) y)).PosDef := by
    intro y hy
    have h := (hc.2 y hy.1 hy.2).2.2.1
    have he : Matrix.of ((fun y : complex_vector_main_multivariable_approximation N => fun i j => hermitian_matrix_from_polynomial c y i j) y) =
        Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j) := by
      rw [← matrix_eval_unit_norm_formula c hy.2]
      rfl
    rw [he]
    exact h
  have homogeneous_scaling_identity : ∀ (a : ℂ) (y : complex_vector_main_multivariable_approximation N), a ≠ 0 →
      (fun y : complex_vector_main_multivariable_approximation N => fun i j => hermitian_matrix_from_polynomial c y i j) (a • y) = (fun y : complex_vector_main_multivariable_approximation N => fun i j => hermitian_matrix_from_polynomial c y i j) y := by
    intro a y ha
    simp only [matrix_eval_scale_invariant c ha y]
  obtain ⟨b, hb, hB⟩ := hLog N R (fun y => fun i j => hermitian_matrix_from_polynomial c y i j) K (matrix_eval_smooth_on_punctured c) homogeneous_scaling_identity hK h0 h_product_bound_3
  refine ⟨b, hb, fun X η z hX hη h_eta_minus_inv_ne_zero h_xc_apply => ?_⟩
  have hpos : 0 < squared_norm_sum_main_multivariable_approximation (X z) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h_xc_apply.1
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
      (Finset.single_le_sum (f := fun j => ‖X z j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  set a : ℂ := (((Real.sqrt (squared_norm_sum_main_multivariable_approximation (X z)))⁻¹ : ℝ) : ℂ) with ha
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact_mod_cast (inv_pos.mpr (Real.sqrt_pos.mpr hpos)).ne'
  have hmem : a • X z ∈ K := by
    refine ⟨((h_regularization N n C.toCone).2.2 (X z) h_xc_apply).1 a ha0 |>.1, ?_⟩
    simp only [squared_norm_sum_main_multivariable_approximation, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    rw [← Finset.mul_sum, ha, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hpos.le]
    exact inv_mul_cancel₀ hpos.ne'
  exact hB X η z hX hη h_eta_minus_inv_ne_zero ⟨a, hmem⟩

end bounded_height_framework.main_multivariable_approximation.analytic_log_derivative_bound_2
