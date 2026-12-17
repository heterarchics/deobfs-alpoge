import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.matrix_polynomial_tools.jacobian_polynomial_evaluation

open MvPolynomial

variable {N : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

def matrix_determinant_algebraic_height_bounds_5 (P : ι → MvPolynomial (Fin N) ℂ) (y : complex_vector_main_multivariable_approximation N) : Matrix ι (Fin N) ℂ :=
  Matrix.of fun m i => eval y (pderiv i (P m))

theorem eval_polynomial_continuous_jacobian_polynomial_evaluation (p : MvPolynomial (Fin N) ℂ) : Continuous fun y : complex_vector_main_multivariable_approximation N => eval y p :=
  MvPolynomial.continuous_eval p

omit [Fintype ι] in
theorem jacobian_matrix_continuous (P : ι → MvPolynomial (Fin N) ℂ) : Continuous (matrix_determinant_algebraic_height_bounds_5 P) :=
  continuous_pi fun m => continuous_pi fun i => eval_polynomial_continuous_jacobian_polynomial_evaluation (pderiv i (P m))

theorem chain_rule_mv_polynomial_eval_chain_rule_polynomial_eval (p : MvPolynomial (Fin N) ℂ) {X : ℂ → complex_vector_main_multivariable_approximation N} {V : complex_vector_main_multivariable_approximation N} {t : ℂ}
    (h : HasDerivAt X V t) : HasDerivAt (fun s => eval (X s) p) (braid_vector p (X t) ⬝ᵥ V) t := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have e : braid_vector (C a) (X t) ⬝ᵥ V = 0 := by
      unfold braid_vector
      simp [dotProduct]
    simp only [eval_C, e]
    exact hasDerivAt_const t a
  | add p q hp hq =>
    simp only [map_add]
    convert hp.add hq using 1
    simp [braid_vector, dotProduct, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hj : HasDerivAt (fun s => X s j) (V j) t := hasDerivAt_pi.1 h j
    simp only [map_mul, eval_X]
    convert hp.mul hj using 1
    simp only [braid_vector, dotProduct, pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul, eval_X, add_mul,
      Finset.sum_add_distrib, Finset.sum_mul]
    simp [apply_ite (eval (X t)), mul_comm, mul_left_comm]

omit [Fintype ι] in
theorem chain_rule_jacobian_matrix (P : ι → MvPolynomial (Fin N) ℂ) {X : ℂ → complex_vector_main_multivariable_approximation N} {V : complex_vector_main_multivariable_approximation N} {t : ℂ}
    (h : HasDerivAt X V t) : HasDerivAt (fun s m => eval (X s) (P m)) (matrix_determinant_algebraic_height_bounds_5 P (X t) *ᵥ V) t :=
  hasDerivAt_pi.2 fun m => chain_rule_mv_polynomial_eval_chain_rule_polynomial_eval (P m) h

theorem analytic_eval_polynomial_family (P : κ → ι → MvPolynomial (Fin N) ℂ) {X : ℂ → complex_vector_main_multivariable_approximation N} {z : ℂ}
    (h : AnalyticAt ℂ X z) : AnalyticAt ℂ (fun s a m => eval (X s) (P a m)) z := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [h.eventually_analyticAt] with s hs
  exact (hasDerivAt_pi.2 fun a => chain_rule_jacobian_matrix (P a) hs.differentiableAt.hasDerivAt).differentiableAt

end bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.matrix_polynomial_tools.jacobian_polynomial_evaluation
