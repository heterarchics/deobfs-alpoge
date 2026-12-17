import Proofs.homogeneous_scaling_eval
import Proofs.empty_module_18

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix bounded_height_framework_2.gaussian_theta_transformations MvPolynomial

open MeasureTheory

theorem linear_independence_polynomial_bound : linear_independence_bound_prop := by
  refine fun g M => (weighted_homogeneous_linear_independence_bound_instance g M).imp fun K h j l _ s hs hi => h j l s hs ?_
  rw [Fintype.linearIndependent_iff] at hi ⊢
  refine fun c hc => hi c (funext fun τ => funext fun a => ?_)
  have cont (G) : Continuous (eval_multivariate_poly_on_matrix M τ.1 G) := (continuous_eval G).comp (continuous_pi (by
    rintro (b | b)
    exacts [continuous_const, (differentiability_of_complex_matrix_function τ.2 b).continuous]))
  have zero (z) : ∑ G : s, c G * eval_multivariate_poly_on_matrix M τ.1 G z = 0 := by simpa [eval_multivariate_poly_on_matrix] using congrFun hc (τ, z)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gauss_sum_poly_eval, gauss_integral, ← integral_const_mul,
    ← mul_assoc]
  rw [← integral_finsetSum _ fun G _ => Continuous.continuousOn (by fun_prop) |>.integrableOn_compact
    (isCompact_univ_pi fun _ => isCompact_Icc)]
  simp only [← Finset.sum_mul, zero, zero_mul, integral_zero, Pi.zero_apply]

end matrix_quadratic_forms_2
