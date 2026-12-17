import Proofs.smooth_homogeneous_poly

noncomputable section
namespace multivariate_polynomial_homogeneous.counting_degree_bounds
open bounded_height_framework bounded_height_framework.D
open NumberField Polynomial

def squarefree_parametrization_height_bound (cS : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N m a : ℕ) (F : Type) [Field F] [NumberField F], 2 ≤ N → 3 ≤ a * (N - 1) →
      (m = a * N ∨ m + 1 = a * N) →
    ∀ f : F[X], Squarefree f → f.natDegree = m →
      ∃ (G : (analytic_growth_bounds F)[X]) (α β : F) (lam : analytic_growth_bounds F), matrix_step_function_data_structure a N G α β lam ∧
        height_of_poly_over_poly G + diophantine_approximation_height_bounds.ht α + diophantine_approximation_height_bounds.ht β + height_of_mv_polynomial lam ≤ cS N m * (1 + height_of_univariate_polynomial f) ∧
        ∀ s t : F, s ^ N = f.eval t → G.eval₂ (MvPolynomial.eval ![1, t]) s = 0

def multivariate_parametrization_height_bound (integer_matrix_to_complex : ℕ → ℕ) : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F], 4 ≤ N → ∀ G : MvPolynomial (Fin 3) F, smooth_homogeneous N G →
    ∃ (G' : (analytic_growth_bounds F)[X]) (α β : F) (lam : analytic_growth_bounds F), matrix_step_function_data_structure 1 N G' α β lam ∧
      height_of_poly_over_poly G' + diophantine_approximation_height_bounds.ht α + diophantine_approximation_height_bounds.ht β + height_of_mv_polynomial lam ≤ integer_matrix_to_complex N * (1 + height_of_mv_polynomial G) ∧
      ∀ P : Fin 3 → F, P ≠ 0 → MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
        diophantine_approximation_height_bounds.ht (P j / P i) ≤ integer_matrix_to_complex N * (1 + height_of_mv_polynomial G) ∨
        ∃ s t : F, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧ diophantine_approximation_height_bounds.ht (P j / P i) ≤
            integer_matrix_to_complex N * (1 + height_of_mv_polynomial G + diophantine_approximation_height_bounds.ht t)

end multivariate_polynomial_homogeneous.counting_degree_bounds
