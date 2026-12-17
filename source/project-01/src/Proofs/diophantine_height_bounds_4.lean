import Proofs.smooth_homogeneous_poly

noncomputable section
namespace bounded_height_framework_2.theta_algebraicity_bound_property
open NumberField Polynomial D

def height_bound_for_diophantine_solutions (a N d : ℕ) (A B : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (tangent_space_structure F)[X]) (α β : F) (lam : tangent_space_structure F), matrix_step_function_data_structure a N G α β lam →
      ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
        diophantine_approximation_height_bounds.ht t ≤ A * (1 + polynomial_in_X_height G + diophantine_approximation_height_bounds.ht α + diophantine_approximation_height_bounds.ht β + height_of_mv_polynomial lam + Real.log |(discr F : ℝ)|) + B

def height_bound_with_explicit_constants_diophantine_height_bounds_3 : Prop := ∀ a N d : ℕ,
  height_bound_for_diophantine_solutions a N d ((15 * a * N * d : ℝ) ^ (10 ^ 13 * d ^ 3)) ((15 * a * N * d : ℝ) ^ (10 ^ 38 * d ^ 3))

def height_bound_squarefree_power : Prop := ∀ N m d : ℕ, degree_relation_condition N m →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
      diophantine_approximation_height_bounds.ht t ≤ (15 * (m + 1) * d : ℝ) ^ (2 * 10 ^ 13 * d ^ 3) * (1 + height_of_univariate_polynomial f + Real.log |(discr F : ℝ)|) +
        (15 * (m + 1) * d : ℝ) ^ (10 ^ 38 * d ^ 3)

def height_bound_mv_polynomial_roots : Prop := ∀ N d : ℕ, 4 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 3) F, smooth_homogeneous N G → ∀ P : Fin 3 → F, MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
      diophantine_approximation_height_bounds.ht (P j / P i) ≤ (15 * N * d : ℝ) ^ (2 * 10 ^ 13 * d ^ 3) * (1 + height_of_mv_polynomial G + Real.log |(discr F : ℝ)|) +
        (15 * N * d : ℝ) ^ (2 * 10 ^ 38 * d ^ 3)

end bounded_height_framework_2.theta_algebraicity_bound_property
