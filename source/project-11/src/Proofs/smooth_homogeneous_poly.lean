import Mathlib
import Proofs.abc_height_conjecture

noncomputable section
namespace bounded_height_framework.D
open NumberField Polynomial

abbrev analytic_growth_bounds (F : Type) [Field F] := MvPolynomial (Fin 2) F

section Defs
variable {F : Type} [Field F]

structure monic_homogeneous_degree_condition (a N : ℕ) (G : (analytic_growth_bounds F)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

def project_x (G H : (analytic_growth_bounds F)[X]) : analytic_growth_bounds F := Algebra.norm (analytic_growth_bounds F) (AdjoinRoot.mk G H)

def monomial_weight (i : Fin 2) (G : (analytic_growth_bounds F)[X]) : (analytic_growth_bounds F)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

def linear_combination_derivatives_root_height_bounds_3 (G : (analytic_growth_bounds F)[X]) (α β : F) (lam : analytic_growth_bounds F) : (analytic_growth_bounds F)[X] :=
  C (MvPolynomial.C α) * monomial_weight 0 G + C (MvPolynomial.C β) * monomial_weight 1 G + C lam * derivative G

structure matrix_step_function_data_structure (a N : ℕ) (G : (analytic_growth_bounds F)[X]) (α β : F) (lam : analytic_growth_bounds F) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : monic_homogeneous_degree_condition a N G
  is_homogeneous_2 : lam.IsHomogeneous (a - 1)
  irreducible_of_monic_mod_maximal : Irreducible (G.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
  R : ∀ h : analytic_growth_bounds F, h ∣ project_x G (derivative G) → h ∣ project_x G (linear_combination_derivatives_root_height_bounds_3 G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

def smooth_homogeneous (N : ℕ) (G : MvPolynomial (Fin 3) F) : Prop :=
  G.IsHomogeneous N ∧ ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 →
    ∃ i, MvPolynomial.eval P (MvPolynomial.pderiv i (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G)) ≠ 0

def degree_relation_condition (N m : ℕ) : Prop := 2 ≤ N ∧ ∃ a : ℕ, 3 ≤ a * (N - 1) ∧ (m = a * N ∨ m + 1 = a * N)

end Defs

section measure_minkowski_constructions
variable {F : Type} [Field F] [NumberField F]
def height_of_mv_polynomial {σ : Type} (P : MvPolynomial σ F) : ℝ := ∑ m ∈ P.support, diophantine_approximation_height_bounds.ht (P.coeff m)
def height_of_poly_over_poly (G : (analytic_growth_bounds F)[X]) : ℝ := ∑ i ∈ G.support, height_of_mv_polynomial (G.coeff i)
def height_of_univariate_polynomial (f : F[X]) : ℝ := ∑ i ∈ f.support, diophantine_approximation_height_bounds.ht (f.coeff i)
end measure_minkowski_constructions

def eisenstein_implication_chain_e (a N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (analytic_growth_bounds F)[X]) (α β : F) (lam : analytic_growth_bounds F), matrix_step_function_data_structure a N G α β lam →
      ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
        diophantine_approximation_height_bounds.ht t ≤ A * (1 + height_of_poly_over_poly G + diophantine_approximation_height_bounds.ht α + diophantine_approximation_height_bounds.ht β + height_of_mv_polynomial lam + Real.log |(discr F : ℝ)|)

def existence_of_root_height_bound : Prop := ∀ a N d : ℕ, ∃ A : ℝ, eisenstein_implication_chain_e a N d A

def explicit_root_height_bound (polynomial_coefficients_and_size : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ a N d, eisenstein_implication_chain_e a N d (polynomial_coefficients_and_size a N d)

def computable_root_height_bound : Prop :=
  ∃ A : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) ∧ explicit_root_height_bound A

def superelliptic_root_height_bound (N m d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
      diophantine_approximation_height_bounds.ht t ≤ A * (1 + height_of_univariate_polynomial f + Real.log |(discr F : ℝ)|)

def existence_of_superelliptic_height_bound : Prop := ∀ N m d : ℕ, degree_relation_condition N m → ∃ A : ℝ, superelliptic_root_height_bound N m d A

def explicit_superelliptic_height_bound (polynomial_coefficients_and_size : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ N m d, degree_relation_condition N m → superelliptic_root_height_bound N m d (polynomial_coefficients_and_size N m d)

def exists_computable_satisfying_property : Prop :=
  ∃ A : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) ∧ explicit_superelliptic_height_bound A

def height_bound_for_multivariate_polynomial_roots (N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 3) F, smooth_homogeneous N G → ∀ P : Fin 3 → F, P ≠ 0 → MvPolynomial.eval P G = 0 →
      ∀ i j, P i ≠ 0 → diophantine_approximation_height_bounds.ht (P j / P i) ≤ A * (1 + height_of_mv_polynomial G + Real.log |(discr F : ℝ)|)

def height_bound_exists_root_height_bounds_3 : Prop := ∀ N d : ℕ, 4 ≤ N → ∃ A : ℝ, height_bound_for_multivariate_polynomial_roots N d A

def height_bound_with_function (polynomial_coefficients_and_size : ℕ → ℕ → ℕ) : Prop := ∀ N d, 4 ≤ N → height_bound_for_multivariate_polynomial_roots N d (polynomial_coefficients_and_size N d)

def exists_computable_height_bound_function_root_height_bounds_3 : Prop := ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ height_bound_with_function A

end bounded_height_framework.D
