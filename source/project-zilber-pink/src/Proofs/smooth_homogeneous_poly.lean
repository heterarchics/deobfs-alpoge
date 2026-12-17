import Mathlib
import Proofs.abc_bounded_height_conjecture

noncomputable section
namespace bounded_height_framework.D
open NumberField Polynomial

abbrev symplectic_change_of_basis (F : Type) [Field F] := MvPolynomial (Fin 2) F

section Defs
variable {F : Type} [Field F]

structure complex_structure_matrix (a N : ℕ) (G : (symplectic_change_of_basis F)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

def lift_zmod_equidistribution_approximation (G H : (symplectic_change_of_basis F)[X]) : symplectic_change_of_basis F := Algebra.norm (symplectic_change_of_basis F) (AdjoinRoot.mk G H)

def dvd_map (i : Fin 2) (G : (symplectic_change_of_basis F)[X]) : (symplectic_change_of_basis F)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

def weighted_derivative_combination (G : (symplectic_change_of_basis F)[X]) (α β : F) (lam : symplectic_change_of_basis F) : (symplectic_change_of_basis F)[X] :=
  C (MvPolynomial.C α) * dvd_map 0 G + C (MvPolynomial.C β) * dvd_map 1 G + C lam * derivative G

structure matrix_step_function_data_structure (a N : ℕ) (G : (symplectic_change_of_basis F)[X]) (α β : F) (lam : symplectic_change_of_basis F) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : complex_structure_matrix a N G
  is_homogeneous_2 : lam.IsHomogeneous (a - 1)
  divisor_x_is_variable : Irreducible (G.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
  R : ∀ h : symplectic_change_of_basis F, h ∣ lift_zmod_equidistribution_approximation G (derivative G) → h ∣ lift_zmod_equidistribution_approximation G (weighted_derivative_combination G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

def smooth_homogeneous (N : ℕ) (G : MvPolynomial (Fin 3) F) : Prop :=
  G.IsHomogeneous N ∧ ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 →
    ∃ i, MvPolynomial.eval P (MvPolynomial.pderiv i (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G)) ≠ 0

def degree_relation_condition (N m : ℕ) : Prop := 2 ≤ N ∧ ∃ a : ℕ, 3 ≤ a * (N - 1) ∧ (m = a * N ∨ m + 1 = a * N)

end Defs

section measure_minkowski_constructions
variable {F : Type} [Field F] [NumberField F]
def height_of_mv_polynomial {σ : Type} (P : MvPolynomial σ F) : ℝ := ∑ m ∈ P.support, diophantine_approximation_height_bounds.ht (P.coeff m)
def polynomial_in_X_height (G : (symplectic_change_of_basis F)[X]) : ℝ := ∑ i ∈ G.support, height_of_mv_polynomial (G.coeff i)
def lie_subalgebra_from_subspace (f : F[X]) : ℝ := ∑ i ∈ f.support, diophantine_approximation_height_bounds.ht (f.coeff i)
end measure_minkowski_constructions

def prop_pmt_transfer_estimate (a N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (symplectic_change_of_basis F)[X]) (α β : F) (lam : symplectic_change_of_basis F), matrix_step_function_data_structure a N G α β lam →
      ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
        diophantine_approximation_height_bounds.ht t ≤ A * (1 + polynomial_in_X_height G + diophantine_approximation_height_bounds.ht α + diophantine_approximation_height_bounds.ht β + height_of_mv_polynomial lam + Real.log |(discr F : ℝ)|)

def existence_of_root_height_bound : Prop := ∀ a N d : ℕ, ∃ A : ℝ, prop_pmt_transfer_estimate a N d A

def minkowski_lower_bound_condition (mem_A_zero_iff : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ a N d, prop_pmt_transfer_estimate a N d (mem_A_zero_iff a N d)

def computable_root_height_bound : Prop :=
  ∃ A : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) ∧ minkowski_lower_bound_condition A

def superelliptic_root_height_bound (N m d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
      diophantine_approximation_height_bounds.ht t ≤ A * (1 + lie_subalgebra_from_subspace f + Real.log |(discr F : ℝ)|)

def existence_of_superelliptic_height_bound : Prop := ∀ N m d : ℕ, degree_relation_condition N m → ∃ A : ℝ, superelliptic_root_height_bound N m d A

def explicit_superelliptic_height_bound (mem_A_zero_iff : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ N m d, degree_relation_condition N m → superelliptic_root_height_bound N m d (mem_A_zero_iff N m d)

def exists_computable_satisfying_property : Prop :=
  ∃ A : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) ∧ explicit_superelliptic_height_bound A

def height_bound_for_multivariate_polynomial_roots (N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 3) F, smooth_homogeneous N G → ∀ P : Fin 3 → F, P ≠ 0 → MvPolynomial.eval P G = 0 →
      ∀ i j, P i ≠ 0 → diophantine_approximation_height_bounds.ht (P j / P i) ≤ A * (1 + height_of_mv_polynomial G + Real.log |(discr F : ℝ)|)

def height_bound_exists_root_height_bounds_3 : Prop := ∀ N d : ℕ, 4 ≤ N → ∃ A : ℝ, height_bound_for_multivariate_polynomial_roots N d A

def height_bound_with_function (mem_A_zero_iff : ℕ → ℕ → ℕ) : Prop := ∀ N d, 4 ≤ N → height_bound_for_multivariate_polynomial_roots N d (mem_A_zero_iff N d)

def exists_computable_height_bound_function_root_height_bounds_3 : Prop := ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ height_bound_with_function A

end bounded_height_framework.D
