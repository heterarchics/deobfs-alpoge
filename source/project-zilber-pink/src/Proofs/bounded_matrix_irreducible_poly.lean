import Proofs.bounded_monic_evaluation

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.M
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift Matrix MvPolynomial

structure bounded_integer_matrix_independent_structure {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (R : ℕ) {r : ℕ} (π : Matrix (Fin r) m.κ ℤ) (x : Fin r → T.R) : Prop where
  sz : ∀ b i, |π b i| ≤ R
  eq : x = π.map (Int.cast : ℤ → T.R) *ᵥ m.z
  ind : AlgebraicIndependent algebraic_closure_Q_in_C x
  int : ∀ i, IsIntegral (Algebra.adjoin algebraic_closure_Q_in_C (Set.range x)) (m.z i)
variable (F : ℕ → ℕ)
def monic_irreducible_polynomial_existence : Prop := universal_under_hypothesis fun T m R => ∀ r (π : Matrix (Fin r) m.κ ℤ) x, r ≤ R → bounded_integer_matrix_independent_structure m R π x → ∀ f ξ, field_data ξ → triangular_group_structure ℂ R (variable_radius_two m ξ) (T.ev ξ f) →
  ∃ Q : Polynomial (MvPolynomial (Fin r) algebraic_closure_Q_in_C), Q.Monic ∧ Irreducible Q ∧ Q.natDegree ≤ F R ∧ (∀ i, analytic_path_structure (F R) (Q.coeff i)) ∧
    Q.eval₂ (aeval x : _ →ₐ[algebraic_closure_Q_in_C] T.R) f = 0
def derivative_integral_condition : Prop := universal_under_hypothesis fun T m R => ∃ (π : Matrix (Fin (T.n + 1)) m.κ ℤ) (x : _) (s : m.κ → ℤ), bounded_integer_matrix_independent_structure m (F R) π x ∧ ∀ i, |s i| ≤ F R ∧
  let A := Algebra.adjoin algebraic_closure_Q_in_C (Set.range x)
  Polynomial.aeval (∑ i, s i • m.z i) (minpoly A (∑ i, s i • m.z i)).derivative * m.z i ∈ Algebra.adjoin A {∑ i, s i • m.z i}

end fast_growing_bounds_algebraic.M
