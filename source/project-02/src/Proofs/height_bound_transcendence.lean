import Proofs.abc_bounded_height_conjecture

noncomputable section
namespace bounded_height_framework.height_bound_transcendence
open NumberField MvPolynomial IntermediateField Module
open scoped WithZero

abbrev algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure ℚ

section
variable (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω]

def valuation_subring_data_reduced_basis_valuation := {v : Valuation Ω ℤᵐ⁰ // Function.Surjective v ∧ ∀ a : algebraic_closure_Q_galois_stabilizer_arithmetic, a ≠ 0 → v (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω a) = 1}

def integral_covering_and_lifting (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : valuation_subring_data_reduced_basis_valuation Ω →₀ ℤ, N ≤ D.degree →
  (finrank algebraic_closure_Q_galois_stabilizer_arithmetic (Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic {f : Ω | ∀ v, v.1 f ≤ WithZero.exp (D v)}) : ℤ) + g = D.degree + 1
end

def good_polynomial_height_bound_transcendence (G : MvPolynomial (Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop :=
  Irreducible G ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω) (x y : Ω) (g : ℕ),
    Transcendental algebraic_closure_Q_galois_stabilizer_arithmetic x ∧ algebraic_closure_Q_galois_stabilizer_arithmetic⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ g ∧ integral_covering_and_lifting Ω g

def solution_encoding_type : Prop := ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (G : MvPolynomial (Fin 2) K)
  (H : ℝ), finrank ℚ K = d → G.totalDegree ≤ δ → good_polynomial_height_bound_transcendence (map i G) → (∀ m, diophantine_approximation_height_bounds.ht (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, eval P G = 0 → ∀ j, diophantine_approximation_height_bounds.ht (P j) ≤
      (15 * δ * d : ℝ) ^ (2 * 10 ^ 14 * d ^ 3) * (H + Real.log |(discr K : ℝ)| + 1) + (15 * δ * d : ℝ) ^ (2 * 10 ^ 39 * d ^ 3)

end bounded_height_framework.height_bound_transcendence
