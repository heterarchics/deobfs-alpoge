import Proofs.height_bound_transcendence
import Proofs.bounded_root_conjecture

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open NumberField MvPolynomial IntermediateField Module height_bound_transcendence IsDedekindDomain

def irreducible_poly_transcendental_condition (G : MvPolynomial (Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic) (g n : ℕ) : Prop :=
  Irreducible G ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω) (x y : Ω),
    Transcendental algebraic_closure_Q_galois_stabilizer_arithmetic x ∧ algebraic_closure_Q_galois_stabilizer_arithmetic⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ integral_covering_and_lifting Ω g ∧
      {v : theory_with_continuous_lub Ω | 1 < v.1 x ∨ 1 < v.1 y}.encard = n

def height_bound_siegel_lemma : Prop := ∀ (d δ g n : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (G : MvPolynomial (Fin 2) K)
  (H : ℝ) (S : Finset (HeightOneSpectrum (𝓞 K))), finrank ℚ K = d → G.totalDegree ≤ δ → irreducible_poly_transcendental_condition (map i G) g n →
    2 < 2 * g + n → (∀ m, diophantine_approximation_height_bounds.ht (G.coeff m) ≤ H) → ∀ P : Fin 2 → K, eval P G = 0 →
    (∀ v ∉ S, ∀ j, v.valuation K (P j) ≤ 1) → ∀ j,
      diophantine_approximation_height_bounds.ht (P j) ≤ (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) *
          (1 + H + Real.log |(discr K : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) +
        (15 * δ * d : ℝ) ^ (4 * 10 ^ 16 * d)

def integer_solution_exponential_bound : Prop := ∀ (δ H g n : ℕ) (f : MvPolynomial (Fin 2) ℤ), field_extension_data f δ H →
  irreducible_poly_transcendental_condition (map (Int.castRingHom algebraic_closure_Q_galois_stabilizer_arithmetic) f) g n → 0 < g → ∀ z : Fin 2 → ℤ, eval z f = 0 → ∀ j, |z j| ≤ 2 ^ bit_decode δ H

end bounded_height_framework.irreducibility_height_bounds
