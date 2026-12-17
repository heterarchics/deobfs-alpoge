module
public import Proofs.abc_bounded_height_conjecture
public import Proofs.valuation_ring_reduction

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open NumberField IsDedekindDomain IntermediateField Module diophantine_approximation_height_bounds

def exists_bounded_irreducible_poly (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K] (n : ℕ) (B : ℝ) : Prop :=
  ∃ (z : Fin 2 → K) (G : MvPolynomial (Fin 2) F), adjoin F (Set.range z) = ⊤ ∧ Irreducible G ∧
    MvPolynomial.aeval z G = 0 ∧ G.totalDegree ≤ n ∧ ∑ m ∈ G.support, ht (G.coeff m) ≤ B

def conductor_bound (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  1 + (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal)) / finrank ℚ F + Real.log |(discr F : ℝ)|

def bounded_relation_property_linear_recurrence_and_polynomial_bounds (g d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (K L : Type) [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L] [Algebra (AlgebraicClosure F) L]
      [IsScalarTower F K L] [IsScalarTower F (AlgebraicClosure F) L],
      Algebra.IsPushout F K (AlgebraicClosure F) L → valuation_derivation_degree.V.transcendental_extension_class_valuation_derivation_degree (AlgebraicClosure F) L →
      valuation_derivation_degree.V.genus_2 (AlgebraicClosure F) L = g →
      ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ l ∉ S, exists_good_base_change K (AlgebraicClosure F) L l) →
        exists_bounded_irreducible_poly F K (8 * g - 8) (A * conductor_bound F S)

def uniform_bound_exists_linear_recurrence_and_polynomial_bounds : Prop := ∀ g d : ℕ, 2 ≤ g → ∃ A : ℝ, bounded_relation_property_linear_recurrence_and_polynomial_bounds g d A

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
