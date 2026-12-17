module
public import Proofs.poly_coeff_height_defs

@[expose] public section

open Polynomial NumberField IsDedekindDomain

namespace bounded_height_framework.height_bound_implications.equal_sums_powers_main

def separable_trace_derivative_formula_conditional_valuation_agreement_relations_2 : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] (θ : L),
    IntermediateField.adjoin K {θ} = ⊤ → ∀ y : L,
      aeval θ (derivative (minpoly K θ)) * y =
        ∑ i ∈ Finset.range (Module.finrank K L), algebraMap K L (Algebra.trace K L (y * (minpolyDiv K θ).coeff i)) * θ ^ i

def char_p_trace_frobenius : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K A : Type) [Field K] [CharP K p] [CommRing A] [Algebra K A] [Module.Finite K A] (a : A),
    Algebra.trace K A (a ^ p) = Algebra.trace K A a ^ p

def number_field_trace_valuation_bound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (q : ℕ) [Fact q.Prime] (y : L),
    (∀ w : HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ w.asIdeal → w.valuation L y ≤ 1) →
      0 ≤ padicValRat q (Algebra.trace ℚ L y)

def polynomial_modular_reduction_existence : Prop :=
  ∀ r a : ℕ, ∃ P : Fin r → MvPolynomial (Fin r) ℤ, (∀ i, (P i).totalDegree ≤ a ∧ mv_poly_coeff_max_nat_abs (P i) ≤ 2 ^ a) ∧
    ∀ (R : Type) [CommRing R] (c : Fin r → R),
      X ^ a %ₘ (X ^ r + ∑ i : Fin r, C (c i) * X ^ (i : ℕ)) =
        ∑ i : Fin r, C (MvPolynomial.eval₂ (Int.castRingHom R) c (P i)) * X ^ (i : ℕ)

def chinese_remainder_theorem_nat : Prop :=
  ∀ (P : Finset ℕ) (e r : ℕ → ℕ), (∀ q ∈ P, q.Prime) →
    ∃ x : ℕ, x < ∏ q ∈ P, q ^ e q ∧ ∀ q ∈ P, x ≡ r q [MOD q ^ e q]

end bounded_height_framework.height_bound_implications.equal_sums_powers_main
