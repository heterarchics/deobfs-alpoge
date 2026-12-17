module
public import Proofs.polynomial_growth_definitions

@[expose] public section

open Polynomial

namespace bounded_height_framework.height_bound_implications.equal_sums_powers_main

def exponential_bound_condition_conditional_valuation_agreement_relations : Prop := ∀ (b ρ s n : ℕ), n ≤ b → ρ ≤ b → s ≤ b →
  100 * n * ((ρ + 1) * f_b_plus_one_sq b ^ s) * (2000 * f_b_plus_one_sq b * s ^ 3) ^ s < 2 ^ (8 * (b + 2) ^ 2)

def multinom_submultiplicativity : Prop := ∀ (σ : Type) (P Q : MvPolynomial σ ℤ),
  ∑ a ∈ (P * Q).support, ((P * Q).coeff a).natAbs ≤
    (∑ a ∈ P.support, (P.coeff a).natAbs) * ∑ a ∈ Q.support, (Q.coeff a).natAbs

def root_bound_monic_polynomial_conditional_valuation_agreement_relations : Prop := ∀ (f : ℂ[X]), f.Monic → ∀ z : ℂ, f.eval z = 0 →
  ‖z‖ ≤ 1 + ∑ i ∈ Finset.range f.natDegree, ‖f.coeff i‖

end bounded_height_framework.height_bound_implications.equal_sums_powers_main
