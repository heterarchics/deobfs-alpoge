module
public import Proofs.poly_coeff_height_defs

@[expose] public section

open Polynomial

namespace bounded_height_framework.height_bound_implications.equal_sums_powers_main

def factor_height_bound : Prop :=
  ∀ f g k : ℤ[X], f = g * k → f ≠ 0 → univariate_poly_coeff_max_nat_abs g ≤ aux_t_expression f.natDegree (univariate_poly_coeff_max_nat_abs f)

def mahler_measure_lower_bound_conditional_valuation_agreement_relations : Prop :=
  ∀ f : ℤ[X], f ≠ 0 → 1 ≤ (f.map (Int.castRingHom ℂ)).mahlerMeasure

def resultant_height_bound_conditional_valuation_agreement_relations : Prop :=
  ∀ (f g : ℤ[X]) (m n h : ℕ), f.natDegree ≤ m → g.natDegree ≤ n → univariate_poly_coeff_max_nat_abs f ≤ h → univariate_poly_coeff_max_nat_abs g ≤ h →
    (f.resultant g m n).natAbs ≤ factorial_power_bound_conditional_valuation_agreement_relations m n h

def mv_poly_univariate_embedding_properties : Prop :=
  ∀ (n D : ℕ) (f : MvPolynomial (Fin n) ℤ), (∀ i, f.degreeOf i ≤ D) →
    univariate_poly_coeff_max_nat_abs (kron_id n D f) = mv_poly_coeff_max_nat_abs f ∧ (kron_id n D f).natDegree ≤ (D + 1) ^ n ∧ (kron_id n D f = 0 → f = 0)

def mv_poly_factor_height_bound : Prop :=
  ∀ (n D : ℕ) (f g k : MvPolynomial (Fin n) ℤ), f = g * k → f ≠ 0 → (∀ i, f.degreeOf i ≤ D) →
    mv_poly_coeff_max_nat_abs g ≤ aux_t_expression ((D + 1) ^ n) (mv_poly_coeff_max_nat_abs f)

def primitive_recursive_bound : Prop :=
  Computable₂ iterated_max_product ∧ Computable₂ aux_t_expression ∧ Computable fun a : ℕ × ℕ × ℕ => factorial_power_bound_conditional_valuation_agreement_relations a.1 a.2.1 a.2.2

end bounded_height_framework.height_bound_implications.equal_sums_powers_main
