module
public import Mathlib

@[expose] public section

open Polynomial

namespace bounded_height_framework.height_bound_implications.equal_sums_powers_main

def univariate_poly_coeff_max_nat_abs (f : ℤ[X]) : ℕ := f.support.sup fun i => (f.coeff i).natAbs

def mv_poly_coeff_max_nat_abs {σ : Type} (f : MvPolynomial σ ℤ) : ℕ := f.support.sup fun a => (f.coeff a).natAbs

def iterated_max_product : ℕ → ℕ → ℕ
  | 0, N => N
  | S + 1, N => max N (iterated_max_product S ((N + 1) * N))

def height_bound_2D_D1_h (D h : ℕ) : ℕ := 2 ^ D * (D + 1) * h

def factorial_power_bound_conditional_valuation_agreement_relations (m n h : ℕ) : ℕ := (m + n).factorial * h ^ (m + n)

noncomputable def kron_id (n D : ℕ) : MvPolynomial (Fin n) ℤ →+* ℤ[X] :=
  (MvPolynomial.eval₂Hom (Int.castRingHom ℤ[X]) fun i => X ^ (D + 1) ^ (i : ℕ))

end bounded_height_framework.height_bound_implications.equal_sums_powers_main
