module
public import Mathlib

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {R : Type} [CommRing R]

def unary_op (u : R[X][Y]) : R[X][Y] :=
  Bivariate.swap (derivative (Bivariate.swap u))

def binary_op (G u : R[X][Y]) : R[X][Y] :=
  derivative G * unary_op u - unary_op G * derivative u

def ternary_op (G d a : R[X][Y]) : R[X][Y] :=
  d * binary_op G a - a * binary_op G d

abbrev bounded_degree_index (d : ℕ) : Type := {q : Fin (d + 1) × Fin (d + 1) // q.1.val + q.2.val ≤ d}

def sum_monomial_from_coefficients {d : ℕ} (A : bounded_degree_index d → R) : R[X][Y] :=
  ∑ q : bounded_degree_index d, monomial q.1.2.val (monomial q.1.1.val (A q))

def coefficient_extraction_linear_recurrence_and_polynomial_bounds (d : ℕ) (u : R[X][Y]) (q : bounded_degree_index d) : R :=
  (u.coeff q.1.2.val).coeff q.1.1.val

def variable_renaming_is_polynomial {n : ℕ} (A : bounded_degree_index n → R) : R[X][Y] :=
  Y ^ n + sum_monomial_from_coefficients fun q => if q.1.2.val < n then A q else 0

def dual_basis_condition_linear_recurrence_and_polynomial_bounds {α : Type} [DecidableEq α] {d : ℕ} (L : α → bounded_degree_index d → R) (v : α → R[X][Y]) : Prop :=
  ∀ a b, ∑ q, L a q * coefficient_extraction_linear_recurrence_and_polynomial_bounds d (v b) q = if a = b then 1 else 0

def specific_monomial_is_polynomial (R : Type) [CommRing R] (n : ℕ) (a : Fin (n + 1) × Fin (n - 1)) : R[X][Y] :=
  monomial a.2.val (monomial a.1.val 1)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
