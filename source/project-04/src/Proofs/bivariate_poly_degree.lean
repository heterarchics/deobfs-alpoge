import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_comparison_framework

open Polynomial

variable {L : Type} [Field L]

noncomputable def bivariate_swap_nat_degree (G : L[X][X]) : ℕ := (Polynomial.Bivariate.swap G).natDegree

noncomputable def bivariate_nat_degree (G : L[X][X]) : ℕ := G.natDegree

def box (p q : ℕ) : Set L[X][X] := {G | bivariate_swap_nat_degree G ≤ p ∧ bivariate_nat_degree G ≤ q}

def bivariate_zero_set (G : L[X][X]) : Set (L × L) := {z | Polynomial.evalEval z.1 z.2 G = 0}

def transcendental_extension_class_derivation_conductor_valuation (m : ℕ) (product_finite_type : L[X][X]) : Prop :=
  Irreducible product_finite_type ∧ 1 ≤ bivariate_swap_nat_degree product_finite_type ∧ bivariate_swap_nat_degree product_finite_type ≤ m ∧ 1 ≤ bivariate_nat_degree product_finite_type ∧ bivariate_nat_degree product_finite_type ≤ m

end height_comparison_framework
