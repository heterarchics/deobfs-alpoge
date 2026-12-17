import Mathlib

namespace E291425
open MvPolynomial
noncomputable section

abbrev dual_algebraic_closure_Q : Type := AlgebraicClosure ℚ

structure homogeneous_triple_with_trivial_zero (N d : ℕ) where
  F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) dual_algebraic_closure_Q
  homogeneous : ∀ i, (F i).IsHomogeneous d
  factorial_from_nonvanishing : ∀ y : Fin (N + 1) → dual_algebraic_closure_Q, (∀ i, eval y (F i) = 0) → y = 0

variable {N d : ℕ}

def homogeneous_triple_with_trivial_zero.small_truncation_span (f : homogeneous_triple_with_trivial_zero N d) (x : Fin (N + 1) → dual_algebraic_closure_Q) (n : ℕ) : Fin (N + 1) → dual_algebraic_closure_Q :=
  (fun y i => eval y (f.F i))^[n] x

def homogeneous_triple_with_trivial_zero.witness_determinant (f : homogeneous_triple_with_trivial_zero N d) : MvPolynomial (Fin (N + 1)) dual_algebraic_closure_Q := (Matrix.of fun i j => pderiv j (f.F i)).det

def homogeneous_triple_with_trivial_zero.vanishing_iterate_set (f : homogeneous_triple_with_trivial_zero N d) (x : Fin (N + 1) → dual_algebraic_closure_Q) (W : Set (MvPolynomial (Fin (N + 1)) dual_algebraic_closure_Q)) : Set ℕ :=
  {n | ∀ A ∈ W, eval (f.small_truncation_span x n) A = 0}

def all_homogeneous_derivation_conductor_valuation (W : Set (MvPolynomial (Fin (N + 1)) dual_algebraic_closure_Q)) : Prop := ∀ A ∈ W, ∃ m, A.IsHomogeneous m

def transcendence_degree_at_most_one (W : Set (MvPolynomial (Fin (N + 1)) dual_algebraic_closure_Q)) : Prop :=
  ∀ (L : Type) [Field L] [Algebra dual_algebraic_closure_Q L] (y : Fin (N + 1) → L) (b : Fin (N + 1)), y b = 1 →
    (∀ A ∈ W, aeval y A = 0) → Algebra.trdeg dual_algebraic_closure_Q (IntermediateField.adjoin dual_algebraic_closure_Q (Set.range y)) ≤ 1

def is_arithmetic_progression_set (S : Set ℕ) : Prop := ∃ T : Finset (ℕ × ℕ), S = {n | ∃ p ∈ T, ∃ j, n = p.1 + p.2 * j}

def integral_data : Prop := ∀ (d : ℕ) (f : homogeneous_triple_with_trivial_zero 2 d), 2 ≤ d → ∀ x : Fin 3 → dual_algebraic_closure_Q, x ≠ 0 →
  ∀ W : Set (MvPolynomial (Fin 3) dual_algebraic_closure_Q), all_homogeneous_derivation_conductor_valuation W → is_arithmetic_progression_set (f.vanishing_iterate_set x W)

def heights_valuations_kahler : Prop := ∀ (N d : ℕ) (f : homogeneous_triple_with_trivial_zero N d), 2 ≤ d → ∀ x : Fin (N + 1) → dual_algebraic_closure_Q, x ≠ 0 →
  (f.vanishing_iterate_set x {f.witness_determinant}).Finite → ∀ W : Set (MvPolynomial (Fin (N + 1)) dual_algebraic_closure_Q), all_homogeneous_derivation_conductor_valuation W → transcendence_degree_at_most_one W →
    is_arithmetic_progression_set (f.vanishing_iterate_set x W)

end
end E291425
