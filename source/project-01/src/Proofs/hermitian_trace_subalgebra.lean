import Mathlib

namespace bounded_star_subalgebra

open Matrix

variable {R : Type} [Ring R] [StarRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

structure trace_positive_definite_bounded_star_subalgebra (τ : R →+ ℤ) : Prop where
  comm : ∀ x y, τ (x * y) = τ (y * x)
  pos : ∀ x ≠ 0, 0 < τ (star x * x)
  mul_le : ∀ x y, τ (star (x * y) * (x * y)) ≤ τ (star x * x) * τ (star y * y)

def positive_definite_hermitian (h : Matrix ι ι R) : Prop := IsUnit h ∧ hᴴ = h ∧ ∃ (d : ℕ) (γ : Matrix ι ι R), d ≠ 0 ∧ d • h = γᴴ * γ

variable (R ι) in
def exists_conjugate_pair (N : ℕ) : Prop := ∀ h : Fin (N + 1) → Matrix ι ι R, (∀ k, positive_definite_hermitian (h k)) →
  ∃ a b, a ≠ b ∧ ∃ U : Matrix ι ι R, Uᴴ * h a * U = h b

def hermite_normal_form_condition (β : Matrix ι ι R) (d d' : ℕ) (u : Matrix (ι ⊕ ι) (ι ⊕ ι) R) : Prop :=
  uᴴ * u = (d * d') • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) ∧ ∃ (k k' : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) (w : Matrix ι (ι ⊕ ι) R),
    k' * k = 1 ∧ (k.map (Int.cast : ℤ → R) * u).toRows₂ = β * (k.map (Int.cast : ℤ → R) * u).toRows₁ + d • w

def dimension_bound_formula_bounded_star_subalgebra (N : ℕ) : ℕ := ((2 ^ 2 ^ (N + 1) + 1) ^ 2 * (N + 1)) ^ 2 ^ N ^ 2

end bounded_star_subalgebra
