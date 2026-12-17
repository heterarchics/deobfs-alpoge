import Proofs.homogeneous_vanishing_chain
import Proofs.additive_subgroup_transfer

namespace abelian_variety_computability

namespace finite_place_norm_bounds_2

open MvPolynomial

variable {k : Type} [Field k] {r n : ℕ}

def nonzero_common_zero (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) {E : Type} [Field E] [Algebra k E] (y : Fin (r + 1) → E) :
    Prop :=
  y ≠ 0 ∧ ∀ i, aeval y (ρ i) = 0

def nonzero_common_zero_with_extra (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) (S : Set (MvPolynomial (Fin (r + 1)) k)) {E : Type} [Field E]
    [Algebra k E] (y : Fin (r + 1) → E) : Prop :=
  nonzero_common_zero ρ y ∧ ∀ p ∈ S, aeval y p = 0

def irreducible_factor_property (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) (S : Set (MvPolynomial (Fin (r + 1)) k)) (E : Type)
    [Field E] [Algebra k E] : Prop :=
  (∃ y : Fin (r + 1) → E, nonzero_common_zero_with_extra ρ S y) ∧ ∀ (p q : MvPolynomial (Fin (r + 1)) k) (a b : ℕ), p.IsHomogeneous a →
    q.IsHomogeneous b → (∀ y : Fin (r + 1) → E, nonzero_common_zero_with_extra ρ S y → aeval y (p * q) = 0) →
      (∀ y : Fin (r + 1) → E, nonzero_common_zero_with_extra ρ S y → aeval y p = 0) ∨ ∀ y : Fin (r + 1) → E, nonzero_common_zero_with_extra ρ S y → aeval y q = 0

end finite_place_norm_bounds_2

end abelian_variety_computability
