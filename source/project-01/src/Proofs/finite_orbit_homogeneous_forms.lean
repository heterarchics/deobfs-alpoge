import Proofs.nondegenerate_polynomial_bound

noncomputable section

open MvPolynomial

namespace derivation_frame_existence.field_galois_approximation

def bounded_generation : Prop := ∀ (n d : ℕ), 3 ≤ d → ∀ (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CharZero A]
  [Algebra.FiniteType ℤ A], ∃ T : Finset (MvPolynomial (Fin n) A), ∀ F : MvPolynomial (Fin n) A, F.IsHomogeneous d →
    nondegenerate_polynomial F → ∃ F₀ ∈ T, ∃ g : GL (Fin n) A, F = subst g.val F₀

end derivation_frame_existence.field_galois_approximation
