import Proofs.scheme_ideal_approximation
import Proofs.schneider_transcendence_height

open MvPolynomial

namespace bounded_height_framework.main_multivariable_approximation

def finiteness_of_projective_zero_set : Prop := ∀ (k : Type) [Field k] [CharZero k] [Algebra k ℂ] (N : ℕ)
  (G : Set (MvPolynomial (Fin N) k)), (⊤ : IntermediateField ℚ k).FG → (∀ g ∈ G, ∃ e, g.IsHomogeneous e) →
  commutative_image_property {y : lifting_data_valuation_ring_axioms N | y ≠ 0 ∧ ∀ g ∈ G, aeval y g = 0} →
  ∀ (F : Type) [Field F] [Algebra k F] [FiniteDimensional k F],
    {x : Projectivization F (Fin N → F) | ∀ g ∈ G, aeval x.rep g = 0}.Finite

def finiteness_of_locally_closed_set : Prop := ∀ (k : Type) [Field k] [CharZero k] [Algebra k ℂ] (N : ℕ)
  (G H : Set (MvPolynomial (Fin N) k)), (⊤ : IntermediateField ℚ k).FG → (∀ g ∈ G ∪ H, ∃ e, g.IsHomogeneous e) →
  separated_set_condition {y : lifting_data_valuation_ring_axioms N | y ≠ 0 ∧ ∀ g ∈ G, aeval y g = 0} {y | ∀ h ∈ H, aeval y h = 0} →
  ∀ (F : Type) [Field F] [Algebra k F] [FiniteDimensional k F],
    {x : Projectivization F (Fin N → F) | (∀ g ∈ G, aeval x.rep g = 0) ∧ ∃ h ∈ H, aeval x.rep h ≠ 0}.Finite

def main_implication_finite_projective_zero_set : Prop :=
  schneider_transcendence_height.homogeneous_polynomial_finiteness_schneider_transcendence_height_2 → valuation_subring_from_radical_ideal → ideal_membership_implication → finiteness_of_projective_zero_set

def main_implication_locally_closed_finite : Prop := schneider_transcendence_height.homogeneous_polynomial_finiteness_schneider_transcendence_height_2 → valuation_subring_from_radical_ideal → homogeneous_nonvanishing_implies_witness → finiteness_of_locally_closed_set

end bounded_height_framework.main_multivariable_approximation
