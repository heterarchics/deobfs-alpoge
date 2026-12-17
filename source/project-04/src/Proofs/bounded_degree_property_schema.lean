import Proofs.bounded_degree_varieties

set_option autoImplicit false
namespace transcendence_main_conjectures.number_field_height
open MvPolynomial IntermediateField special_subvariety_dynamical_conjectures GT derivation_approximation_framework.span_relation_weighted_sum_generators Set
def uniform_degree_bound_scheme (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → Set k → Set (Fin N → k) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ), N ≤ σ → ∀ t : Set k, AlgebraicIndepOn ℚ id t →
    ∀ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ σ → ∀ X : Set (Fin N → k), main_sieve_estimate σ X → p (ack 23 (σ + 1)) (K : Set k) X
def separating_polynomial_property_bounded_degree_variety_conjectures : Prop := uniform_degree_bound_scheme fun B K X => (∃ e, valuation_dominance_condition_main_multivariable_approximation e X) → ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ morphism_group K X, eval x P = 0
def orbit_height_bound : Prop := uniform_degree_bound_scheme fun B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ morphism_group K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, is_prime_variety X Z ∧ main_sieve_estimate B Z ∧ ∀ e, ¬ valuation_dominance_condition_main_multivariable_approximation e Z
def noetherian_fiberwise_analysis : Prop := uniform_degree_bound_scheme fun {k _ N} B K X => (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → transcendence_basis_derivation_property k (adjoin k (range ξ))) → (morphism_group K X).encard ≤ B
end transcendence_main_conjectures.number_field_height
