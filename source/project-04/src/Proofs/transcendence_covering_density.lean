import Proofs.bounded_degree_varieties

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.span_relation_weighted_sum_generators
open MvPolynomial IntermediateField special_subvariety_dynamical_conjectures GT

def main_estimates_and_descent : Prop := ∀ n : ℕ, ∃ m₀, ∀ m ≥ m₀, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (z : Fin n → K) (D : Fin n → Derivation k K K),
  algebraic_elements_in_bottom k K → transcendence_basis_derivation_property k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 →
    adjoin k {a | ∃ g g', integrality_condition_valuation_transcendence D m g ∧ integrality_condition_valuation_transcendence D m g' ∧ a = g / g'} = ⊤
def orbit_height_bound : Prop := uniform_degree_bound_scheme fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ morphism_group K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, is_prime_variety X Z ∧ main_sieve_estimate B Z ∧ ∀ e, ¬ valuation_dominance_condition_main_multivariable_approximation e Z

end derivation_approximation_framework.span_relation_weighted_sum_generators
