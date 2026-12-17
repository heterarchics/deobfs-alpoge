import Proofs.transcendence_witness
import Proofs.model_theory_hypotheses
import Proofs.bounded_vanishing_degree

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures
open MvPolynomial IntermediateField Set GT
open derivation_approximation_framework (for_all_tuples_derivations for_alg_closed_char_zero)
open derivation_approximation_framework.field_data (main_sieve_estimate morphism_group)
open derivation_frame_existence.primcodable_structure (prime_ideal_containment_set)
def valuation_bound_coefficient_valuation_bound (k : Type) [Field k] (σ C : ℕ) : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (α : Type) (π : κ → ι) (q : α → MvPolynomial ι k) w, Fintype.card ι + Fintype.card κ ≤ σ →
  (∀ a, (q a).totalDegree ≤ σ) → w.totalDegree ≤ σ → bounded_degree_ideal_bounds.bounded_vanishing_limit.bounded_by_m C ((· ∘ π) '' bounded_degree_ideal_bounds.bounded_vanishing_limit.variety_of_ideal q w)
def vanishing_implies_zero_property : Prop := prime_ideal_containment_set (valuation_bound_coefficient_valuation_bound ℂ)
def universal_bounded_degree_property : Prop := prime_ideal_containment_set fun σ C => for_alg_closed_char_zero fun k _ => valuation_bound_coefficient_valuation_bound k σ C
def complex_implies_universal_degree : Prop := vanishing_implies_zero_property → universal_bounded_degree_property
def assumption_chain_four : Prop := universal_bounded_degree_property → bounded_height_difference
def computable_covering_property : Prop := ∀ μ : ℕ → ℕ, Computable μ → uniform_degree_bound_scheme fun σ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ morphism_group K X ⊆ ⋃₀ 𝒵 ∧
  ∀ Z ∈ 𝒵, special_subvariety_dynamical_conjectures.is_prime_variety X Z ∧ ∃ e ≤ B, σ ≤ e ∧ main_sieve_estimate e Z ∧ ¬ valuation_dominance_condition_main_multivariable_approximation (μ e) Z
def target_implies_covering : Prop := bounded_height_difference → separating_polynomial_property_bounded_degree_variety_conjectures → computable_covering_property
def hilbert_irreducibility_degree_bound_transcendence_main_conjectures : Prop := for_all_tuples_derivations fun k K σ _ _ _ _ _ _ D => derivation_approximation_framework.algebraic_elements_in_bottom k K → ∀ m > 0, derivation_approximation_framework.growth_parameters k K m → ∀ w ≥ (Fintype.card σ + 2) * (m + 1) ^ 2, derivation_approximation_framework.quotients_generate_top k (derivation_approximation_framework.quadratic_fourier_condition D w : Set K)
def bounded_covering_property_transcendence_main_conjectures : Prop := prime_ideal_containment_set fun σ C => for_alg_closed_char_zero fun k _ => ∀ N ≤ σ, ∀ X : Set (Fin N → k), main_sieve_estimate σ X → surjective_pair_condition σ X → valuation_dominance_condition_main_multivariable_approximation C X
def main_implication_transcendence_main_conjectures : Prop := bounded_covering_property_transcendence_main_conjectures → separating_polynomial_property_bounded_degree_variety_conjectures → computable_covering_property → def_main_hypothesis_A ∧ def_main_hypothesis_B
def auxiliary_implication_prop : Prop := derivation_approximation_framework.field_data.bounded_height_number_field_conditions → step_finite_decomposition
def bound_implication_prop : Prop := separating_polynomial_property_bounded_degree_variety_conjectures → def_main_hypothesis_D
theorem main_combinatorial_theorem (u : separating_polynomial_property_bounded_degree_variety_conjectures) (cmp : bounded_height_difference) (phi_preserves_ring_hom_preserves_computable_realization : target_implies_covering) (bne : bounded_covering_property_transcendence_main_conjectures) (main_implication_holds_degree_monotonicity_and_product_forms : main_implication_transcendence_main_conjectures) (main_theorem_from_hypothesis_ramification_and_field_transfer : auxiliary_implication_prop) (b : derivation_approximation_framework.field_data.bounded_height_number_field_conditions) (main_result_assembly_transcendence_basis_assembly : bound_implication_prop) : def_conjunction_of_hypotheses :=
  have l := main_implication_holds_degree_monotonicity_and_product_forms bne u (phi_preserves_ring_hom_preserves_computable_realization cmp u)
  ⟨l.1, l.2, main_theorem_from_hypothesis_ramification_and_field_transfer b, main_result_assembly_transcendence_basis_assembly u⟩
end transcendence_main_conjectures
