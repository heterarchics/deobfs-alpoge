module
public import Proofs.witt_kahler_derivation
public import Proofs.valuation_transcendence_3
public import Proofs.valuation_trace_equivalence
public import Proofs.integral_closure_valuation_transcendence
public import Proofs.tensor_product_derivations

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open Polynomial IntermediateField bounded_height_framework.V
open valuation_height_bounds_4.heights_valuations_kahler (transcendental_extension_with_trivial_residues_heights_valuations_kahler bounded_bivariate_polynomial kaehler_differential_submodule_heights_valuations_kahler witt_polynomial_data kaehler_differential_condition_heights_valuations_kahler basis_with_valuation_existence basis_properties_conjecture integral_basis_existence_heights_valuations_kahler_3 kaehler_trace_equivalence_heights_valuations_kahler
  existence_of_bounded_degree_condition schanuel_bounded_degree_condition)

def main_implication_chain_1_valuation_transcendence_main : Prop := smith_normal_form_ratfunc → integral_via_valuation_subrings → integral_closure_iff_adjoin → kaehler_differential_basis → integral_closure_module_basis →
  localization_adjoin_transcendental → basis_comparison_property → integral_algebraic_elements_and_weighted_basis → intermediate_field_finite_generation →
  valuation_height_bounds_4.heights_valuations_kahler.integral_basis_existence_heights_valuations_kahler_3

def secondary_implication_valuation_transcendence_main : Prop := kaehler_trace_equivalence_valuation_transcendence_main → valuation_height_bounds_4.heights_valuations_kahler.kaehler_trace_equivalence_heights_valuations_kahler

def transcendental_degree_finrank_bound : Prop := basis_with_valuation_existence → basis_properties_conjecture → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  transcendental_extension_with_trivial_residues_heights_valuations_kahler k K → ∀ t s : K, Transcendental k t → s ≠ 0 → kaehler_differential_condition_heights_valuations_kahler k t s → kaehler_differential_condition_heights_valuations_kahler k t (t * s) →
    Module.finrank k⟮t⟯ K + 1 ≤ 2 * valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank k K

def linear_independence_adjoin : Prop := basis_with_valuation_existence → basis_properties_conjecture → ∀ (k K : Type) [Field k] [CharZero k] [Field K]
  [Algebra k K], transcendental_extension_with_trivial_residues_heights_valuations_kahler k K → ∀ t s : K, Transcendental k t → s ≠ 0 → kaehler_differential_condition_heights_valuations_kahler k t s → kaehler_differential_condition_heights_valuations_kahler k t (t * s) →
    ∀ σ : Fin (valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank k K) → K, LinearIndependent k σ → (∀ a, kaehler_differential_condition_heights_valuations_kahler k t (σ a)) →
      adjoin k (insert t (Set.range σ)) = ⊤

def single_generator_combination : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (g : ℕ)
  (σ : Fin g → K), Transcendental k t → FiniteDimensional k⟮t⟯ K → adjoin k (insert t (Set.range σ)) = ⊤ →
    ∃ e : ℕ, e ≤ g * Module.finrank k⟮t⟯ K ^ 2 ∧ k⟮t, ∑ a : Fin g, σ a * (e : K) ^ a.val⟯ = ⊤

def primitive_polynomial_existence : Prop := basis_with_valuation_existence → basis_properties_conjecture → ∀ g m : ℕ, ∃ n : ℕ, ∀ (k K : Type) [Field k] [CharZero k]
  [Field K] [Algebra k K], transcendental_extension_with_trivial_residues_heights_valuations_kahler k K → valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank k K = g → ∀ t y : K, Transcendental k t →
    Module.finrank k⟮t⟯ K = m → kaehler_differential_condition_heights_valuations_kahler k t y → k⟮t, y⟯ = ⊤ →
      ∃ G : k[X][X], valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t y ∧ bounded_bivariate_polynomial G n ∧ G.IsPrimitive

def combined_main_implication : Prop := transcendental_degree_finrank_bound → linear_independence_adjoin → single_generator_combination → primitive_polynomial_existence →
  valuation_height_bounds_4.heights_valuations_kahler.existence_of_bounded_degree_condition

def valuation_characterization_valuation_transcendence_main : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (w : Ω[K⁄k]),
  w ∈ kaehler_differential_submodule_heights_valuations_kahler k K ↔ kaehler_differential_integral_everywhere k K w

def existence_transcendental_pair : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], transcendental_extension_with_trivial_residues_heights_valuations_kahler k K →
  2 ≤ valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank k K → ∃ t s : K, Transcendental k t ∧ s ≠ 0 ∧ kaehler_differential_condition_heights_valuations_kahler k t s ∧ kaehler_differential_condition_heights_valuations_kahler k t (t * s)

def implication_to_transcendental_pair : Prop := kaehler_rank_bound → kaehler_differential_basis → intermediate_field_finite_generation → valuation_characterization_valuation_transcendence_main → existence_transcendental_pair

def implication_to_main_result_valuation_transcendence_main : Prop := existence_transcendental_pair → basis_with_valuation_existence → basis_properties_conjecture → (∃ n, schanuel_bounded_degree_condition n) → height_bound_transcendence

def tensor_fraction_ring_independence : Prop := tensor_product_is_domain_prop → property_p_transitive → property_q_combining_derivations → valuation_height_bounds_4.heights_valuations_kahler.joint_extension_property


end bounded_height_framework.valuation_transcendence_main
