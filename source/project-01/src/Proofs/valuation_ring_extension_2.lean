import Proofs.derivation_approximation
import Proofs.bounded_degree_varieties

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework
open IntermediateField GT reduction_valuation_roth Set
def valuation_ring_extension_property_derivation_approximation_framework : Prop := entropy_method_data fun k Ω L _ _ _ _ _ _ => ∀ (S τ κ : Type) [Field S] [Algebra k S] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
  (t : τ → Ω) (y : κ → L) i (O : ValuationSubring L) (φ : O →+* S) (s : {j // j ≠ i} → S), field_extension_finitely_generated k L →
  IsTranscendenceBasis k t → transcendence_basis_special_element k O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl i) → Function.Surjective φ → IsLocalHom φ →
  (∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) → (∀ j, ∃ h, φ ⟨algebraMap Ω L (t j.1), h⟩ = s j) →
  transcendence_basis_derivation_property (adjoin k (range s)) S → transcendence_basis_derivation_property Ω L
def main_implication_chain_derivation_approximation_framework_5 : Prop := valuation_extension_property_derivation_approximation_framework → subgroup_from_local_data → approximation_descent → jet_patch_extension → valuation_ring_extension_property_derivation_approximation_framework
def secondary_implication_derivation_approximation_framework_3 : Prop := subgroup_from_local_data → valuation_ring_extension_property_derivation_approximation_framework → valuation_subring_transfer_property_derivation_approximation_framework
def for_alg_closed_char_zero (p : ∀ (k : Type) [Field k], Prop) : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], p k
def adjoin_transfer_property_derivation_approximation_framework : Prop := for_alg_closed_char_zero fun k _ => ∀ (L ι ν μ : Type) [Field L] [Algebra k L] [Fintype ι] [Fintype ν] [Fintype μ] (c : ι → L) (ξ : ν → L) (e : μ → ν), ∃ s ∉ witt_ideal k c,
  ∀ (c' : ι → k) (L' : Type) [Field L'] [Algebra k L'] (index_map_x : ν → L'), s ∉ witt_ideal k c' → witt_ideal k (Sum.elim c ξ) ≤ witt_ideal k (Sum.elim (algebraMap _ L' ∘ c') index_map_x) →
    (∀ x : ν → k, witt_ideal k (Sum.elim c ξ) ≤ witt_ideal k (Sum.elim c' x) → witt_ideal k index_map_x ≤ witt_ideal k x) → transcendence_basis_derivation_property k (adjoin k (range (index_map_x ∘ e))) →
    transcendence_basis_derivation_property (adjoin k (range c)) (adjoin (adjoin k (range c)) (range (ξ ∘ e)))
def intermediate_field_triviality_derivation_approximation_framework : Prop := entropy_method_data fun Ω F L _ _ _ _ _ _ => ∀ [CharZero Ω], IsAlgClosed F → torus_embedding_data ℚ Ω → ∀ U : Submodule Ω F, U.FG → ∀ (ν : Type) [Fintype ν] (ξ : ν → L),
  adjoin F (range ξ) = ⊤ → (∀ P ∉ witt_ideal F ξ, ∃ x : ν → F, (∀ i, x i ∈ U) ∧ witt_ideal F ξ ≤ witt_ideal F x ∧ P ∉ witt_ideal F x) → ∀ W : IntermediateField F L, transcendence_basis_derivation_property F W → W = ⊥
def combined_implication_result : Prop := subgroup_from_local_data → intermediate_field_triviality_derivation_approximation_framework → adjoin_transfer_property_derivation_approximation_framework → field_data.separating_polynomial_property_bounded_degree_variety_conjectures
def bounded_cell_decomposition_derivation_approximation_framework : Prop := for_alg_closed_char_zero fun k _ => ∀ N δ, ∃ B : ℕ, ∀ X : Set (Fin N → k), field_data.main_sieve_estimate δ X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, special_subvariety_dynamical_conjectures.is_prime_variety X Z ∧ field_data.main_sieve_estimate B Z
def prop_implication_chain_a_derivation_approximation_framework : Prop := bounded_cell_decomposition_derivation_approximation_framework → field_data.separating_polynomial_property_bounded_degree_variety_conjectures → field_data.abelian_variety_data
def prop_implication_chain_b_derivation_approximation_framework : Prop := field_data.abelian_variety_data → field_data.noetherian_fiberwise_analysis
def prop_conjunction_of_implications_derivation_approximation_framework : Prop := (field_data.separating_polynomial_property_bounded_degree_variety_conjectures → separating_polynomial_property_bounded_degree_variety_conjectures) ∧ (field_data.abelian_variety_data → abelian_variety_data) ∧ (field_data.noetherian_fiberwise_analysis → noetherian_fiberwise_analysis)
def long_implication_chain_to_transfer_property : Prop := dense_implies_nonempty_extension → subgroup_from_local_data → approximation_descent → main_height_theorem_statement → exists_auxiliary_structure → uniform_approximation_bound_derivation_approximation_framework → adjoin_transfer_property_derivation_approximation_framework → bounded_cell_decomposition_derivation_approximation_framework → field_data.transfer_property_property
theorem main_theorem_conjunction_of_opaque_conclusions (g : intermediate_field_existence_for_large_n_derivation_approximation_framework ∧ transitivity_of_finitely_generated_property) (valuation_extension_property_instance : valuation_extension_property_derivation_approximation_framework) (sub : subgroup_from_local_data) (eval_composed_with_w_nonzero : approximation_descent) (l : jet_patch_extension) (anticommuting_kernel_product : main_implication_chain_derivation_approximation_framework_5) (epsilon_lift_satisfies_predicate : secondary_implication_derivation_approximation_framework_3) (fg_implies_finite_span : valuation_ring_extension_property_derivation_approximation_framework → adjoin_transfer_property_derivation_approximation_framework) (weil_function_preserved : intermediate_field_triviality_derivation_approximation_framework) (subfield_map_via_germs : combined_implication_result)
    (comp : bounded_cell_decomposition_derivation_approximation_framework) (val_compatibility : prop_implication_chain_a_derivation_approximation_framework) (homogeneous_independent_count_bound : prop_implication_chain_b_derivation_approximation_framework) (q : prop_conjunction_of_implications_derivation_approximation_framework) (hyp : polynomial_construction_step) (color_weight_function : GT.squarefree_transcendental_property) : field_galois_approximation ∧ field_data.field_galois_approximation :=
  have k := anticommuting_kernel_product valuation_extension_property_instance sub eval_composed_with_w_nonzero l
  have u := subfield_map_via_germs sub weil_function_preserved (fg_implies_finite_span k)
  have c := val_compatibility comp u
  ⟨⟨⟨g.1, g.2, epsilon_lift_satisfies_predicate sub k⟩, q.1 u, q.2.1 c, q.2.2 (homogeneous_independent_count_bound c), hyp color_weight_function sub (q.2.2 (homogeneous_independent_count_bound c))⟩, u, c, homogeneous_independent_count_bound c⟩
end derivation_approximation_framework
