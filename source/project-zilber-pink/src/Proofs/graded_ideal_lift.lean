module
public import Proofs.witt_graded_element
public import Proofs.weight_bound_finitely_supported
import Proofs.witt_vector_lift_2

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem zmod_lift_decomposition {c : ℕ → ℕ} (hc : witt_vector_multiplicative_function p c) {K : Type} [Field K] [CharP K p] [Infinite K]
    {E : Type} [Ring E] [Algebra K E] (D : ℕ) {t : spanning_communicator_condition (shifted_j dep) →₀ E} (ht : multiplicative_homomorphism_structure p K t)
    (h_k_g_snd : ∀ I (β : tree_node_tree_pullback_submodule dep), p ^ (D + β.1.2 + 1) ≤ iterated_power_tower_bounded_height_finiteness p I β → t I = 0) :
    ∃ ϱ ν, Lift p K D t (product_expansion_from_integer_weights p dep c K) ϱ ν := by
  obtain ⟨A, _, _, f, T, hf, hT, co_intertwining, boolean_component_weight⟩ := ht.commuting_family_realization
  obtain ⟨n, M, hb, hM, complex_sign_to_zmod2⟩ := witt_vector_filtration_construction.dep_surjective_index hc ht h_k_g_snd hf hT co_intertwining boolean_component_weight
  obtain ⟨M', ν, g⟩ := hb.filtration_factorization_exists hc
  exact ⟨_, _, witt_vector_filtration_construction.lift_construction_witt_vector_filtration_construction hc hb g hM complex_sign_to_zmod2⟩
end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
