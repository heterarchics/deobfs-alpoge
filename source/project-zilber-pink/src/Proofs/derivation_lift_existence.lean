module
public import Proofs.dependent_prime_existence
public import Proofs.graded_ideal_lift

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

theorem lift_existence_for_derivations (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (K : Type) [Field K] [CharP K p] [Infinite K] : ∃ π e, lifting_structure_graded_ideal_witt_constructions p dep K π e ∧ ∀ (E : Type) [Ring E]
      [Algebra K E] (D : ℕ) (t : spanning_communicator_condition (shifted_j dep) →₀ E), multiplicative_homomorphism_structure p K t → (∀ I (β : tree_node_tree_pullback_submodule dep),
        p ^ (D + β.1.2 + 1) ≤ iterated_power_tower_bounded_height_finiteness p I β → t I = 0) → ∃ ϱ ν, Lift p K D t e ϱ ν := by
  obtain ⟨c, hc⟩ := exists_witt_vector_operation (p := p)
  exact (existence_of_dependent_prime (dep := dep) hc K).imp fun π hπ =>
    ⟨product_expansion_from_integer_weights p dep c K, hπ, fun E _ _ D t ht h_k_g_snd => zmod_lift_decomposition hc D ht h_k_g_snd⟩

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
