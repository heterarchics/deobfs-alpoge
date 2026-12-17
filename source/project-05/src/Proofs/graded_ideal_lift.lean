module
public import Proofs.dependent_sequence_existence
public import Proofs.lift_degree_bound_exists

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

theorem lift_existence_graded_ideal_witt_constructions (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (K : Type) [Field K]
    [CharP K p] [Infinite K] : ∃ π e, lifting_structure_graded_ideal_witt_constructions p dep K π e ∧ ∀ (E : Type) [Ring E] [Algebra K E] (D : ℕ)
      (t : grid_index_type (shifted_j dep) →₀ E), multiplicative_homomorphism_structure p K t → (∀ I (β : tree_node_tree_pullback_submodule dep), p ^ (D + β.1.2 + 1) ≤ level_weight p I β → t I = 0) →
      ∃ ϱ ν, Lift p K D t e ϱ ν := by
  obtain ⟨c, hc⟩ := exists_additive_polynomial_for_witt (p := p)
  obtain ⟨π, hπ⟩ := existence_dependent_sequence (dep := dep) hc K
  exact ⟨π, _, hπ, fun E _ _ D t ht h_k_g_snd => ring_hom_factorization_derivation_valuation_restriction_tools_dup hc D ht h_k_g_snd⟩

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
