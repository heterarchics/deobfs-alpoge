import Proofs.filtration_submodule_def

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ)
  [Fact p.Prime] (N : ℝ)

variable (n) in
def embed_indexed_family_into_expanded (i : Fin s) (v : tree_node_tree_pullback_submodule (fun _ : ι => n)) : tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ φ n s) :=
  ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩
def algebra_equiv_of_embedded_index (i : Fin s) : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) →ₐ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    (node_weight_hilbert_nullstellensatz_core ι κ φ n s) :=
  rename (embed_indexed_family_into_expanded (κ := κ) (φ := φ) n i)
def reindex_family_via_expansion_def : tree_lift_data p (diagram_energy_bounds ι κ φ s) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) :=
  teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
def difference_reindexing_map_def (i : Fin s) : tree_lift_data p ι (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) :=
  fun l => reindex_family_via_expansion_def (κ := κ) (φ := φ) (n := n) p (.inl l) - reindex_family_via_expansion_def (κ := κ) (φ := φ) (n := n) p
      (.inr (.inr (.inr (.inl (i, l)))))
end

end bounded_height_framework.hilbert_nullstellensatz_core
