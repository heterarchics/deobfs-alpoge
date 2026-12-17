module

public import Proofs.vandermonde_row_invariance
public import Proofs.independent_projections
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.independent_uniform_measure
public import Proofs.renaming_dependent_functions
public import Proofs.independent_family_props

@[expose] public section

noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
open spectral_character_approximation.witt_vector_p_adic_framework entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

theorem p_adic_reconstruction_prop_instance : p_adic_reconstruction_prop := by
  intro p _ _ m A _ _ Z one_point_weighted_sum_probabilistic_independence_bounds
  have names : probabilistic_independence_bounds.uniform_random_variable fun ω k =>
      teichmuller_rep_eval (Function.Embedding.refl ℕ) (single_finsupp_probabilistic_independence_bounds (decode_node A k) : finsupp_zmod_p_pow p m) ω :=
    probabilistic_independence_bounds.index_pairing_independence.independent_proj_composed_embedding (Function.Embedding.refl ℕ) (1 : transfer_structure_congruence p m) (decode_node A)
  obtain ⟨g, hg⟩ := probabilistic_independence_bounds.conj' names.1 one_point_weighted_sum_probabilistic_independence_bounds.1 (probabilistic_independence_bounds.independent_family_measure.independent_implies_2 names one_point_weighted_sum_probabilistic_independence_bounds)
  have ex : ∃ g : exists_renaming_subgroup, ∀ k, loc_action g (teichmuller_rep_eval (Function.Embedding.refl ℕ) (single_finsupp_probabilistic_independence_bounds (decode_node A k) : finsupp_zmod_p_pow p m)) = Z k :=
    ⟨g, fun k => funext fun ω => congrFun (congrFun hg ω) k⟩
  intro k
  unfold equivariant_homomorphism_construction
  simp only [ex, ↓reduceDIte]
  exact ex.choose_spec k

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
