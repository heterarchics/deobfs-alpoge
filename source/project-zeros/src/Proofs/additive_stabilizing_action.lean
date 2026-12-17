module

public import Proofs.witt_vector_shift
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.asymptotic_relation_properties
public import Proofs.admissible_group_action
public import Proofs.submodule_lattice_preserve
public import Proofs.complete_metric_smul_module

@[expose] public section

noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure_zmod_p_probabilistic_independence_bounds)

theorem additive_stabilizing_action_exists : additive_and_stabilizing_action := by
  intro p _ _ W h
  refine ⟨fun x y => admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action _ h x y, fun n x hu hd hx => ?_⟩
  have phi_from_scaled := finite_strict_complete_distance.preserves_relation_matroid_filtration_valuation_3 _ (W.log_bound_invariant h Unit) n.top_relation hx
  change step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (h • n.up) (h • n.eval_composed_with_w_nonzero) (h • x) at phi_from_scaled
  rwa [hu, hd] at phi_from_scaled

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
