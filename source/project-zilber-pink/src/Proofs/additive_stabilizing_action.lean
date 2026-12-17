import Proofs.witt_vector_basis_decomp

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure_zmod_p_probabilistic_independence_bounds)

theorem additive_stabilizing_action_exists : additive_and_stabilizing_action := by
  intro p _ _ W h
  refine ⟨fun x y => admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action _ h x y, fun n x hu hd hx => ?_⟩
  have phi_from_scaled := finite_strict_complete_distance.preserves_relation_matroid_filtration_valuation_3 _ (W.log_bound_invariant h Unit) n.weight_inverse_exists hx
  change step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (h • n.up) (h • n.bounded_of_succ) (h • x) at phi_from_scaled
  rwa [hu, hd] at phi_from_scaled

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
