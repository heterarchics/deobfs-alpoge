import Proofs.witt_vector_basis_decomp

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework_2.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure_zmod_p_probabilistic_independence_bounds)

theorem additive_stabilizing_action_exists : additive_and_stabilizing_action := by
  intro p _ _ W h
  refine ⟨fun x y => admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action _ h x y, fun n x hu hd hx => ?_⟩
  have eval_with_bound := finite_strict_complete_distance.isometry_preserves_ternary_relation_iff _ (W.log_bound_invariant h Unit) n.H_dominates_image hx
  change step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (h • n.up) (h • n.eval_composed_with_w_nonzero) (h • x) at eval_with_bound
  rwa [hu, hd] at eval_with_bound

end bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
