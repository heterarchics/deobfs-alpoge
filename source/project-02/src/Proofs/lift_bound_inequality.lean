import Proofs.approximation_main_framework

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference.main_theorem_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 alg_closure_zmod_p_probabilistic_independence_bounds)

theorem lift_bound_inequality_result : lift_bound_inequality_main_theorem_framework := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E P s m_le_m_sq h_subset_13 hp2 not_indep_x hcont hunif h_theta_param
  obtain ⟨d, c, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h_subset_13 p W n ζ ξ κ l dep E s hp2 not_indep_x hcont hunif
  obtain ⟨D, ⟨u, hu⟩, infimum_related_value⟩ := (homogeneous_form_eval_diophantine_approximation_main_2.and (m_le_m_sq p (tree_node_tree_pullback_submodule dep) (alg_hom_rename dep) W.M κ d.linear_combination_nonnegativity P h_theta_param c)).exists
  obtain ⟨m, hm⟩ := infimum_related_value u
  refine ⟨d, D, m, fun y hy x hx T hT d' a ha => ?_⟩
  refine hm x (gen_set_at_j dep T) _ hT (fun b => ?_) d' a ha
  exact hu y hy x hx (gen_set_at_j dep T) b
