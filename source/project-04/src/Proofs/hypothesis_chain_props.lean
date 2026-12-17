import Proofs.formal_smoothness_transcendence

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure
open main_multivariable_approximation

def opaque_prop_definition : Prop := cone_bound_implication_chain.subalgebra_stability_under_derivations → property_smooth_maximal
def prop_a_implies_b_discriminant_height_main : Prop := property_localization → property_localization_existence
def implication_to_covering : Prop := matrix_shift_integrality → axiom_jacobian_criterion → property_smooth_maximal → property_localization → property_localization_existence → property_discriminant_height_main_2 → property_existence
def prop_four_hypothesis_chain : Prop := axiom_jacobian_criterion → property_localization → property_discriminant_height_main_3 → field_structure_main_convergence
def prop_group_law_implication : Prop := axiom_jacobian_criterion → problem_existence
def prop_full_rank_solutions_chain : Prop := root_continuation_monodromy → embedding_and_polynomial_approximation_discriminant_height_main_2 → is_full_rank_with_nonempty_solutions
def prop_derivations_transcendence_chain : Prop := embedding_and_polynomial_approximation_discriminant_height_main_2 → is_full_rank_with_nonempty_solutions → derivations_dual_to_transcendence_basis
def prop_vanishing_solution_chain : Prop := bounded_ratio_of_polynomial_evaluations → embedding_and_polynomial_approximation_discriminant_height_main_2 → solution_set_is_vanishing
def prop_clopen_property_chain : Prop := polynomial_divisibility_property_main_multivariable_approximation → linear_independence_from_norm_bound → embedding_and_polynomial_approximation_discriminant_height_main_2 → clopen_sets_satisfy_property
def prop_long_chain_eight_hypotheses : Prop := entropy_admissibility → orderability_in_high_dim → embedding_and_polynomial_approximation_discriminant_height_main_2 → is_full_rank_with_nonempty_solutions → derivations_dual_to_transcendence_basis → solution_set_is_vanishing → clopen_sets_satisfy_property →
  existence_of_subalgebra_and_chart_discriminant_height_main
def inverse_implies_local_homeomorphism_from_transcendence_basis : Prop := problem_existence → adjoin_is_closed_embedding_with_zero_set → local_homeomorphism_from_transcendence_basis
def projection_implies_all_embedding_transfer : Prop := entropy_admissibility → pullback_covering_property → chart_refinement_with_valuation_condition
def long_chain_implies_finite_decomposition_property : Prop := nonvanishing_poly_dense → pullback_covering_property → adjoin_is_closed_embedding_with_zero_set → local_homeomorphism_from_transcendence_basis → compact_cover_by_local_sections → extension_with_nonvanishing_polynomial →
  chart_refinement_with_valuation_condition → finite_decomposition_property_discriminant_height_main
def five_hypotheses_implies_valuation_bound : Prop := entropy_admissibility → construction_property → finite_decomposition_property_discriminant_height_main → chart_compatibility_with_indexed_data → valuation_bound_from_chart_data
def thirteen_hypotheses_implies_valuation_wronskian_bound : Prop := axiom_jacobian_criterion → property_existence → field_structure_main_convergence → growth_param_conditions → valuation_separation_derivatives → existence_of_subalgebra_and_chart_discriminant_height_main → chart_refinement_with_valuation_condition → finite_decomposition_property_discriminant_height_main →
  chart_compatibility_with_indexed_data → valuation_bound_from_chart_data → height_approximation_main → perturbation_of_weight_function → good_points_derivations

structure hypothesis_bundle_discriminant_height_main : Prop where
  subalg_deriv_stability : cone_bound_implication_chain.subalgebra_stability_under_derivations
  exact_transcendence_degree_integrality : matrix_shift_integrality
  cover : orderability_in_high_dim
  analytic_solution_set : root_continuation_monodromy
  bounded : bounded_ratio_of_polynomial_evaluations
  module_rank_height_bound : polynomial_divisibility_property_main_multivariable_approximation
  valuation_subring_characterization_dedekind_valuation_local_prop : linear_independence_from_norm_bound

theorem main_theorem_discriminant_height_main_3 (h : hypothesis_bundle_discriminant_height_main) (shift_deriv : axiom_jacobian_criterion) (model : opaque_prop_definition) (away : property_localization)
    (lift_to_QD : prop_a_implies_b_discriminant_height_main) (disc_height_prop : property_discriminant_height_main_2) (atlas : implication_to_covering) (two : property_discriminant_height_main_3) (glue : prop_four_hypothesis_chain)
    (presentation : prop_group_law_implication) (sigma_tendsto_at_top : growth_param_conditions) (frame : valuation_separation_derivatives) (points : embedding_and_polynomial_approximation_discriminant_height_main_2) (cover : prop_full_rank_solutions_chain)
    (derivations_stable : prop_derivations_transcendence_chain) (lift_growth_bounds_height_bound_implication_chain : prop_vanishing_solution_chain) (bounded_coefficient_condition : prop_clopen_property_chain) (existence_of_subalgebra_and_chart_height_bound_conjectures_3 : prop_long_chain_eight_hypotheses)
    (space : adjoin_is_closed_embedding_with_zero_set) (inverse : inverse_implies_local_homeomorphism_from_transcendence_basis) (finite : compact_cover_by_local_sections) (extend : extension_with_nonvanishing_polynomial)
    (projection : projection_implies_all_embedding_transfer) (weighted_tree_extension : long_chain_implies_finite_decomposition_property) (chart_compatibility_with_indexed_data_2 : chart_compatibility_with_indexed_data) (form : five_hypotheses_implies_valuation_bound)
    (triple_from_pair : thirteen_hypotheses_implies_valuation_wronskian_bound) (connected : nonvanishing_poly_dense) (common : pullback_covering_property) (comb : construction_property)
    (canonical : height_approximation_main) (f_is_additive : entropy_admissibility) (positive : perturbation_of_weight_function) : good_points_derivations :=
  have hc := cover h.analytic_solution_set points
  have hp := projection f_is_additive common
  have hd := weighted_tree_extension connected common space (inverse (presentation shift_deriv) space) finite extend hp
  triple_from_pair shift_deriv (atlas h.exact_transcendence_degree_integrality shift_deriv (model h.subalg_deriv_stability) away (lift_to_QD away) disc_height_prop) (glue shift_deriv away two) sigma_tendsto_at_top frame
    (existence_of_subalgebra_and_chart_height_bound_conjectures_3 f_is_additive h.cover points hc (derivations_stable points hc) (lift_growth_bounds_height_bound_implication_chain h.bounded points)
      (bounded_coefficient_condition h.module_rank_height_bound h.valuation_subring_characterization_dedekind_valuation_local_prop points)) hp hd chart_compatibility_with_indexed_data_2 (form f_is_additive comb hd chart_compatibility_with_indexed_data_2) canonical positive

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
