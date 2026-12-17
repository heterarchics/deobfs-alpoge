import Proofs.formal_smoothness_transcendence

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure
open main_multivariable_approximation

def opaque_prop_definition : Prop := cone_bound_implication_chain.subalgebra_stability_under_derivations → property_smooth_maximal
def prop_a_implies_b_discriminant_height_main : Prop := property_localization → property_localization_existence
def implication_to_covering : Prop := matrix_shift_integrality → axiom_jacobian_criterion → property_smooth_maximal → property_localization → property_localization_existence → property_discriminant_height_main_2 → property_existence
def prop_four_hypothesis_chain : Prop := axiom_jacobian_criterion → property_localization → property_discriminant_height_main_3 → approximation_data_dual_basis_matrix_structure
def main_implication_3 : Prop := axiom_jacobian_criterion → property_jacobian_ideal
def prop_full_rank_solutions_chain : Prop := root_continuation_monodromy → embedding_and_polynomial_approximation_discriminant_height_main_2 → is_full_rank_with_nonempty_solutions
def prop_derivations_transcendence_chain : Prop := embedding_and_polynomial_approximation_discriminant_height_main_2 → is_full_rank_with_nonempty_solutions → derivations_dual_to_transcendence_basis
def prop_vanishing_solution_chain : Prop := bounded_ratio_of_polynomial_evaluations → embedding_and_polynomial_approximation_discriminant_height_main_2 → solution_set_is_vanishing
def prop_clopen_property_chain : Prop := polynomial_divisibility_property_main_multivariable_approximation → linear_independence_from_norm_bound → embedding_and_polynomial_approximation_discriminant_height_main_2 → clopen_sets_satisfy_property
def prop_long_chain_eight_hypotheses : Prop := entropy_admissibility → orderability_in_high_dim → embedding_and_polynomial_approximation_discriminant_height_main_2 → is_full_rank_with_nonempty_solutions → derivations_dual_to_transcendence_basis → solution_set_is_vanishing → clopen_sets_satisfy_property →
  existence_of_subalgebra_and_chart_discriminant_height_main
def inverse_implies_local_homeomorphism_from_transcendence_basis : Prop := property_jacobian_ideal → adjoin_is_closed_embedding_with_zero_set → local_homeomorphism_from_transcendence_basis
def projection_implies_all_embedding_transfer : Prop := entropy_admissibility → pullback_covering_property → all_embedding_transfer
def long_chain_implies_finite_decomposition_property : Prop := nonvanishing_poly_dense → pullback_covering_property → adjoin_is_closed_embedding_with_zero_set → local_homeomorphism_from_transcendence_basis → compact_cover_by_local_sections → extension_with_nonvanishing_polynomial →
  all_embedding_transfer → finite_decomposition_property_discriminant_height_main
def five_hypotheses_implies_valuation_bound : Prop := entropy_admissibility → construction_property → finite_decomposition_property_discriminant_height_main → chart_compatibility_with_indexed_data → valuation_bound_from_chart_data
def thirteen_hypotheses_implies_valuation_wronskian_bound : Prop := axiom_jacobian_criterion → property_existence → approximation_data_dual_basis_matrix_structure → growth_param_conditions → matrix_nonsingularity_mod_p → existence_of_subalgebra_and_chart_discriminant_height_main → all_embedding_transfer → finite_decomposition_property_discriminant_height_main →
  chart_compatibility_with_indexed_data → valuation_bound_from_chart_data → height_approximation_main → nonnegativity_and_upper_bound → gluing_data_structure_derivation_height_main

structure hypothesis_bundle_discriminant_height_main : Prop where
  subalg_deriv_stability : cone_bound_implication_chain.subalgebra_stability_under_derivations
  exact_transcendence_degree_integrality : matrix_shift_integrality
  cover : orderability_in_high_dim
  analytic_solution_set : root_continuation_monodromy
  bounded : bounded_ratio_of_polynomial_evaluations
  function_growth_bounds : polynomial_divisibility_property_main_multivariable_approximation
  valuation_subring_characterization_dedekind_valuation_local_properties : linear_independence_from_norm_bound

theorem main_theorem_discriminant_height_main_3 (h : hypothesis_bundle_discriminant_height_main) (shift_deriv : axiom_jacobian_criterion) (model : opaque_prop_definition) (away : property_localization)
    (lift_to_QD : prop_a_implies_b_discriminant_height_main) (disc_height_prop : property_discriminant_height_main_2) (atlas : implication_to_covering) (two : property_discriminant_height_main_3) (glue : prop_four_hypothesis_chain)
    (presentation : main_implication_3) (sigma_tendsto_at_top : growth_param_conditions) (frame : matrix_nonsingularity_mod_p) (points : embedding_and_polynomial_approximation_discriminant_height_main_2) (cover : prop_full_rank_solutions_chain)
    (derivations_stable : prop_derivations_transcendence_chain) (height_one_set : prop_vanishing_solution_chain) (bounded_coefficient_condition : prop_clopen_property_chain) (existence_of_subalgebra_and_chart_height_bound_conjectures_3 : prop_long_chain_eight_hypotheses)
    (space : adjoin_is_closed_embedding_with_zero_set) (inverse : inverse_implies_local_homeomorphism_from_transcendence_basis) (finite : compact_cover_by_local_sections) (extend : extension_with_nonvanishing_polynomial)
    (projection : projection_implies_all_embedding_transfer) (weighted_tree_extension : long_chain_implies_finite_decomposition_property) (chart_compatibility_with_indexed_data_2 : chart_compatibility_with_indexed_data) (form : five_hypotheses_implies_valuation_bound)
    (triple_from_pair : thirteen_hypotheses_implies_valuation_wronskian_bound) (connected : nonvanishing_poly_dense) (common : pullback_covering_property) (comb : construction_property)
    (canonical : height_approximation_main) (f_is_additive : entropy_admissibility) (positive : nonnegativity_and_upper_bound) : gluing_data_structure_derivation_height_main :=
  have hc := cover h.analytic_solution_set points
  have hp := projection f_is_additive common
  have hd := weighted_tree_extension connected common space (inverse (presentation shift_deriv) space) finite extend hp
  triple_from_pair shift_deriv (atlas h.exact_transcendence_degree_integrality shift_deriv (model h.subalg_deriv_stability) away (lift_to_QD away) disc_height_prop) (glue shift_deriv away two) sigma_tendsto_at_top frame
    (existence_of_subalgebra_and_chart_height_bound_conjectures_3 f_is_additive h.cover points hc (derivations_stable points hc) (height_one_set h.bounded points)
      (bounded_coefficient_condition h.function_growth_bounds h.valuation_subring_characterization_dedekind_valuation_local_properties points)) hp hd chart_compatibility_with_indexed_data_2 (form f_is_additive comb hd chart_compatibility_with_indexed_data_2) canonical positive

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
