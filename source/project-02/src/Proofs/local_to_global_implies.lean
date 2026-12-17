import Proofs.local_independence_bound
import Proofs.master_hypothesis_validity

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem local_implies_global : hypotheses → hypotheses_conjunction_scheme_height_bounds := fun T =>
have det_valuation_bound : local_determinant_valuation_bound := local_determinant_valuation_bound_holds
  have det_schur_complement : matrix_det_block_formula := local_implication_chain_result T.val.pole det_valuation_bound
  have valuation_sup_preservation : local_valuation_sup_preservation := loc_instance_localization_main_results_3 T.extended_scheme_structure_instance.combined_axioms
  have unit_det_main_result : local_unit_determinant_selection_localization_main_results_3 := local_unit_determinant_selection_localization_main_results_2
  have local_drop_bound : local_drop_valuation_bound := holds_localization_main_results T.extended_scheme_structure_instance.combined_axioms valuation_sup_preservation unit_det_main_result
  have avoid : basis_element_not_in_span := valuation_nonvanishing_inner_product
  have rational_smallness_equivalence_holds : local_graded_module_axiom := loc_main_result_localization_main_results_2 T
  have ideal : local_ideal_axiom := local_main_theorem_instance T
  have mean : valuation_zero_splitting := local_prop_double_a_instance T ideal
  have away_eval_at_Xk : local_division_axiom := diophantine_implies_local_division_localization_main_results T ideal
  have shift_deriv : derivation_full_space_bound := local_instance_implies_double_covering T ideal
  have local_reduction_compat : local_reduction_compatibility_axiom := local_prop_imp_single_c_holds T
  have h_combined_condition : loc_combined_15_7_condition := local_prop_imp_chain_b_holds T rational_smallness_equivalence_holds ideal shift_deriv local_reduction_compat
  have h_loc_approx : loc_approximation_on_independent_set := is_localization_main_results T
  have h_nonvanishing_6 : loc_nonvanishing_and_unit_at_gamma := local_quadratic_form_section_restated T
  have h_loc_nonvanishing : loc_nonvanishing_at_gamma := localization_main_result T h_loc_approx h_nonvanishing_6
  have derivations_from_lift_and_D : height_condition_complex := local_prop_imp_triple_b_holds T h_loc_approx h_nonvanishing_6 h_loc_nonvanishing
  have exact : global_zeta_properties := opaque_local_prop_imp_chain_c T rational_smallness_equivalence_holds ideal mean derivations_from_lift_and_D
  have h_good_model : loc_existence_of_good_model := local_prop_implication_single_result T
  have local_compatibility : loc_compatibility_under_morphism := local_prop_implies_single_g T.loc.skel
  have loc_prop_one_holds : loc_finite_set_approximation := loc_prop_1_holds T local_compatibility
  have short : noncontracting_embedding := hypothesis_chain_prop_seven T h_good_model loc_prop_one_holds
  have h_base_change_preserved : loc_base_change_generator_preservation := local_proposition_3_holds T ideal mean
  have loc_nonvanish : loc_nonvanishing_preservation_under_base_change := local_main_implication_holds T
  have loc_approx_transfer : loc_quadratic_approximation_transfer := loc_prop_5_localization_main_results_3 T rational_smallness_equivalence_holds h_base_change_preserved loc_nonvanish
  have loc_valuation_at_neighbor : loc_valuation_pattern_at_neighbor := loc_prop_6_holds T rational_smallness_equivalence_holds ideal
  have triangular_ramp_function : loc_expansion_in_terms_of_mu := loc_instance_or_proof T rational_smallness_equivalence_holds ideal away_eval_at_Xk loc_valuation_at_neighbor
  have combine : loc_degree15_nonvanishing_on_complement := loc_instance_localization_main_results_2 T avoid rational_smallness_equivalence_holds ideal h_combined_condition derivations_from_lift_and_D
  have pick : injective_mapping_existence := loc_main_result T rational_smallness_equivalence_holds h_combined_condition combine
  have solve : local_valuation_transfer := local_main_result T rational_smallness_equivalence_holds ideal triangular_ramp_function
  have alternating_sum_operator : local_decomposition_condition := local_property_main_result T rational_smallness_equivalence_holds ideal
  have span : Span := loc_main_theorem_instance T rational_smallness_equivalence_holds ideal pick solve alternating_sum_operator
  have term_flhhws : local_approximation_extension := local_result_prop_13 T rational_smallness_equivalence_holds ideal mean exact
  have sub_module_at_point : local_radius_bound := loc_prop_16_implication_chain T valuation_sup_preservation rational_smallness_equivalence_holds mean
  have norm_compat : norm_compatibility_property := local_claim_proof T
  have local_linear_bound : local_linear_map_bound := loc_main_result_localization_main_results_3 T det_schur_complement local_drop_bound sub_module_at_point norm_compat
  have scale : scale_params := scaling_factor_expression T norm_compat
  have colon : local_multiplication_closure_localization_main_results := local_ring_instance
  have wide : local_independence_condition := local_independence_holds T derivations_from_lift_and_D loc_approx_transfer local_linear_bound
  ⟨T.val.base_case_property, norm_compat, global_bound_from_local_localization_main_results T norm_compat wide, main_theorem_52 T det_valuation_bound rational_smallness_equivalence_holds (local_existence_main T rational_smallness_equivalence_holds ideal mean exact)
    short span term_flhhws norm_compat scale colon wide⟩

end bounded_height_framework.scheme_height_bounds.Loc
