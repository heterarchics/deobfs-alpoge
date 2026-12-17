import Proofs.valuation_extension_2

namespace bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions

theorem core_conjunction
    (main_result_holds_5 : main_theorem_statement_a) (valuation_size_and_membership : main_theorem_statement_b) (main_valuation_result_instance : main_theorem_statement_c) (valuation_subring_specialization : approximation_classification_chain) (main_result_restatement : main_theorem_statement_d)
    (valuation_quotient_and_divisor_sum : main_theorem_part_e) (main_theorem_module : main_theorem_part_f) (frame_element_existence : main_theorem_part_g) (valuation_pair_norm_relations : derivation_and_valuation_properties)
    (weighted_graph_laplacian_2 : rational_flow_solvability_alias) (rational_evaluation_properties : integer_approximation_implication) (integral_span_finite_module : is_additive_surjective_map_prop) (valuation_division_equivalence : finite_pole_approximation_implication) (valuation_indicator_nonnegativity : lattice_axioms_to_linear_independence_vanishing)
    (prop_implication_chain_6_holds : admissibility_implies_evaluation_surjectivity) (prop_implication_main : cubic_substitution_nonvanishing) (main_theorem_46 : scheme_structure_implies_valuation_growth_finiteness) (prop_implication_chain_7_holds : valuation_growth_implies_module_approximation)
    (valuation_span_coefficient_control : rank_two_boundedness_prop) (single_hypothesis_implication_result : scheme_structure_implies_restricted_galois_action) (opaque_prop_implication_theorem : scheme_structure_implies_linear_independence_from_nonmembership) (implication_chain_eight_proof : nonmembership_linear_independence_implies_weight_function) (prop_implication_conclusion : two_hypothesis_implication_to_valuation_membership)
    (main_result_27 : two_hypothesis_implication_to_finite_chart_decomposition) (frame_valuation_independence : three_hypothesis_implication_to_frame_chart_existence) (galois_move_module_component : implication_to_covering) (corollary_conjunction_of_four_props : four_hypothesis_implication_to_equivalent_characters) :
    main_prop_structure → hyperelliptic_data_bundle := fun k =>
  have valuation_bound_4 : is_upper_bound_valuation := main_result_holds_5 k
  have h_val_ext_exists : valuation_extension_existence_main_theorems_and_valuation_conditions := valuation_size_and_membership k
  have ha_witness : valuation_subring_bundle := main_valuation_result_instance k
  have h_decomp_8 : special_inverse_set := valuation_subring_specialization k valuation_bound_4 h_val_ext_exists ha_witness
  have h_m_admissibility : m_condition_admissibility := main_result_restatement k ha_witness
  have degree_expansion : m_condition_degree_expansion := valuation_quotient_and_divisor_sum k ha_witness h_m_admissibility
  have h_alg_closure_2 : m_condition_algebraic_closure := main_theorem_module k ha_witness h_m_admissibility
  have h_m_condition_2 : m_condition_existence := frame_element_existence k ha_witness h_m_admissibility
  have h_implicit_pt : graded_trace_decomposition := valuation_pair_norm_relations k ha_witness h_m_admissibility
  have h_param_3 : rational_flow_solvability := weighted_graph_laplacian_2
  have m_condition_integer : m_condition_integer_approximation := rational_evaluation_properties k h_alg_closure_2 h_implicit_pt h_param_3
  have h_field_implication : surjective_pair_condition := integral_span_finite_module k ha_witness h_m_admissibility degree_expansion h_alg_closure_2
  have h_m_condition : m_condition_finite_pole_approximation := valuation_division_equivalence k ha_witness h_m_admissibility h_field_implication
  have h_jacket_instance : combinatorial_structure_probabilistic_independence_bounds_2 := valuation_indicator_nonnegativity k ha_witness h_m_admissibility degree_expansion h_field_implication
  have h_ideal_bound_2 : m_condition_evaluation_surjectivity := prop_implication_chain_6_holds k ha_witness h_m_admissibility h_jacket_instance
  have h_core_indexed : descent_data_frobenius_lifting := prop_implication_main k
  have valuation_growth_fin : valuation_growth_finiteness := main_theorem_46 k
  have h_module_approx : module_approximation_by_finite_set := prop_implication_chain_7_holds k valuation_growth_fin
  have h_morphism_data : ultraproduct_transfer_framework := valuation_span_coefficient_control
  have trans_deg : transcendence_degree_realization := single_hypothesis_implication_result k
  have h_lin_indep_8 : linear_independence_from_nonmembership := opaque_prop_implication_theorem k
  have split_structure : weight_function_on_submodule := implication_chain_eight_proof k h_lin_indep_8
  have val_membership_2 : valuation_membership_in_value_group := prop_implication_conclusion k ha_witness
  have h_finite_chart : finite_set_chart_decomposition := main_result_27 k val_membership_2
  have h_frame_chart : frame_chart_with_subsingleton_index := frame_valuation_independence k h_lin_indep_8 val_membership_2
  have variety_cover_prop : property_existence := galois_move_module_component k trans_deg h_finite_chart h_frame_chart
  have h_divisibility_implication : equivalent_characters := corollary_conjunction_of_four_props k valuation_bound_4 h_core_indexed valuation_growth_fin
  ⟨valuation_bound_4, ha_witness, h_decomp_8, h_m_admissibility, degree_expansion, h_alg_closure_2, h_m_condition_2, h_implicit_pt, m_condition_integer, h_field_implication, h_m_condition, h_jacket_instance,
  h_ideal_bound_2, h_core_indexed, valuation_growth_fin, h_module_approx, h_morphism_data, trans_deg, h_lin_indep_8, split_structure, val_membership_2, h_finite_chart, h_frame_chart,
  variety_cover_prop, h_divisibility_implication⟩

end bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions
