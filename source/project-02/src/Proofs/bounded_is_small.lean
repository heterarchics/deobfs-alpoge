import Proofs.tensor_norm_box_property

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

theorem core_conjunction (h_transfer_2 : uniform_to_system) (h_prop_c_implies_d : prop_c_implies_d) (injective_sel_hyp : injective_selection_conclusion_alias) (tensor_norm_hypothesis : tensor_norm_product_basis_hypothesis_alias)
    (h_main_implication_7 : hypothesis_implies_conclusion_lattice_reduction_valuation_main_results) (h_triple_implication_3 : triple_implication_lattice_reduction_valuation_main_results) (single_hypothesis_implication : single_hypothesis_implies_a_lattice_reduction_valuation_main_results_2)
    (single_implies_b : single_hypothesis_implies_b) (intro_param_3 : order_section_nonvanishing_alias) (h_val_bound_11 : lead_condition_conclusion_alias) (p_adic_transfer_property_holds_ramsey_complexity_bounds : nullity_monotonicity) (valuation_set_closure : valuation_set_closure_conclusion_alias)
    (h_implies_conclusion : hypothesis_implies_conclusion_pair) (h_bound_39 : prop_implies_lattice_reduction_valuation_main_results_3) (h_lattice_reduction_4 : prop_implies_lattice_reduction_valuation_main_results_4) (prop_chain_lattice : prop_chain_to_lattice_reduction_valuation_main_results_2) (main_implication_16 : prop_chain_to_lattice_reduction_valuation_main_results_3)
    (implies_main_result : prop_implies_lattice_reduction_valuation_main_results_5) (h_chain_prop_2 : prop_chain_to_lattice_reduction_valuation_main_results_4) (h_prop_chain_5 : prop_chain_to_lattice_reduction_valuation_main_results_5) (main_result_6_2 : prop_implies_lattice_reduction_valuation_main_results_6)
    (lattice_reduction_result : prop_implies_lattice_reduction_valuation_main_results_7) (proj_converges_ball : prop_implies_lattice_reduction_valuation_main_results_8) (chain_prop_6 : prop_chain_to_lattice_reduction_valuation_main_results_6) (h_chain_step_7 : prop_chain_to_lattice_reduction_valuation_main_results_7)
    (h_prop_chain_to_lattice_reduction : prop_chain_to_lattice_reduction_valuation_main_results_8) (h_jacket_instance : lattice_axioms_to_linear_independence_vanishing) (h_prop_implies_main_10 : prop_implies_lattice_reduction_valuation_main_results_10) (h_main_results_11 : prop_implies_lattice_reduction_valuation_main_results_11)
    (h_chain_a_lattice : prop_imp_chain_a_lattice_reduction_valuation_main_results) (h_witness_91 : prop_imp_chain_b) (h_chain_c : prop_imp_chain_c) (h_chain_d : prop_imp_chain_d)
    (h_tensor_span : prop_alias_tensor_span_reflection) (imp_chain_e : prop_imp_chain_e) (h_imp_chain_f : prop_imp_chain_f) (h_imp_chain_g : prop_imp_chain_g)
    (intro_vars_4 : prop_imp_chain_h_lattice_reduction_valuation_main_results) (chain_i_hypothesis : prop_imp_chain_i_lattice_reduction_valuation_main_results) (h_chain_j : prop_imp_chain_j) (h_comp_bound_2 : prop_imp_chain_k)
    (prop_imp_chain_l_2 : prop_imp_chain_l) (q_reduce_result : implication_prop_f_g_to_h) (h_chain_n : prop_imp_chain_n) (chain_o_lattice : prop_imp_chain_o_lattice_reduction_valuation_main_results_3)
    (h_chain_a : implication_chain_a_lattice_reduction_valuation_main_results) (h_implication_chain_b : implication_chain_b_lattice_reduction_valuation_main_results) (q_pick : loc_prop_9) (h_chain_d_2 : implication_chain_d_lattice_reduction_valuation_main_results)
    (h_chain_e_lattice : implication_chain_e_lattice_reduction_valuation_main_results) (h_chain_f_result : implication_chain_f_lattice_reduction_valuation_main_results) (h_chain_g : implication_chain_g_lattice_reduction_valuation_main_results) (h_chain_witness : long_chain_implies_uniform_derivation_witness)
    (h_eval_formulas : base_implies_global_bound) (h_dual_2 : conjecture_bundle_reduced_basis_valuation) (h_dual_map : combined_axioms_bundle) (h_reduced_basis_valuation : main_structure_reduced_basis_valuation)
    (h_critical_set : approximation_refinement_reduced_basis_valuation) (h_diff_operator : differential_operator_structure) (h_valuation_growth : valuation_growth_and_submultiplicativity) (f_bijection_valued : derivation_extension_and_trace) (h_delta_lacunary : delta_function_and_lacunary_formula)
    (h_approx_props : nonnegativity_and_upper_bound) : power_condition :=
  have h_sub_equiv_mapped_3 : sub_equiv_mapped_inductive := h_transfer_2
  have h_inter : Inter := h_prop_c_implies_d
  have injective_selection : injective_selection_from_span_interpolation := injective_sel_hyp
  have main_results_3 : tensor_norm_product_basis_property_lattice_reduction_valuation_main_results_3 := tensor_norm_hypothesis
  have h_tensor_box_property : tensor_norm_submodule_box_property := h_main_implication_7 main_results_3
  have tensor_norm_box : algebraic_tensor_norm_box_property := h_triple_implication_3 h_dual_map main_results_3 h_tensor_box_property
  have h_bounded_coeff_span : exponential_twist_preservation := single_hypothesis_implication h_dual_map
  have h_kernel_norm_ineq : derivation_kernel_norm_inequality := single_implies_b h_dual_map
  have h_finite_places_bijection : finite_places_bijection := intro_param_3
  have h_lead_condition : monic_of_neg_degree := h_val_bound_11
  have cond_aeval_eval : conditional_aeval_evaluation := p_adic_transfer_property_holds_ramsey_complexity_bounds
  have h_valuation_closure : valuation_set_closure_property_lattice_reduction_valuation_main_results_3 := valuation_set_closure
  have w_filtration_bound : derivation_valuation_filtration_bound := h_implies_conclusion cond_aeval_eval
  have h_main_structure : main_prop_structure := h_bound_39 h_dual_2
  have valuation_vanishing : derivation_valuation_shift_property := h_lattice_reduction_4 h_dual_2
  have h_transfer_set_map : derivation_tensormap_filtration_shift := prop_chain_lattice h_dual_2 h_main_structure valuation_vanishing h_lead_condition
  have special_pair_condition : derivation_kernel_nonzero_intersection := main_implication_16 h_dual_2 h_inter h_transfer_set_map
  have h_adele_ideal_bound : adele_ideal_multiplication_bound := implies_main_result h_dual_2 h_main_structure
  have box_nonzero_exists : box_intersection_nonzero_exists := h_chain_prop_2 h_dual_2 h_main_structure valuation_vanishing h_lead_condition
  have h_step_down : step_down_two_index := h_prop_chain_5 h_dual_2 h_main_structure h_sub_equiv_mapped_3 h_inter h_transfer_set_map box_nonzero_exists
  have h_stabilization : eventual_predicate_stabilization := main_result_6_2 h_dual_2 h_main_structure h_sub_equiv_mapped_3
  have h_sep_separable : derivation_separation_separable := lattice_reduction_result h_dual_2 valuation_vanishing
  have h_proj_converges : eventually_proj_converges := proj_converges_ball h_dual_2 h_sep_separable
  have inv_char_bound : automorphism_orbit_separation := chain_prop_6 h_dual_2 h_main_structure valuation_vanishing
  have ode_lipschitz : ode_fixed_point_lipschitz := h_chain_step_7 h_dual_2 h_main_structure valuation_vanishing h_lead_condition
  have h_box_degree : box_degree_bound := h_prop_chain_to_lattice_reduction h_dual_2 h_main_structure h_sub_equiv_mapped_3 inv_char_bound ode_lipschitz
  have h_independence_bounds : combinatorial_structure_probabilistic_independence_bounds_2 := h_jacket_instance h_dual_2 h_main_structure
  have h_main_results : nonempty_lattice_reduction_valuation_main_results := h_prop_implies_main_10 h_dual_2
  have quasi_basis_conditions_2 : quasi_basis_conditions := h_main_results_11 h_dual_2 valuation_vanishing
  have embedding_span : injective_embedding_span := h_chain_a_lattice h_dual_2 quasi_basis_conditions_2
  have h_mobius_data : unique_delta_existence := h_witness_91 h_dual_2 h_main_structure quasi_basis_conditions_2 embedding_span
  have h_delta_box : delta_box_characterization := h_chain_c h_dual_2 valuation_vanishing quasi_basis_conditions_2
  have delta_inclusion_2 : delta_module_inclusion := h_chain_d h_dual_2 quasi_basis_conditions_2 embedding_span h_delta_box
  have valuation_span_decomp : tensor_span_reflection := h_tensor_span
  have h_additive_closure : additive_closure_property := imp_chain_e h_dual_2 h_main_structure h_adele_ideal_bound quasi_basis_conditions_2 embedding_span h_delta_box delta_inclusion_2 valuation_span_decomp
  have h_box_exists : box_intersection_existence := h_imp_chain_f h_dual_2 h_main_structure h_sub_equiv_mapped_3 h_lead_condition quasi_basis_conditions_2 embedding_span
  have single_elem_map : single_element_mapping := h_imp_chain_g h_dual_2 valuation_vanishing
  have h_good_decomposition : valuation_degree_property := intro_vars_4 h_dual_2 valuation_vanishing h_proj_converges quasi_basis_conditions_2 h_mobius_data
  have h_bounded_val_existence : bounded_valuation_existence := chain_i_hypothesis h_dual_2 h_main_structure quasi_basis_conditions_2 embedding_span h_delta_box single_elem_map h_good_decomposition
  have h_quad_bound : quadratic_bound_existence := h_chain_j h_dual_2 special_pair_condition quasi_basis_conditions_2 embedding_span h_delta_box h_box_exists h_bounded_val_existence
  have lattice_reduction_step : scaled_index_existence_lattice_reduction_valuation_main_results_3 := h_comp_bound_2 h_main_results h_mobius_data h_quad_bound h_stabilization h_additive_closure h_step_down
  have tensor_product_bound_3 : tensor_product_bound := prop_imp_chain_l_2 h_reduced_basis_valuation h_diff_operator h_lead_condition
  have galois_descend : galois_action_invariant := q_reduce_result h_dual_2 h_dual_map h_reduced_basis_valuation h_diff_operator
  have hmain_result : valuation_lower_bound_lattice_reduction_valuation_main_results := h_chain_n h_dual_2 h_reduced_basis_valuation h_critical_set h_lead_condition h_valuation_closure w_filtration_bound
  have h_integral_bound_7 : integral_existence_bound := chain_o_lattice h_dual_2 h_reduced_basis_valuation galois_descend
  have valuation_main_result : scaled_valuation_bound_lattice_reduction_valuation_main_results := h_chain_a h_reduced_basis_valuation h_bounded_coeff_span h_box_degree tensor_product_bound_3 galois_descend h_integral_bound_7
  have coeff_interpolation : coefficient_interpolation := h_implication_chain_b h_dual_2 h_reduced_basis_valuation h_independence_bounds
  have h_house_bounds : injective_mapping_existence := q_pick h_dual_2 h_reduced_basis_valuation injective_selection galois_descend coeff_interpolation
  have chain_condition : step_condition := h_chain_d_2 h_dual_map h_diff_operator h_tensor_box_property tensor_product_bound_3 galois_descend
  have h_quadratic_norm_ineq : quadratic_norm_inequality := h_chain_e_lattice h_reduced_basis_valuation hmain_result h_house_bounds
  have main_ineq_sum_bound : main_inequality_with_sum_bound := h_chain_f_result galois_descend valuation_main_result h_house_bounds
  have h_pointwise_lower : pointwise_lower_bound := h_chain_g h_reduced_basis_valuation chain_condition h_quadratic_norm_ineq main_ineq_sum_bound
  have unif_deriv_witness : uniform_derivation_witness :=
    h_chain_witness h_dual_2 h_dual_map h_valuation_growth h_inter h_tensor_box_property tensor_norm_box h_kernel_norm_ineq h_pointwise_lower
  h_eval_formulas f_bijection_valued h_delta_lacunary h_approx_props lattice_reduction_step unif_deriv_witness h_finite_places_bijection

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
