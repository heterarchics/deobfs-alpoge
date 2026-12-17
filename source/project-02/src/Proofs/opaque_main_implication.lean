import Proofs.eigenvalue_decomposition

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

theorem core_conjunction (h_eigen_decomp : eigenvalue_decomposition_hypothesis_a) (eigenvalue_imp_a_to_b : eigenvalue_implication_a_to_b) (h_hypothesis_c : eigenvalue_decomposition_hypothesis_c) (imp_a_to_d : implication_a_to_d_prop)
    (h_impl : implication_a_c_d_to_e_prop) (h_pair_height : implication_a_e_to_f_prop) (h_morphism_data : rank_two_boundedness_prop) (h_hypothesis_11 : hypothesis_h_prop) (h_intro_var_25 : full_axioms_to_frame_compat_prop)
    (h_intro_assumption_3 : implication_i_j_to_k_prop) (implication_k_to_l : implication_i_k_to_l_prop) (h_implication_k_to_m : implication_i_k_to_m) (h_good_element : good_element_alias) (ramification_decomp : ramification_decomposition_from_group_action)
    (order_bounded_hyp : order_bounded_from_decomposition) (h_dichotomy_3 : order_dichotomy_from_decomposition) (h_valuation_rank : valuation_rank_from_lattice_axioms) (h_eigenvalue_div : eigenvalue_divisibility_from_axioms)
    (h_intro_var_55 : pullback_rank_bound_from_all_hypotheses) (h_intro_vars : cardinality_bounded_property) (h_l_analytic : val_prop_3) (h_jacket_instance : lattice_axioms_to_linear_independence_vanishing) (h_order_weight : implies_field_extension_valuation_4)
    (prop_implication_15 : lattice_axioms_to_two_point_galois_norm) (lattice_axioms_unit_value : lattice_axioms_to_unit_value_existence) (h_compat_8 : lattice_skeleton_action_to_compatibility) (h_frame_compat_2 : lattice_skeleton_frame_to_linear_map_compatibility)
    (h_apply_result : configuration_from_hypotheses) (h_integ_implies_ub : prop_implication_a_lattice_reduction_main_2) (h_prop5_chain : prop_5_hypothesis_chain) (h_transfer_property_2 : local_four_hypothesis_implication) (prop_8_hypothesis_chain_2 : prop_8_hypothesis_chain)
    (h_hypothesis_a : prop_single_hypothesis_a) (h_hyp_b : prop_single_hypothesis_b) (hypothesis_chain_b : prop_8_hypothesis_chain_b) (h_prop3_chain_a : prop3_hypothesis_chain_a_variant) (prop2_hypothesis_a : prop2_hypothesis_chain_a_variant)
    (q_reduce_result : implication_prop_f_g_to_h) (h_prop4_hyp_a : prop4_hypothesis_chain_a_variant) (chain_b_variant : prop4_hypothesis_chain_b_variant) (aux_apply_x : prop_hypothesis_chain_four)
    (h_prop5_c : prop5_hypothesis_chain_c_variant) (hypothesis_chain_d : prop5_hypothesis_chain_d_variant) (h_prop13_chain : prop_13_hypothesis_chain) (q_adapted : prop_implication_a_lattice_reduction_main_3) (q_drop_result : prop_implication_chain_12_lattice_reduction_main)
    (prop_c_lattice_main : prop_implication_c_lattice_reduction_main) (h_intro_var_13 : main_implication_8_extended_scheme_cofinal_bounds) (h_impl_e : prop_implication_e_lattice_reduction_main) (divisor_bound : prop_implication_f_lattice_reduction_main) (h_extra_72 : evaluation_bounds_and_jacobian)
    (h_intro_67 : prop_a_implies_prop_e) (prop_implication_14 : prop_implication_i_lattice_reduction_main_3) (localization_integral_closure : localization_and_integral_closure) (h_param_8 : universal_sum_bound) (c : conjecture_bundle_reduced_basis_valuation)
    (a : combined_axioms_bundle) (m : main_structure_reduced_basis_valuation) (choice_I2_lower_bound : def_derivation_height_main_2) (choice_alpha_exponential_bound : frame_existence_property_reduced_basis_valuation) (choice_lower_bound : differential_operator_structure) (choice_K_times_bound_choice_cardinality_bounds_2 : valuation_growth_and_submultiplicativity)
    (choice_n0_cubic_bound : derivation_extension_and_trace) (choice_divides_power_of_two : sublevel_set_inclusion) (choice_K_times_bound_choice_cardinality_bounds_3 : divisibility_condition_artin_hasse_witt_product) (choice_triple_product_bound_choice_cardinality_bounds_2 : delta_function_and_lacunary_formula) (gamma_two_lower_bound : nonnegativity_and_upper_bound) (gamma_two_upper_bound : power_condition) : bounded_depth_valuation_condition :=
  have h_eigenvalue_decomp : eigenvalue_decomposition_main_claim := h_eigen_decomp
  have eigenvalue_decomp : eigenvalue_decomposition_functoriality := eigenvalue_imp_a_to_b h_eigenvalue_decomp
  have h_char_poly_additivity : char_poly_additivity_over_independent_submodules := h_hypothesis_c
  have h_cyclic_chain_rank_bound : cyclic_chain_rank_bound := imp_a_to_d h_eigenvalue_decomp
  have h_zeta_structure : lattice_reduction_axioms_reduced_basis_valuation := h_impl h_eigenvalue_decomp h_char_poly_additivity h_cyclic_chain_rank_bound
  have height_limit_indep : height_data_structure_ultrafilter_limit_independence := h_pair_height h_eigenvalue_decomp h_zeta_structure
  have h_bounded_solution : ultraproduct_transfer_framework := h_morphism_data
  have modular_bound_main : modular_arithmetic_bound_lattice_reduction_main := h_hypothesis_11
  have perm_agreement : permutation_agreement_data := h_intro_var_25 c
  have group_action_on_matroid_2 : group_action_on_matroid := h_intro_assumption_3 c perm_agreement
  have meromorphic_bound : meromorphic_order_bound := implication_k_to_l c group_action_on_matroid_2
  have h_ramification_formula : ramification_formula := h_implication_k_to_m c group_action_on_matroid_2
  have h_frame_branch : frame_branch_basis_condition := h_good_element group_action_on_matroid_2 h_ramification_formula
  have h_finite_rep : ramification_decomposition_existence := ramification_decomp group_action_on_matroid_2 h_ramification_formula
  have h_order_bound : order_of_bounded_by_degree := order_bounded_hyp group_action_on_matroid_2 h_frame_branch h_finite_rep
  have h_order_2 : order_dichotomy := h_dichotomy_3 group_action_on_matroid_2 h_frame_branch h_finite_rep
  have h_val_lin_indep : valuation_linear_independence_and_rank := h_valuation_rank c
  have h_eigenvalue_divisibility : eigenvalue_order_divisibility := h_eigenvalue_div c perm_agreement group_action_on_matroid_2
  have h_large_alpha : pullback_order_finite_rank_bound_lattice_reduction_main_2 := h_intro_var_55 c perm_agreement group_action_on_matroid_2 h_ramification_formula h_val_lin_indep h_eigenvalue_divisibility
  have good_regime_structure : tree_data_validity := h_intro_vars h_eigenvalue_decomp h_bounded_solution h_order_bound h_eigenvalue_divisibility h_large_alpha
  have h_implies_valuation : l_function_analytic := h_l_analytic c h_val_lin_indep h_eigenvalue_divisibility
  have h_prob_indep_bounds : combinatorial_structure_probabilistic_independence_bounds_2 := h_jacket_instance c h_eigenvalue_decomp group_action_on_matroid_2 h_val_lin_indep h_eigenvalue_divisibility
  have h_tower_solution : tower_solution := h_order_weight modular_bound_main group_action_on_matroid_2 meromorphic_bound h_order_2 h_implies_valuation h_prob_indep_bounds
  have h_height_props : extended_scheme_height_properties := prop_implication_15 c group_action_on_matroid_2
  have h_exists_unit : exists_unit_value_at_scaled_element := lattice_axioms_unit_value c
  have h_compat_6 : group_action_compatibility_conditions := h_compat_8 c m.skel group_action_on_matroid_2
  have h_linear_map_compat : linear_map_T_compatibility := h_frame_compat_2 c m.skel perm_agreement h_compat_6
  have lift_implies_base_prop_2 : short_element_data := h_apply_result c m.skel h_height_props h_exists_unit
  have main_result_bundle_val : uniformly_bounded_params := h_integ_implies_ub m.skel h_eigenvalue_decomp eigenvalue_decomp h_zeta_structure height_limit_indep h_eigenvalue_divisibility good_regime_structure h_compat_6 h_linear_map_compat
    lift_implies_base_prop_2
  have char_product_formula : character_product_formula := h_prop5_chain m.skel group_action_on_matroid_2 h_height_props h_compat_6
  have noncontracting_embedding_2 : noncontracting_embedding := h_transfer_property_2 m.skel group_action_on_matroid_2 meromorphic_bound h_order_bound h_compat_6 char_product_formula
  have h_char_bound_2 : character_bound_disjunction := prop_8_hypothesis_chain_2 m.skel group_action_on_matroid_2 h_tower_solution h_compat_6 main_result_bundle_val char_product_formula noncontracting_embedding_2
  have h_encoding : partition_and_degree_sum_conditions := h_hypothesis_a m.skel
  have h_weighted_sum_bound_3 : weighted_sum_lower_bound_criterion := h_hyp_b m.skel
  have dual_basis_approx : approximation_data_structure_dual_basis_and_approximation := hypothesis_chain_b m.skel h_compat_6 main_result_bundle_val noncontracting_embedding_2 h_char_bound_2 h_encoding h_weighted_sum_bound_3
  have h_lattice_reduction_2 : exists_lattice_reduction_main := h_prop3_chain_a c m
  have valuation_ratio_result : valuation_ratio_bound_lattice_reduction_main := prop2_hypothesis_a a
  have h_galois_descend : galois_action_invariant := q_reduce_result c m
  have fixed_point_valuation_condition_2 : fixed_point_valuation_condition := h_prop4_hyp_a c m group_action_on_matroid_2
  have h_linear_equivariance : linear_equivariance_condition := chain_b_variant c m choice_lower_bound
  have chain_four : span_surjectivity_condition := aux_apply_x a m choice_lower_bound h_linear_equivariance
  have h_galois_witness : galois_witness_conclusion := h_prop5_c m choice_I2_lower_bound valuation_ratio_result fixed_point_valuation_condition_2
  have cardinality_identity : cardinality_sum_identity := hypothesis_chain_d h_eigenvalue_decomp valuation_ratio_result h_linear_equivariance chain_four
  have h_card_bound_59 : valuation_cardinality_bound_lattice_reduction_main := h_prop13_chain a m choice_alpha_exponential_bound choice_triple_product_bound_choice_cardinality_bounds_2 h_linear_map_compat main_result_bundle_val dual_basis_approx h_lattice_reduction_2 valuation_ratio_result h_galois_descend h_galois_witness cardinality_identity
  have data_lattice_reduction : exists_data_lattice_reduction_main := q_adapted c a choice_K_times_bound_choice_cardinality_bounds_2
  have h_zmod_sum : drop_bound_by_cardinality := q_drop_result a choice_K_times_bound_choice_cardinality_bounds_2
  have h_lattice : properties_lattice_reduction_main := prop_c_lattice_main c a
  have extended_scheme_cofinal_bounds_2 : shifted_derivation_valuation := h_intro_var_13 c
  have h_derivation_extremal : derivation_valuation_extremal := h_impl_e c a extended_scheme_cofinal_bounds_2
  have h_valuation_height_bounds : valuation_height_bounds_2 := divisor_bound a choice_n0_cubic_bound choice_divides_power_of_two choice_K_times_bound_choice_cardinality_bounds_3 h_derivation_extremal
  have h_jacobian_cover : basis_nonvanishing_det_property := h_extra_72 c choice_n0_cubic_bound extended_scheme_cofinal_bounds_2
  have prop_a_implies_e_2 : delta_function_structure := h_intro_67 a extended_scheme_cofinal_bounds_2 h_derivation_extremal h_valuation_height_bounds h_jacobian_cover
  have h_main_estimate : main_estimate_property := prop_implication_14 a h_card_bound_59 data_lattice_reduction h_zmod_sum h_derivation_extremal h_valuation_height_bounds prop_a_implies_e_2
  have h_module_gen_2 : kernel_intersection_bound := localization_integral_closure a
  h_param_8 a choice_K_times_bound_choice_cardinality_bounds_2 choice_triple_product_bound_choice_cardinality_bounds_2 gamma_two_lower_bound gamma_two_upper_bound h_lattice h_valuation_height_bounds h_jacobian_cover h_main_estimate h_module_gen_2

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
