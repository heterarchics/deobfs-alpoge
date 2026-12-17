import Proofs.quadratic_form_valuation

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

theorem core_conjunction
    (order_prop_single_2 : order_prop_single) (h_base_implies_result : base_and_condition_implies_result) (h_prop_chain_b : prop_imp_chain_b) (h_base_rank_decomp : base_implies_rank_decomposition) (h_flag_decomposition : base_implies_flag_decomposition) (h_base_positivity_nonvanishing : base_implies_positivity_and_nonvanishing)
    (main_theorem_3_2 : base_implies_valuation_subring_bounded_valuation_module_main_theorems_3) (ring_hom_ext_prop : ring_homomorphism_extension_prop) (props_implies_g : base_and_props_implies_prop_g) (h_factorization_alias : field_element_factorization_alias) (h_prop_chain_4 : prop_j_implication)
    (valuation_eq_restriction_det : active_vertex_implies_extending_reduced_basis) (sub_implies_unique_ext : sub_implies_unique_extension) (valuation_torque_prop : prop_alias_c) (discriminant_fiber_impl : prop_a_implies_prop_d) (prop_a_implies_e_2 : prop_a_implies_prop_e)
    (h_symmetric_sum : multiset_symmetric_sum_identity_alias) (degree_bound_existence : degree_bound_existence_alias) (h_full_chain_conclusion : prop_full_chain_to_conclusion) (h_implies_valuation : val_prop_3) (trivial_pred_implication : splitting_field_implication)
    (h_phi_property : phi_property) (h_conjecture_2 : conjecture_2_proposition) (h_main_implication_5 : main_implication_final) (h_base_implies_conj4 : base_implies_conjecture_4) (prop_chain_to_k_2 : prop_chain_to_k) (factorization_bound_3 : base_implies_conjecture_6)
    (lift_preserves_presentation : base_implies_conjecture_7) (h_lattice_reduction : lattice_reduction_implication_chain_b) (h_prop_b : prop_b_implication) (h_aeval_growth : base_implies_global_bound) (base_implies_height : base_implies_local_height_decrement)
    (h_aux_bounds_2 : conjecture_12) (h_conjecture_13 : conjecture_13) (h_conj14 : conjecture_14) (h_hypothesis_result2 : hypothesis_to_opaque_result_2) (h_opaque_result_3 : hypothesis_to_opaque_result_3)
    (h_main_thm_3 : prop_implication_chain_c_valuation_module_main_theorems_3) (h_chain_d_valuation : prop_implication_chain_d_valuation_module_main_theorems) (h_opaque_result_4 : hypothesis_to_opaque_result_4) (hypothesis_result_5 : hypothesis_to_opaque_result_5) (h_cramer_det : prop_implication_chain_f_valuation_module_main_theorems)
    (h_lift_setup : lift_from_setup_hypotheses) (h_valuation_module_thm : prop_implication_chain_h_valuation_module_main_theorems) (h_vanishing_lift : three_hypotheses_dual_height_result) (h_dual_heights : statement_triple_implies_k) (h_opaque_result_6 : hypothesis_to_opaque_result_6)
    (h_weight_to_generic : weight_set_to_generic_point_implication) (witt_trig_to_diophantine : wittrig_evaluation_to_diophantine_implication) (h_submodule_transfer : submodule_to_quadratic_form_transfer_implication) (pullback_lin_indep_chain : prop_pullback_linear_independence_chain) (unique_ext_impl : unique_extension_to_complement_data_implication)
    (h_nonarch_prop : nonarchimedean_place_extension_prop) (h_basis_sum_holds : basis_ordering_sum_formula_holds) (height_implication_10 : height_implication_chain_10) (h_bilinear_val_formula : base_implies_bilinear_form_valuation_formula)
    (h_prop_order_nonvanishing : prop_order_nonvanishing) (dual_valuation_transfer : chain_to_all_coeffs_val_lt_one) (h_chain_to_main : chain_to_main_theorem_one) (h_submodule_rank_bound : long_chain_to_submodule_rank_bound_valuation_module_main_theorems_3) (universal_sum_bound_2 : universal_sum_bound)
    (h_rank_two_poly : chain_to_rank_two_polynomial_existence) (rank_two_decomposition : long_chain_to_rank_two_submodule_decomposition) (h_rank_one_bound : rank_one_nonpositive_bound_implication) (dominance_bound_hyp : dominance_bound_implication) (h_ordering_equiv : ordering_equivalence_prop)
    (module_approx_implication : existence_of_module_approximation_implication) (h_main_ineq_chain : main_inequality_long_chain) :
    main_prop_structure → height_inequality_statement_scheme_height_bounds → existence_of_module_approximation ∧ main_inequality_scheme_height_bounds := fun k h_main_prop_2 => by
  have h_exists_base : Base := ⟨k.def_X, k.combined_axioms⟩
  have h_witness_91 : unique_delta_existence := h_prop_chain_b h_exists_base
  have gauge_at_o : subadditive_monotone_functional := order_prop_single_2 h_exists_base h_witness_91
  have h_prime_sum_bounded : prime_sum_bounded_measurable := h_base_implies_result h_exists_base gauge_at_o
  have height_hypothesis : rank_decomposition_property := h_base_rank_decomp h_exists_base
  have h_intro_assumption_9 : flag_decomposition_property := h_flag_decomposition h_exists_base
  have h_positivity_2 : positivity_and_nonvanishing_property := h_base_positivity_nonvanishing h_exists_base
  have h_valuation_subring_5 : valuation_subring_bounded_property := main_theorem_3_2 h_exists_base
  have h_intro_2 : basis_element_not_in_span := ring_hom_ext_prop h_exists_base
  have h_nonzero_val_elem : existence_of_nonzero_valuation_element := props_implies_g h_exists_base h_positivity_2 h_valuation_subring_5
  have norm_transfer_ineq : field_element_factorization_property := h_factorization_alias
  have h_intro_var : matrix_split_data := h_prop_chain_4
  have hSub : Sub := valuation_eq_restriction_det
  have h_unique_extension : unique_extension_property_valuation_module_main_theorems := sub_implies_unique_ext hSub
  have h_intro_var_23 : regularity_lift_condition := valuation_torque_prop
  have weight_below : weight_below_after_subtracting_monomial := discriminant_fiber_impl h_intro_var_23
  have h_intro_67 : delta_function_structure := prop_a_implies_e_2 h_intro_var_23
  have h_symmetric_sum_2 : multiset_symmetric_sum_identity := h_symmetric_sum
  have degree_bound_main : degree_bound_existence_valuation_module_main_theorems := degree_bound_existence
  have h_epi_lift : epi_spec_lifting_property := h_full_chain_conclusion h_unique_extension h_intro_var_23
  have h_l_analytic : l_function_analytic := h_implies_valuation
  have h_analytic_solution : abelian_data := trivial_pred_implication h_exists_base
  have h_compositum : valuation_subring_existence_valuation_module_main_theorems := h_conjecture_2 h_exists_base
  have h_eval_eq_15 : set_indicator_representation := h_base_implies_conj4 h_exists_base
  have h_extra_35 : height_and_divisor_axioms := prop_chain_to_k_2 h_exists_base
  have height_with_unity_prepended : quotient_etale_pderiv_vanishing := h_phi_property h_exists_base h_analytic_solution h_extra_35
  have h_integrality_bounds : modular_action_structure := h_main_implication_5 h_exists_base h_valuation_subring_5 h_extra_35 h_compositum
  have h_bounded_4 : good_function_structure_probabilistic_independence_bounds := factorization_bound_3 h_exists_base h_intro_2 h_extra_35
  have h_main_implication_6 : full_equivalence_data := lift_preserves_presentation h_exists_base h_extra_35 h_compositum h_bounded_4
  have h_higher_transfer : higher_structure_transfer := h_lattice_reduction h_exists_base h_extra_35
  have h_gen_result : bounded_independent_size := h_prop_b h_exists_base h_valuation_subring_5
  have h_eval_formulas : power_condition := h_aeval_growth h_exists_base h_witness_91 h_eval_eq_15 h_extra_35 h_integrality_bounds h_higher_transfer h_gen_result
  have height_decrement_bound : local_height_decrement_bound := base_implies_height h_exists_base h_witness_91 h_eval_eq_15 h_extra_35 h_gen_result
  have h_piecewise : witt_vector_valuation_filtration := h_aux_bounds_2 h_exists_base h_extra_35 h_integrality_bounds h_main_implication_6 height_decrement_bound
  have height_lower_bound_2 : inductive_height_lower_bound := h_conjecture_13 h_exists_base gauge_at_o h_extra_35 h_integrality_bounds h_gen_result h_piecewise
  have h_intro_var_50 : height_decomposition_valuation_module_main_theorems := h_conj14 h_exists_base h_valuation_subring_5 h_intro_assumption_9 h_integrality_bounds h_gen_result
  have h_intro_40 : base_change_mth_power := h_hypothesis_result2 height_with_unity_prepended height_hypothesis h_intro_var_50 h_eval_formulas
  have h_height_property : arbitrary_length_height_property := h_opaque_result_3 height_with_unity_prepended h_intro_40
  have upper_height_bound_filtration_2 : upper_height_bound_filtration := h_main_thm_3 h_exists_base h_prime_sum_bounded h_extra_35 h_integrality_bounds h_piecewise h_height_property h_eval_formulas
  have h_base_finset : common_base_finset_existence := h_chain_d_valuation h_exists_base h_extra_35
  have h_monomial_shift : monomial_shift_condition := h_opaque_result_4 weight_below
  have cone_val_axiom : cone_valuation_axiom := hypothesis_result_5
  have hTop : Top := h_cramer_det h_exists_base gauge_at_o h_monomial_shift cone_val_axiom h_intro_var_50 height_lower_bound_2
  have h_inj_result : Lift := h_lift_setup height_with_unity_prepended norm_transfer_ineq h_intro_var hSub
  have h_lift_10 : lift_over_intermediate_field := h_valuation_module_thm h_exists_base h_analytic_solution h_inj_result
  have cone_exists : divisor_class_properties := h_vanishing_lift h_exists_base h_nonzero_val_elem norm_transfer_ineq h_lift_10 h_base_finset h_monomial_shift hTop h_height_property
  have simul_height_bounds : has_disjoint_union_axioms := h_dual_heights h_exists_base norm_transfer_ineq h_extra_35 h_integrality_bounds h_lift_10 h_base_finset h_monomial_shift hTop h_intro_var_50 upper_height_bound_filtration_2
  have intro_var_3 : complex_witness_predicate := h_opaque_result_6 h_intro_67 h_symmetric_sum_2 simul_height_bounds
  have h_growth_conditions : growth_param_conditions := h_weight_to_generic h_l_analytic cone_exists
  have h_height_bound_37 : diophantine_approximation_main_3 := witt_trig_to_diophantine height_with_unity_prepended h_growth_conditions
  have h_linear_map_transfer : linear_map_quadratic_form_transfer := h_submodule_transfer hSub
  have h_analytic_alg : analytic_function_algebra_2 := pullback_lin_indep_chain h_l_analytic h_linear_map_transfer h_intro_67 intro_var_3
  have complement_data_exists : existence_of_complement_data := unique_ext_impl h_unique_extension h_analytic_alg
  have height_compat_ext : iterative_approximation_estimates := h_nonarch_prop h_linear_map_transfer
  have h_basis_formula : basis_ordering_sum_formula_valuation_module_main_theorems_3 := h_basis_sum_holds
  have h_intro_65 : sieve_equidistribution := height_implication_10
  have h_val_sup_rank : valuation_bilinear_form_formula := h_bilinear_val_formula h_exists_base h_extra_35 h_intro_var
  have good_hypothesis_inst : good_hypothesis := h_prop_order_nonvanishing h_exists_base gauge_at_o h_unique_extension h_val_sup_rank
  have h_4 : MainHypothesis := dual_valuation_transfer h_exists_base gauge_at_o good_hypothesis_inst
  have h_main_result_12 : main_theorem_1_valuation_module_main_theorems := h_chain_to_main height_with_unity_prepended h_symmetric_sum_2 cone_exists
  have h_rank_bound_4 : submodule_rank_bound_valuation_module_main_theorems := h_submodule_rank_bound height_with_unity_prepended h_l_analytic h_unique_extension h_intro_65 h_basis_formula h_4 degree_bound_main h_main_result_12
  have h_param_8 : bounded_depth_valuation_condition := universal_sum_bound_2
  have h_rank_two_2 : rank_two_polynomial_existence := h_rank_two_poly h_param_8 cone_exists
  have h_rank_two : rank_two_submodule_decomposition := rank_two_decomposition h_l_analytic h_unique_extension h_intro_65 h_basis_formula h_4 h_epi_lift h_rank_two_2
  have rank_bound_5 : rank_one_nonpositive_bound := h_rank_one_bound h_unique_extension h_growth_conditions
  have h_dominance_bound : dominance_bound := dominance_bound_hyp h_unique_extension
  have ordering_equiv : ordering_equivalence := h_ordering_equiv
  have existence_of_module_approximation_2 : existence_of_module_approximation := module_approx_implication h_l_analytic h_unique_extension ordering_equiv
  have h_main_inequality : main_inequality_scheme_height_bounds := h_main_ineq_chain h_main_prop_2 height_with_unity_prepended h_height_bound_37 h_l_analytic h_unique_extension ordering_equiv complement_data_exists height_compat_ext h_basis_formula h_4 h_rank_bound_4 h_rank_two rank_bound_5 h_dominance_bound
  exact ⟨existence_of_module_approximation_2, h_main_inequality⟩

end bounded_height_framework.scheme_height_bounds.integral_element_structure
