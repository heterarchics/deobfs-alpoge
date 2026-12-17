import Proofs.valuation_determinant_bounds

namespace bounded_height_framework.scheme_height_bounds.Loc

open reduced_basis_valuation

theorem core_conjunction (h1 : matrix_determinant_product) (h2 : valuation_det_bounds_elimination) (h3 : local_implication) (h4 : local_unit_determinant_selection_prop) (h5 : orthogonal_basis_valuation) (reduction_coordinate_height_dichotomy : ring_homomorphism_extension_prop)
    (h7 : local_graded_module_axiom_implication) (z_sub_x_ne_zero : main_implication_11) (h_sub_ne_zero : local_implication_double_a) (eval_sum_result_2 : local_implication_double_b) (hd_one_one : local_implication_double_c) (h12 : local_implication_single_c)
    (h13 : local_implication_chain_b) (one_minus_s_sq : generator_power_valuation) (h_pow_le_3 : local_implication_single_e) (pow_k_eq_16 : local_triple_implication_a) (apply_bound_lemma : local_triple_implication_b) (one_le_pow_eighteen : local_five_hypothesis_implication)
    (u_pow_pos : local_single_implication_f) (h_pow_le_pow_9 : local_single_implication_g) (h21 : local_triple_implication_approximation) (blocks_eq : local_four_hypothesis_implication) (h23 : local_triple_implication_base_change)
    (h_sq_le_pow4 : loc_prop_4) (linear_bound_sq : loc_prop_5_localization_main_results_2) (h_pos_anti : loc_prop_6) (h_exp_lower_bound_2 : loc_prop_7) (h_is_integral_14 : loc_prop_8) (hundred_q_pow_le : loc_prop_9)
    (t_pow_bound : loc_prop_10) (h31 : loc_prop_11) (h32 : main_implication_10) (h_inter_prop : local_prop_six_hypothesis_implication) (im_lower_bound_relaxation : pair_implication_galois_bound) (h_iterate_product_bound_2 : local_prop_seven_hypothesis_implication)
    (h_radical_pos : local_prop_five_hypothesis_implication_b) (h_fact_dvd : det_valuation_perturbation_bounds) (h_pow_mono_2 : local_prop_single_hypothesis_implication) (q_pow_scaled_lambda : local_prop_six_hypothesis_implication_d) (h_bound_82 : implies_bounded_lifting)
    (q_lam_sq_nonneg : span_membership_valuation_bounds) (h42 : local_prop_f_full_implication) (h_t_pow : local_prop_g_full_implication) :
    hypotheses → modular_action_structure := fun T =>
  have det_valuation_bound : local_determinant_valuation_bound := h1
  have det_schur_complement : matrix_det_block_formula := h2 T.val.pole det_valuation_bound
  have valuation_sup_preservation : local_valuation_sup_preservation := h3 T.extended_scheme_structure_instance.combined_axioms
  have unit_det_main_result : local_unit_determinant_selection_localization_main_results_3 := h4
  have local_drop_bound : local_drop_valuation_bound := h5 T.extended_scheme_structure_instance.combined_axioms valuation_sup_preservation unit_det_main_result
  have avoid : basis_element_not_in_span := reduction_coordinate_height_dichotomy
  have rational_smallness_equivalence_holds : local_graded_module_axiom := h7 T
  have ideal : local_ideal_axiom := z_sub_x_ne_zero T
  have mean : valuation_zero_splitting := h_sub_ne_zero T ideal
  have away_eval_at_Xk : local_division_axiom := eval_sum_result_2 T ideal
  have shift_deriv : derivation_full_space_bound := hd_one_one T ideal
  have local_reduction_compat : local_reduction_compatibility_axiom := h12 T
  have h_combined_condition : loc_combined_15_7_condition := h13 T rational_smallness_equivalence_holds ideal shift_deriv local_reduction_compat
  have h_loc_approx : loc_approximation_on_independent_set := one_minus_s_sq T
  have h_nonvanishing_6 : loc_nonvanishing_and_unit_at_gamma := h_pow_le_3 T
  have h_loc_nonvanishing : loc_nonvanishing_at_gamma := pow_k_eq_16 T h_loc_approx h_nonvanishing_6
  have derivations_from_lift_and_D : height_condition_complex := apply_bound_lemma T h_loc_approx h_nonvanishing_6 h_loc_nonvanishing
  have exact : global_zeta_properties := one_le_pow_eighteen T rational_smallness_equivalence_holds ideal mean derivations_from_lift_and_D
  have h_good_model : loc_existence_of_good_model := u_pow_pos T
  have local_compatibility : loc_compatibility_under_morphism := h_pow_le_pow_9 T.loc.skel
  have loc_prop_one_holds : loc_finite_set_approximation := h21 T local_compatibility
  have short : noncontracting_embedding := blocks_eq T h_good_model loc_prop_one_holds
  have h_base_change_preserved : loc_base_change_generator_preservation := h23 T ideal mean
  have loc_nonvanish : loc_nonvanishing_preservation_under_base_change := h_sq_le_pow4 T
  have loc_approx_transfer : loc_quadratic_approximation_transfer := linear_bound_sq T rational_smallness_equivalence_holds h_base_change_preserved loc_nonvanish
  have loc_valuation_at_neighbor : loc_valuation_pattern_at_neighbor := h_pos_anti T rational_smallness_equivalence_holds ideal
  have triangular_ramp_function : loc_expansion_in_terms_of_mu := h_exp_lower_bound_2 T rational_smallness_equivalence_holds ideal away_eval_at_Xk loc_valuation_at_neighbor
  have combine : loc_degree15_nonvanishing_on_complement := h_is_integral_14 T avoid rational_smallness_equivalence_holds ideal h_combined_condition derivations_from_lift_and_D
  have pick : injective_mapping_existence := hundred_q_pow_le T rational_smallness_equivalence_holds h_combined_condition combine
  have solve : local_valuation_transfer := t_pow_bound T rational_smallness_equivalence_holds ideal triangular_ramp_function
  have alternating_sum_operator : local_decomposition_condition := h31 T rational_smallness_equivalence_holds ideal
  have span : Span := h32 T rational_smallness_equivalence_holds ideal pick solve alternating_sum_operator
  have term_flhhws : local_approximation_extension := h_inter_prop T rational_smallness_equivalence_holds ideal mean exact
  have choose : local_finite_subset_existence := im_lower_bound_relaxation T rational_smallness_equivalence_holds ideal mean derivations_from_lift_and_D loc_approx_transfer
  have large_sieve_cond : local_small_valuation_existence := h_iterate_product_bound_2 T rational_smallness_equivalence_holds short span term_flhhws choose
  have sub_module_at_point : local_radius_bound := h_radical_pos T valuation_sup_preservation rational_smallness_equivalence_holds mean
  have length : local_sum_bound := h_fact_dvd T det_valuation_bound rational_smallness_equivalence_holds mean
  have norm_compat : norm_compatibility_property := h_pow_mono_2 T
  have local_linear_bound : local_linear_map_bound := q_pow_scaled_lambda T det_schur_complement local_drop_bound sub_module_at_point norm_compat
  have scale : scale_params := h_bound_82 T norm_compat
  have colon : local_multiplication_closure_localization_main_results := q_lam_sq_nonneg
  have scheme_height_bounds_2 : derivation_bound_property_scheme_height_bounds := h42 T derivations_from_lift_and_D norm_compat local_linear_bound
  have h_height_bounds_3 : main_inductive_property_scheme_height_bounds := h_t_pow T rational_smallness_equivalence_holds large_sieve_cond length local_linear_bound scale colon
  ⟨T.val.base_case_property, norm_compat, scheme_height_bounds_2, h_height_bounds_3⟩

end bounded_height_framework.scheme_height_bounds.Loc
