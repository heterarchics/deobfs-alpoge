import Proofs.valuation_chart_existence

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

theorem core_conjunction (h1 : prop_separation) (h2 : setup_and_skeleton_imply_isomorphism_extension) (h3 : conjecture_implies_main_result) (h4 : cond_a_implies_b_d_e) (h5 : setup_skeleton_isomorphism_implies_action_condition) (reduction_coordinate_height_dichotomy : arith_definability_transfer)
    (h7 : setup_skeleton_separation_implies_valuation_separation_bound) (z_sub_x_ne_zero : setup_skeleton_adjoin_separation_implies_chart_existence) (h_sub_ne_zero : setup_skeleton_separation_implies_chart_sum_formula) (eval_sum_result_2 : setup_skeleton_implies_valuation_strict_bound) (hd_one_one : setup_skeleton_strict_bound_implies_chart_valuation_bound) (h12 : finite_set_chart_nonempty_prop)
    (h13 : valuation_chart_bound_implication) (one_minus_s_sq : valuation_chart_sum_formula_implication) (h_pow_le_3 : valuation_fraction_ring_polynomial_implication) (pow_k_eq_16 : main_valuation_extension_implication) (apply_bound_lemma : skeleton_axioms_extension_constraints_implication) (one_le_pow_eighteen : valuation_sum_decomposition_implication)
    (u_pow_pos : prop_implication_chain_6_valuation_chart_existence) (h_pow_le_pow_9 : prop_implication_chain_7_valuation_chart_existence) (h21 : prop_implication_chain_8) (blocks_eq : prop_implication_chain_9) (h23 : prop_implication_chain_10_valuation_chart_existence) (h_sq_le_pow4 : prop_implication_chain_12_lattice_reduction_main)
    (linear_bound_sq : setup_to_valuation_half_integer_implication) (h_pos_anti : full_hypotheses_to_invariant_point_implication) (h_exp_lower_bound_2 : extension_to_finite_subset_reduction_implication) (h_is_integral_14 : universal_sum_bound) (hundred_q_pow_le : structural_predicate_to_reduction_chain_b) (t_pow_bound : long_implication_chain_c_to_dependent_bounded)
    (h31 : final_lift_implication) (h32 : valuation_implication_chain_e) (h_inter_prop : valuation_implication_chain_f) (im_lower_bound_relaxation : chart_splitting_property_prop) (h_iterate_product_bound_2 : prop_implication_chain_5) (h_radical_pos : prop_implication_chain_11)
    (h_fact_dvd : skeleton_axioms_to_image_validity_implication) (G : setup_hypotheses_bundle) (K : skeleton_structure) (W : bundled_prop_structure_with_evaluation_and_reduction) :
    main_structure_reduced_basis_valuation ∧ approximation_refinement_reduced_basis_valuation ∧ (def_derivation_height_main_2 → combined_coverage_property → frame_existence_property_reduced_basis_valuation) :=
  have pointwise_eq_of_set_family := h1 G K W
  have ac := h5 G K (h2 G K) (h4 G K pointwise_eq_of_set_family (h3 G K W))
  have sigma_fst_is_nat_fn := h7 G K pointwise_eq_of_set_family
  have ins := pow_k_eq_16 (z_sub_x_ne_zero G K (reduction_coordinate_height_dichotomy G.def_X) sigma_fst_is_nat_fn) h12 im_lower_bound_relaxation (h13 G K sigma_fst_is_nat_fn (hd_one_one G K (eval_sum_result_2 G K))) (one_minus_s_sq G K (h_sub_ne_zero G K sigma_fst_is_nat_fn))
    (h_pow_le_3 G K)
  have re := apply_bound_lemma K.skel
  have st := one_le_pow_eighteen G K
  have ta := u_pow_pos G K W
  have height_data_distance := h_sq_le_pow4 G K (blocks_eq G K ta (h21 G K W st (h_pow_le_pow_9 G K ta))) (h23 K.skel) (h_radical_pos G K st (h_iterate_product_bound_2 G K))
  have ha := linear_bound_sq G K
  have cross_term_matrix := h_pos_anti G K ac sigma_fst_is_nat_fn ha
  have frame_derivative_formula := h_exp_lower_bound_2 ins ha cross_term_matrix
  ⟨⟨K.skel, K.gaussSum, K.vertex, K.coord, K.factor, K.split, K.inside, K.middle, K.slope_bound_cond, K.degree, K.fill,
    K.move, ac, K.cond_reduced_basis_2, W.surjective_cover, W.chains⟩, h_inter_prop G K W (h32 G K sigma_fst_is_nat_fn ins re height_data_distance),
    fun c n => h31 K n re frame_derivative_formula (hundred_q_pow_le K c height_data_distance cross_term_matrix) (t_pow_bound K c re height_data_distance cross_term_matrix frame_derivative_formula (h_is_integral_14 K.skel) (h_fact_dvd K.skel))⟩

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
