import Proofs.valuation_independence

namespace bounded_height_framework.definable_field_height_frame.valuation_implication_chain

open reduced_basis_valuation

set_option linter.unusedVariables false

theorem core_conjunction (h_pairwise_indep : pairwise_independent_alias) (h_height_bound_32 : diophantine_approximation_bound_alias_valuation_implication_chain_2_2) (h_valuation_chain : implication_chain_valuation_implication_chain_2) (admissible_path : is_admissible_path_alias)
    (gaussian_summability_bound : valuation_dominance_alias) (valuation_implication_3 : combined_axioms_imply_rank_characterization_valuation_implication_chain_2_3) (local_implication_b : local_implication_double_b) (matrix_reduction : main_log_height_bound) (h_weighted_sum_val : weighted_sum_change_implies_valuation_bound_step)
    (h_valuation_interp : valuation_interpolation_implies_bound_setup) (h_inj_result : lift_from_setup_hypotheses) (trans_degree_bound_2 : transcendence_degree_bound_alias_valuation_implication_chain_2_2) (bounded_dependence_growth_2 : bounded_dependence_growth) (prop_f_to_i : implication_prop_f_g_to_i)
    (h_intro_var_4 : perturbation_property_chain) (h_indep_pair_6 : triple_implication_a) (inter_independence_cond : inter_independence_condition) (h_axioms_conj : lift_implies_permutation_invariant_degree) (h_alias_implication : prop_c_alias_implication) (alias_bounded_injection : alias_bounded_multiset_injection)
    (h_last_component_13 : quadruple_implication_a) (h_q_holds : inter_implication_j) (h_trans_bound_2 : transcendence_bound_implies_algebraic_transfer) (h_triple_imp_d : triple_implication_d) (triple_impl_e : triple_implication_e)
    (h_alg_closed_galois : alias_alg_closed_galois_relative_rank) (h_relindex_formula : group_relindex_homomorphism_formula_prop) (h_field_implication : is_additive_surjective_map_prop) (valuation_bounds_5 : alias_basic_axioms_prop) (h_val_implication : prop_c_valuation_implication_chain_2)
    (h_problem_implication_3 : prop_d_valuation_implication_chain_2) (h_field_ext_val : prop_i_field_extension_valuation) (h_multiplicative_indep : multiplicative_independence_prop) (h_normalization : prop_g_valuation_implication_chain_2) (h_extra_45 : implies_multi_hypothesis_d)
    (intro_var_2 : three_prop_implies) (h_binom_bound : binomial_coefficient_bound_prop) (h_poly_growth_ineq : polynomial_growth_inequality_prop) (h_theta_diff : index_function_comparison_prop) (h_degree_bound_52 : prop_m_valuation_implication_chain_2) (inter_implies_pair_2 : inter_implies_pair_prop)
    (single_implies_b : single_hypothesis_implies_b) (h_witness_35 : order_prop_3_order_weight_and_properties_3) (disc_bound_implies_b : order_discriminant_implies_bounded_difference) (many_hyp_implies : bounded_difference_implies_monomial_key) (h_intro_40 : hypothesis_to_opaque_result_2) (h_intro_54 : implication_chain_to_main_conjecture_and_valuation_frame_4)
    (h_bounded_height : alternative_eight_prop_implication_chain) (h_dual_derivations : pair_prop_dual) :
    combined_axioms_bundle → conjecture_bundle_reduced_basis_valuation → counting_bound_axioms.algebraic_valuation_extension → Dual := fun h_dual_map h_dual_2 dual_construction =>
  have pairwise_indep_pf : pairwise_independent := h_pairwise_indep
  have h_summability : gauss_valuation_existence := h_height_bound_32
  have h_exact_structure : exact_normal_structure := admissible_path
  have h_bilinear_shift : val_subring_condition := gaussian_summability_bound
  have rank_char_result : rank_function_characterization := valuation_implication_3 h_dual_map
  have lift_instance : Lift := h_inj_result
  have h_height_closure : valuation_filter_properties := trans_degree_bound_2
  have h_val_approx_2 : approximate_valuation_extension := prop_f_to_i
  have h_theta_map_rational : theta_map_rational_linear := h_alias_implication
  have h_bounded_inj : bounded_multiset_injection := alias_bounded_injection
  have transcendental_rel_rank : transcendental_relfinrank_log_formula := triple_impl_e h_dual_map h_dual_2
  have h_alg_closed_2 : alg_closed_relfinrank_galois_index := h_alg_closed_galois
  have relindex_formula : group_relindex_homomorphism_formula := h_relindex_formula
  have surj_pair_cond : surjective_pair_condition := h_field_implication
  have h_cone_fundamental : cone_data_cone_fundamental_theory := h_multiplicative_indep
  have binom_coeff_bound : binomial_coefficient_bound_valuation_implication_chain_2 := h_binom_bound
  have growth_valuation_chain : polynomial_growth_inequality_valuation_implication_chain_2 := h_poly_growth_ineq
  have h_index_compare : index_function_comparison := h_theta_diff
  have inter_implies_pair_3 : inter_implies_pair := inter_implies_pair_2
  have disc_nonvanishing : order_discriminant_nonvanishing_property := h_witness_35
  have valuation_interp_prop : valuation_interpolation_property := h_valuation_chain dual_construction h_summability
  have h_weighted_map : local_division_axiom := local_implication_b h_summability
  have h_matroid_extension : matroid_extension := bounded_dependence_growth_2 h_height_closure
  have ext_compat : ext_compatibility_structure := h_intro_var_4 lift_instance
  have h_perm_invariant : perm_invariant_degree := h_axioms_conj lift_instance
  have h_main_arith_geom : main_arithmetic_geometry_results := h_last_component_13 h_bilinear_shift h_theta_map_rational h_bounded_inj
  have h_val_comb_trans : not_algebraically_independent_wrt_bound := h_q_holds dual_construction pairwise_indep_pf
  have trans_alg_transfer : transcendental_algebraic_transfer := h_trans_bound_2 h_height_closure
  have h_witt_commute : index_type_resolution_approximation_system := valuation_bounds_5 h_alg_closed_2 relindex_formula surj_pair_cond
  have h_normalization_2 : valuation_filter_convergence_property := h_normalization pairwise_indep_pf
  have h_galois_approximation : prime_approximation_evaluation := h_extra_45 pairwise_indep_pf
  have height_bounds_5 : scaled_difference_membership := h_degree_bound_52 h_exact_structure binom_coeff_bound growth_valuation_chain h_index_compare
  have h_kernel_norm_ineq : derivation_kernel_norm_inequality := single_implies_b inter_implies_pair_3
  have h_sl2_axioms : cone_support_smoothness := disc_bound_implies_b disc_nonvanishing
  have h_matrix_reduction : matrix_reduction_step := matrix_reduction h_weighted_map
  have valuation_bound_setup : valuation_bound_induction_setup := h_valuation_interp valuation_interp_prop
  have h_independent_pair_struct : independent_pair_structure := h_indep_pair_6 h_height_closure h_val_approx_2 ext_compat
  have resultant_size : valuation_resultant_size := h_triple_imp_d h_val_comb_trans trans_alg_transfer
  have most_zeros_bound : transcendental_degree_log_proportionality := h_val_implication transcendental_rel_rank h_witt_commute
  have h_decomp_condition : frame_unbounded_filtration := intro_var_2 pairwise_indep_pf valuation_interp_prop h_exact_structure h_cone_fundamental h_normalization_2 h_galois_approximation
  have monomial_key_val : monomial_key := many_hyp_implies h_sl2_axioms
  have valuation_implication_chain_2 : valuation_bound_induction_step_valuation_implication_chain_2 := h_weighted_sum_val h_matrix_reduction
  have indep_witness : Indep := inter_independence_cond h_matroid_extension h_val_approx_2 h_independent_pair_struct
  have base_change_power : base_change_mth_power := h_intro_40 monomial_key_val
  have h_admissibility_3 : admissibility_conditions_scheme_height_bounds := h_problem_implication_3 indep_witness resultant_size most_zeros_bound
  have h_entropy_struct : entropy_structure := h_field_ext_val valuation_implication_chain_2 valuation_bound_setup lift_instance indep_witness h_perm_invariant h_main_arith_geom h_admissibility_3
  have h_analytic_bounds : analytic_inequality_bounds := h_intro_54 h_exact_structure h_bilinear_shift rank_char_result h_entropy_struct h_decomp_condition height_bounds_5 h_kernel_norm_ineq
  have h_triple_nat : bounded_to_subring := h_bounded_height pairwise_indep_pf h_exact_structure h_bilinear_shift rank_char_result h_matroid_extension base_change_power h_analytic_bounds
  have h_dual : Dual := h_dual_derivations pairwise_indep_pf h_triple_nat
  h_dual

end bounded_height_framework.definable_field_height_frame.valuation_implication_chain
