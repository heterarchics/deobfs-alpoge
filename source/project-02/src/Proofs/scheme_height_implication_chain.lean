import Proofs.valuation_ratio_conditions

namespace bounded_height_framework.scheme_height_bounds.Inter

theorem core_conjunction
    (inter_implication_a_holds : inter_implication_extended_scheme_good_family) (hyperelliptic_support_decomposition_implication : inter_implication_b) (inter_implication_c_valuation_implication_chains_3 : inter_implication_c_valuation_implication_chains_2) (inter_implication_d_holds : inter_implication_d) (inter_implication_e_main_result : inter_implication_e)
    (inter_namespace_implication_f : inter_implication_f) (inter_instance_exists : inter_implication_g) (intermediate_energy_bound_from_six_hypotheses : inter_implication_h) (inter_implication_i_valuation_implication_chains_3 : inter_implication_i_valuation_implication_chains_2) (inter_property : loc_prop_9)
    (triple_implication_valuation_independence_separability : inter_implication_j) (inter_implication_k_valuation_implication_chains_3 : inter_implication_k_valuation_implication_chains_2) (degree_transfer_chain_implication : inter_independence_condition) (inter_instance : inter_implication_l) (intermediate_result_proof : intermediate_prop_a)
    (inter_product_formula_for_finrank_and_b_values : intermediate_prop_b) (inter_section_prop_j_h_k : prop_j_h_k) (main_result_inter_section_integral_section_main : base_and_condition_implies_result) (inter_main_statement : intermediate_prop_e) (intermediate_divisor_valuation_bound_instance : intermediate_prop_f)
    (inter_secondary_statement : intermediate_prop_g) (inter_tertiary_statement : intermediate_prop_h) (inter_instance_prop_i : inter_prop_i) (inter_instance_prop_j : inter_prop_j) :
    main_prop_structure → hyperelliptic_data_bundle → existence_of_bilinear_form_scheme_height_bounds := by
  intro k l
  have bounded_submodule_family : good_tuple_structure_truncated_gauge_approximation := inter_implication_a_holds k
  have h_support_decomp : support_decomposition_property := hyperelliptic_support_decomposition_implication k l bounded_submodule_family
  have h_valuation_fact : power_valuation_factorization := inter_implication_c_valuation_implication_chains_3 k l h_support_decomp
  have mult_prop : bounded_valuation_multiplicativity := inter_implication_d_holds k l bounded_submodule_family h_support_decomp h_valuation_fact
  have witt_vector_poly_eval_2 : witt_vector_poly_eval := inter_implication_e_main_result k l h_support_decomp h_valuation_fact mult_prop
  have branch_data_instance : branch_data := inter_namespace_implication_f k
  have h_artin_frobenius : artin_l_frobenius := inter_instance_exists k l branch_data_instance
  have leading_coeff_bound : intermediate_energy_bound := intermediate_energy_bound_from_six_hypotheses k l bounded_submodule_family h_support_decomp h_valuation_fact h_artin_frobenius
  have house_degree_bound : field_galois_approximation := inter_implication_i_valuation_implication_chains_3 k bounded_submodule_family witt_vector_poly_eval_2 leading_coeff_bound
  have q_pick : injective_mapping_existence := inter_property
  have h_q_holds : not_algebraically_independent_wrt_bound := triple_implication_valuation_independence_separability k l bounded_submodule_family h_support_decomp
  have h_hermite_conditions : hermite_reduction_conditions := inter_implication_k_valuation_implication_chains_3 k bounded_submodule_family q_pick h_q_holds
  have inter_independence_cond : Indep := degree_transfer_chain_implication k bounded_submodule_family mult_prop witt_vector_poly_eval_2 house_degree_bound q_pick h_q_holds
  have h_inter_subadditivity : intermediate_subadditivity_bound := inter_instance k bounded_submodule_family mult_prop witt_vector_poly_eval_2
  have h_val_dim_bound : valuation_dimension_and_covering_bounds := intermediate_result_proof k bounded_submodule_family mult_prop witt_vector_poly_eval_2 h_q_holds h_hermite_conditions inter_independence_cond h_inter_subadditivity
  have h_valuation_implication : valuation_subring_extension_valuation_implication_chains := inter_product_formula_for_finrank_and_b_values
  have h_extend_2 : main_implication_framework := inter_section_prop_j_h_k k bounded_submodule_family h_valuation_implication
  have h_prime_sum_bounded : prime_sum_bounded_measurable := main_result_inter_section_integral_section_main k
  have main_approx_thm : main_approximation_theorem := inter_main_statement bounded_submodule_family q_pick h_q_holds inter_independence_cond h_extend_2 h_prime_sum_bounded
  have divisor_val_bound : intermediate_divisor_valuation_bound := intermediate_divisor_valuation_bound_instance
  have h_symmetry_valuation : bilinear_form_symmetry_valuation_implication_chains := inter_secondary_statement q_pick h_q_holds inter_independence_cond h_prime_sum_bounded
  have bilinear_form_degree : bilinear_form_degree_formula := inter_tertiary_statement k l bounded_submodule_family q_pick h_q_holds
  have h_lower_bound_13 : inter_lower_bound_condition := inter_instance_prop_i k l bounded_submodule_family house_degree_bound q_pick h_q_holds h_valuation_implication h_extend_2 h_prime_sum_bounded divisor_val_bound h_symmetry_valuation bilinear_form_degree
  have approx_spec_factorization : approx_pair_def := inter_instance_prop_j k bounded_submodule_family witt_vector_poly_eval_2 q_pick h_q_holds h_val_dim_bound h_prime_sum_bounded h_symmetry_valuation bilinear_form_degree h_lower_bound_13
  intro L Ω K _ _ _ _ _ t x ht hx
  choose r hr using main_approx_thm L Ω K t x ht hx
  refine ⟨Finsupp.linearCombination ℚ fun T' => Finsupp.linearCombination ℚ (r T'), approx_spec_factorization L Ω K t x ht hx _ ?_⟩
  intro T' T
  simpa using hr T' T

end bounded_height_framework.scheme_height_bounds.Inter
