import Proofs.valuation_main_theorems

namespace bounded_height_framework.scheme_height_bounds.Val

open reduced_basis_valuation

theorem core_conjunction (h1 : bounded_absolute_value_lifts_to_valuation_prop) (h2 : valuation_extension_property_alias_valuation_main_theorems) (h3 : valuation_implication_chain_valuation_main_theorems) (h4 : valuation_extension_to_trace_bound) (h5 : jacobian_approximation_alias) (reduction_coordinate_height_dichotomy : jacobian_to_valuation_bound)
    (h7 : lattice_reduction_to_frame_degree_bound) (z_sub_x_ne_zero : val_prop_3) (h_sub_ne_zero : val_prop_4) (eval_sum_result_2 : val_prop_5) (hd_one_one : val_prop_6)
    (h12 : val_prop_7) (h13 : val_prop_8) (one_minus_s_sq : val_prop_9) (h_pow_le_3 : preserves_multisorted_complexity_diophantine_complexity_bounds) (pow_k_eq_16 : val_prop_11)
    (apply_bound_lemma : val_prop_12_valuation_main_theorems_2) (one_le_pow_eighteen : val_prop_13) (u_pow_pos : val_prop_14) (h_pow_le_pow_9 : val_prop_15) (h21 : val_prop_16)
    (blocks_eq : derivative_root_valuation_condition) (h23 : prop_f_reduced_basis_valuation) (h_sq_le_pow4 : valuation_extension_to_sum_product_inequality) (linear_bound_sq : val_condition_d) (h_pos_anti : val_condition_e) (h_exp_lower_bound_2 : val_condition_f)
    (h_is_integral_14 : val_condition_g) (hundred_q_pow_le : val_condition_h) (t_pow_bound : val_condition_i) (h31 : val_condition_j) :
    conjecture_bundle_reduced_basis_valuation → derivation_extension_and_trace → counting_bound_axioms.algebraic_valuation_extension → counting_bound_axioms.kappa_formula_for_linear_shift → entropy_admissibility := fun c p e d =>
  have entropy_admissibility_2 : bounded_absolute_value_lifts_to_valuation_valuation_main_theorems_3 := h1
  have gauss_norm_exists_2 : gauss_norm_exists := h2
  have h_val_ext : valuation_extension_and_algebraic_closure := h3 e gauss_norm_exists_2
  have h_trace_bound : valuation_extension_trace_bound := h4 e
  have power_sum_newton_identity : jacobian_approximation := h5
  have induced_character_power_sum_holds : valuation_bound_from_trace_powers := reduction_coordinate_height_dichotomy power_sum_newton_identity
  have trace_coeff_sum : frame_element_degree_bound := h7 c
  have index_indicator : l_function_analytic := z_sub_x_ne_zero c d
  have poly_eval_formula : frame_polynomial_evaluation_formula := h_sub_ne_zero c index_indicator trace_coeff_sum
  have polynomial_X_pow_times_renamed : frame_power_integrality_degree := eval_sum_result_2 c index_indicator trace_coeff_sum
  have residue_sum_formula : frame_residue_sum_formula := hd_one_one c index_indicator
  have traceForm : ring_module_structure := h12 c index_indicator trace_coeff_sum poly_eval_formula residue_sum_formula
  have h_trace_formula : frame_derivation_trace_formula := h13 c index_indicator
  have base_case_property : base_case_property_scheme_height_bounds := one_minus_s_sq c p index_indicator traceForm h_trace_formula
  have double_variable_polynomial_map : diophantine_approximation_main_4 := h_pow_le_3 index_indicator polynomial_X_pow_times_renamed
  have valuation_upper_bound : frame_valuation_upper_bound := pow_k_eq_16 gauss_norm_exists_2 h_val_ext h_trace_bound index_indicator polynomial_X_pow_times_renamed
  have below : equiv_structure := apply_bound_lemma gauss_norm_exists_2 induced_character_power_sum_holds index_indicator polynomial_X_pow_times_renamed
  have valuation_main_theorems : valuation_subring_membership_criterion_valuation_main_theorems := one_le_pow_eighteen gauss_norm_exists_2
  have subring_membership_3 : frame_valuation_subring_membership := u_pow_pos gauss_norm_exists_2 induced_character_power_sum_holds index_indicator polynomial_X_pow_times_renamed valuation_main_theorems
  have ae_level_set_membership : derivative_root_valuation_bound := h_pow_le_pow_9 gauss_norm_exists_2
  have poly_sub_lift_rel : nonarchimedean_coefficient_bounds := h21 gauss_norm_exists_2
  have commutator_is_torsion : valuation_integral_element_bound := blocks_eq ae_level_set_membership poly_sub_lift_rel
  have chain_from_atTop_convergence : admissible_growth := h23 c e gauss_norm_exists_2 index_indicator commutator_is_torsion
  have h_valuation_ineq : valuation_sum_product_inequality_valuation_main_theorems := h_sq_le_pow4 gauss_norm_exists_2
  have h_rho_bound_5 : valuation_partial_sum_rho_bound := linear_bound_sq gauss_norm_exists_2 index_indicator residue_sum_formula traceForm h_valuation_ineq
  have parent : valuation_partition_existence := h_pos_anti
  have edge : implicit_function_data_witt_verschiebung_filtration := h_exp_lower_bound_2 parent
  have valuation_coeff_decomp : valuation_coefficient_decomposition_existence := h_is_integral_14 residue_sum_formula traceForm double_variable_polynomial_map h_rho_bound_5 parent
  have entropy_ok : valuation_small := hundred_q_pow_le residue_sum_formula traceForm h_rho_bound_5 edge
  have valuation_determinant : valuation_determinant_characterization := t_pow_bound
  have valuation_main_thms : valuation_monotone_valuation_main_theorems := h31 valuation_determinant
  ⟨entropy_admissibility_2, gauss_norm_exists_2, h_val_ext, power_sum_newton_identity, h_trace_bound, induced_character_power_sum_holds, trace_coeff_sum, poly_eval_formula, index_indicator, polynomial_X_pow_times_renamed, residue_sum_formula, traceForm, base_case_property,
    double_variable_polynomial_map, valuation_upper_bound, below, subring_membership_3, chain_from_atTop_convergence, valuation_coeff_decomp, entropy_ok, valuation_determinant, valuation_main_thms⟩

end bounded_height_framework.scheme_height_bounds.Val
