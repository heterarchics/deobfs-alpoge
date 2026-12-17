import Proofs.ultraproduct_fiber_transfer

namespace bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework

open reduced_basis_valuation

theorem core_conjunction (h1 : implication_main_to_base) (h2 : prop_alias_c) (h3 : inter_independence_condition) (h4 : implication_main_to_alternative) (h5 : definition_of_final_property) (reduction_coordinate_height_dichotomy : prop_i_field_extension_valuation)
    (h7 : implication_to_next_step) (z_sub_x_ne_zero : implication_to_final_step) (h_sub_ne_zero : implication_to_auxiliary_ultraproduct_transfer_framework) (eval_sum_result_2 : implication_to_secondary) (hd_one_one : prop_b_implication) (h12 : implication_to_result) (h13 : lattice_reduction_implication_chain_a)
    (one_minus_s_sq : lattice_reduction_implication_chain_b) (h_pow_le_3 : implication_a_e_to_f_prop) (pow_k_eq_16 : alias_of_prop_d) (apply_bound_lemma : prop_imp_exists) (one_le_pow_eighteen : prop_j_h_k) :
    conjecture_bundle_reduced_basis_valuation → counting_bound_axioms.kappa_formula_for_linear_shift → Val.entropy_admissibility → entropy_admissibility := fun c d v =>
  have deriv' : derivation_preserves_bound := h1 c
  have h_nonvanishing_9 : regularity_lift_condition := h2 c deriv'
  have indep' : Indep := h3 c deriv' h_nonvanishing_9
  have valuation_transfer : valuation_transfer_ultraproduct_transfer_framework := h4 c
  have modular_form_exists : modular_form_existence_property := h5
  have entropy_structure_3 : entropy_structure := reduction_coordinate_height_dichotomy c h_nonvanishing_9 indep' valuation_transfer modular_form_exists
  have h_transfer_framework : valuation_extension_transfer_ultraproduct_transfer_framework := h7 c valuation_transfer entropy_structure_3
  have ramification_filtration : valuation_transfer_main := z_sub_x_ne_zero c valuation_transfer h_transfer_framework
  have h_euler_convergence : euler_product_convergence := h_sub_ne_zero c d
  have canon' : v_degree_decomposition_property := eval_sum_result_2 c deriv' modular_form_exists h_euler_convergence
  have dim' : bounded_independent_size := hd_one_one c
  have h_decomp_symm : differential_operator_structure := h12 c indep' canon' dim'
  have connected_near_roots : special_element_transfer := h13 c canon'
  have h_higher_transfer_2 : higher_structure_transfer := one_minus_s_sq c
  have card_sq_bound : height_data_structure_ultrafilter_limit_independence := h_pow_le_3 v.residue_sum_formula v.traceForm h_decomp_symm connected_near_roots h_higher_transfer_2
  have product' : function_field_decomposition := pow_k_eq_16
  have exists' : Exists := apply_bound_lemma c product'
  have extends_embedding_to_complex : main_implication_framework := one_le_pow_eighteen c
  ⟨deriv', h_nonvanishing_9, entropy_structure_3, ramification_filtration, canon', dim', h_decomp_symm, connected_near_roots, h_higher_transfer_2, card_sq_bound, exists', extends_embedding_to_complex⟩

end bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework
