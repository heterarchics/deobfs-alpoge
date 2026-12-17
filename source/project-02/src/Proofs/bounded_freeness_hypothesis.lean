import Proofs.nonarch_valuation_classes

namespace bounded_height_framework.scheme_height_bounds.binary_tree

open reduced_basis_valuation

theorem core_conjunction (h1 : statement_a_alias) (h2 : statement_a_implies_b) (h3 : statement_a_implies_c) (h4 : main_implication_10) (h5 : statement_d_alias) (reduction_coordinate_height_dichotomy : statement_e_alias)
    (h7 : statement_e_implies_f) (z_sub_x_ne_zero : statement_e_implies_f_implies_g_valuation_norm_height_bounds) (h_sub_ne_zero : matrix_norm_and_weighted_sum_from_valuations) (eval_sum_result_2 : statement_valuation_triple) (hd_one_one : statement_i_alias) (h12 : statement_triple_implies_integral)
    (h13 : statement_j_alias) (one_minus_s_sq : statement_triple_implies_k) (h_pow_le_3 : covering_implies_function_algebra) (pow_k_eq_16 : implication_chain_a_valuation_norm_height_bounds) (apply_bound_lemma : implication_chain_b_valuation_norm_height_bounds) (one_le_pow_eighteen : implication_pair)
    (u_pow_pos : three_hypotheses_dual_height_result) (h_pow_le_pow_9 : single_implication_a) (h21 : lift_preserves_property_d_prop) (blocks_eq : single_implication_b) (h23 : cone_lift_transfer_2) :
    combined_axioms_bundle → counting_bound_axioms.algebraic_valuation_extension → Val.entropy_admissibility → main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem → definable_field_height_frame.Dual → entropy_admissibility := fun a e v p d =>
  have injective_linear_map_index_bound : sigma_type_of_fin_pairs := h1
  have h_sup_norm_equiv : sup_norm_equivalence := h2 injective_linear_map_index_bound
  have value_group_threshold : value_group_and_threshold_property := h3 injective_linear_map_index_bound
  have span_preserved : Span := h4 injective_linear_map_index_bound
  have measurable_class : measurable_function_class := h5
  have height_dichotomy : finite_set_valuation_properties_valuation_norm_height_bounds_3 := reduction_coordinate_height_dichotomy
  have ratio_suprema_closure_2 : ratio_suprema_closure := h7 height_dichotomy
  have log_ratio_closure_2 : log_ratio_closure := z_sub_x_ne_zero height_dichotomy ratio_suprema_closure_2
  have h_weighted_sum_id : matrix_weighted_sum_identity := h_sub_ne_zero measurable_class ratio_suprema_closure_2
  have h_valuation_norm : valuation_extension_property_valuation_norm_height_bounds := eval_sum_result_2 e v.affine_ratio_map v.poly
  have h_height_bounds_4 : fraction_ring_valuation_separation_valuation_norm_height_bounds_2 := hd_one_one
  have integral_result : Integral := h12 h_valuation_norm h_height_bounds_4
  have bound' : height_bounded_by := h13
  have compare' : has_disjoint_union_axioms := one_minus_s_sq height_dichotomy integral_result bound'
  have h_disc_height : hypothesis_bundle_discriminant_height_main := h_pow_le_3
  have measure_minkowski : measure_minkowski_constructions := pow_k_eq_16 p height_dichotomy compare'
  have h_height_bound_14 : height_and_minimal_polynomial_bound := apply_bound_lemma p h_disc_height measure_minkowski
  have integral_ineqs : local_existence_statement := one_le_pow_eighteen a height_dichotomy
  have sections' : divisor_class_properties := u_pow_pos a d height_dichotomy integral_ineqs
  have sum_formula_prop : sum_formula_property := h_pow_le_pow_9 p
  have simplified_transfer : transcendence_height_bounds := h21 a measure_minkowski integral_ineqs sections' sum_formula_prop
  have height_bounds_6 : bounded_height_root_condition_valuation_norm_height_bounds := blocks_eq p
  have clear_s_result : nonarchimedean_log_bound := h23 p height_dichotomy h_height_bound_14 height_bounds_6
  ⟨injective_linear_map_index_bound, h_sup_norm_equiv, value_group_threshold, span_preserved, measurable_class, ratio_suprema_closure_2, log_ratio_closure_2, h_weighted_sum_id, h_height_bound_14, integral_ineqs, sum_formula_prop, simplified_transfer, clear_s_result⟩

end bounded_height_framework.scheme_height_bounds.binary_tree
