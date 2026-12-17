import Proofs.valuation_deriv_axioms

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

theorem eight_hypotheses_to_opaque_conclusion_1 (l1 : trace_axioms_renamed) (q_times_H1_times_exp_le_H1_pi : trace_axioms_imply_intertwiner) (H1_pi_plus_terms_le_exp_T : graded_structure_renamed) (cp_log_q_times_H1_pi_le_q_times : trace_to_commutator_formula_implication) (counting_function_upper_bound_choice_cardinality_bounds : graded_commutator_scalar_identity_implication)
    (height_plus_one_le_two_pow_bit : squarefree_splitting_implication) (bit_length_le_threshold : graded_trace_bound_from_lattice_axioms) (not_dvd_eight : derivation_and_valuation_properties) : graded_trace_decomposition :=
  have co := cp_log_q_times_H1_pi_le_q_times l1 (q_times_H1_times_exp_le_H1_pi l1) H1_pi_plus_terms_le_exp_T
  not_dvd_eight H1_pi_plus_terms_le_exp_T co (counting_function_upper_bound_choice_cardinality_bounds H1_pi_plus_terms_le_exp_T co) (bit_length_le_threshold l1 H1_pi_plus_terms_le_exp_T height_plus_one_le_two_pow_bit)

theorem eight_hypotheses_plus_param_to_opaque_conclusion_2 (h1 : lattice_reduction_implies_valuation_axioms_lattice_reduction_core_3) (h2 : lattice_reduction_implies_derivative_axioms_lattice_reduction_core_2) (h3 : main_implication_3_lattice_reduction_core) (ceiling_quotient_formula : valuation_derivative_compatibility_chain) (degree_formula_local_embedding_approximation : prop_b_lattice_reduction_core)
    (unit_shift_lemma : prop_c_lattice_reduction_core) (pair_four_eq_neg_2 : prop_d_lattice_reduction_core) (pair_five_eq_inv : prop_e_lattice_reduction_core) (c : conjecture_bundle_reduced_basis_valuation) : derivation_extension_and_trace :=
  have lo := h3 c (h1 c) (h2 c)
  have frame_deriv_sum := ceiling_quotient_formula c (h1 c) lo
  pair_five_eq_inv c (h1 c) (h2 c) frame_deriv_sum (degree_formula_local_embedding_approximation c (h1 c) (h2 c) lo frame_deriv_sum) (unit_shift_lemma c (h1 c) (h2 c) lo frame_deriv_sum) (pair_four_eq_neg_2 c (h1 c) lo frame_deriv_sum)

theorem core_conjunction (l1 : trace_axioms_renamed) (q_times_H1_times_exp_le_H1_pi : trace_axioms_imply_intertwiner) (H1_pi_plus_terms_le_exp_T : graded_structure_renamed) (cp_log_q_times_H1_pi_le_q_times : trace_to_commutator_formula_implication) (counting_function_upper_bound_choice_cardinality_bounds : graded_commutator_scalar_identity_implication)
    (height_plus_one_le_two_pow_bit : squarefree_splitting_implication) (bit_length_le_threshold : graded_trace_bound_from_lattice_axioms) (not_dvd_eight : derivation_and_valuation_properties) (galois_gl_finite_fiber_2 : derivation_matrix_trace_formula_proposition) (h1 : lattice_reduction_implies_valuation_axioms_lattice_reduction_core_3) (h2 : lattice_reduction_implies_derivative_axioms_lattice_reduction_core_2)
    (h3 : main_implication_3_lattice_reduction_core) (h4 : main_implication_4_lattice_reduction_core) (h5 : main_implication_5_lattice_reduction_core) (reduction_coordinate_height_dichotomy : main_implication_6_lattice_reduction_core) (h7 : main_implication_7_lattice_reduction_core) (z_sub_x_ne_zero : statement_triple_implies_k)
    (h_sub_ne_zero : bounded_dependence_growth) (ceiling_quotient_formula : valuation_derivative_compatibility_chain) (degree_formula_local_embedding_approximation : prop_b_lattice_reduction_core) (unit_shift_lemma : prop_c_lattice_reduction_core) (pair_four_eq_neg_2 : prop_d_lattice_reduction_core) (pair_five_eq_inv : prop_e_lattice_reduction_core)
    (s1 : tangent_space_implies_solution_existence) (s2 : prop_g_lattice_reduction_core) (main_theorem_chain_2_main_implication_chains : prop_h_lattice_reduction_core) (m1 : prop_i_lattice_reduction_core) (double_poly_map : prop_j_lattice_reduction_core) (implication_chain_7 : prop_k_lattice_reduction_core)
    (galois_division_valuation : prop_l_lattice_reduction_core) (transfer_integral_closure : cond_a_b_g_i_k_m_n) (galois_analytic_div : prop_n_lattice_reduction_core) (stabilizer_axioms : prop_o_lattice_reduction_core) (chart_existence : prop_p_lattice_reduction_core) (pair_descent : prop_hypothesis_chain_four)
    (analytic_range_cont : prop_hypothesis_chain_nine) (card_bound_x : prop_hypothesis_chain_eight) (constraint_bound_2 : prop_hypothesis_chain_thirteen) (g1 : prop_hypothesis_chain_six) (g2 : prop_hypothesis_chain_three_short) (galois_factor_multiplicative : pullback_weight_bundle)
    (analytic_zeta_polynomial_dependence_result : prop_hypothesis_chain_three_approximation) (integer_null_vector_existence_result : prop_def_3) (auxiliary_lie_divisor_coefficient_bound : configuration_from_hypotheses) (main_hypotheses_implication_lie_lattice_entry_bounds : six_hypothesis_implication_chain) (c : conjecture_bundle_reduced_basis_valuation) (a : combined_axioms_bundle)
    (m : main_structure_reduced_basis_valuation) (f : differential_operator_structure) (r : finite_rank_formula) (b : valuation_growth_and_submultiplicativity) (n : combined_coverage_property) (s : frame_existence_property_reduced_basis_valuation) :
    derivation_extension_and_trace ∧ divisibility_condition_artin_hasse_witt_product ∧ sublevel_set_inclusion ∧ delta_function_and_lacunary_formula :=
  have v := eight_hypotheses_to_opaque_conclusion_1 l1 q_times_H1_times_exp_le_H1_pi H1_pi_plus_terms_le_exp_T cp_log_q_times_H1_pi_le_q_times counting_function_upper_bound_choice_cardinality_bounds height_plus_one_le_two_pow_bit bit_length_le_threshold not_dvd_eight
  have p := eight_hypotheses_plus_param_to_opaque_conclusion_2 h1 h2 h3 ceiling_quotient_formula degree_formula_local_embedding_approximation unit_shift_lemma pair_four_eq_neg_2 pair_five_eq_inv c
  have co := h1 c
  have la := h2 c
  have lo := h3 c co la
  have cs := h4 c co la lo
  have cartan_element_bracket_action := reduction_coordinate_height_dichotomy c co lo
  have frame_deriv_sum := ceiling_quotient_formula c co lo
  have nat_literal_bound := m1 c a m f
  have rc := double_poly_map c m f co nat_literal_bound
  have reindex_multiset_element := implication_chain_7 c m f la nat_literal_bound
  have scaled_reduction := galois_division_valuation c m co lo nat_literal_bound rc reindex_multiset_element
  have interleave_sequences_arithmetical_definability := stabilizer_axioms c co la lo nat_literal_bound rc scaled_reduction (transfer_integral_closure a) (galois_analytic_div c m f r co la lo nat_literal_bound rc)
  have lt := card_bound_x cartan_element_bracket_action (main_theorem_chain_2_main_implication_chains c co la v (s1 cs) (s2 c m)) nat_literal_bound scaled_reduction interleave_sequences_arithmetical_definability (chart_existence c m f r co nat_literal_bound rc) (pair_descent m f nat_literal_bound)
    (analytic_range_cont c f co lo nat_literal_bound rc reindex_multiset_element scaled_reduction)
  ⟨p, g2 c a, galois_factor_multiplicative a n p (g2 c a) (constraint_bound_2 c m f co lo frame_deriv_sum (degree_formula_local_embedding_approximation c co la lo frame_deriv_sum) nat_literal_bound rc reindex_multiset_element scaled_reduction interleave_sequences_arithmetical_definability) (g1 c a m f b),
    main_hypotheses_implication_lie_lattice_entry_bounds a s b (analytic_zeta_polynomial_dependence_result c a) (auxiliary_lie_divisor_coefficient_bound c a m b la lo cartan_element_bracket_action (z_sub_x_ne_zero c co la (h7 c co lo) (h5 c co la v cs)) (h_sub_ne_zero c co galois_gl_finite_fiber_2) lt
      (integer_null_vector_existence_result c (g2 c a)))⟩

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
