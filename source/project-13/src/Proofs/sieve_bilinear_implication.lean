import Proofs.tower_exponent_descent_bounds

namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

def implication_chain_to_sieve_bilinear_intersection_axioms_5 : Prop := is_sieve → wasserstein_metric_inequalities → matrix_update_approximation → reduction_implies_step_structure → lift_approximation_transfer
def implication_chain_to_sieve_bilinear_intersection_axioms_6 : Prop := is_sieve → matrix_update_approximation → reduction_implies_step_structure → field_update_discrepancy → lift_approximation_transfer → lift_basic_properties
def implication_chain_to_sieve_bilinear_intersection_axioms_7 : Prop := is_sieve → transcendence_height_bounds → field_update_discrepancy → coprime_weight_combination → lift_approximation_transfer → growth_sequence_moments
def conjecture_variant_1_statement : Prop := is_sieve → height_log_max_one_inequalities → matrix_update_approximation → reduction_implies_step_structure → field_update_discrepancy → modular_injectivity_and_distance →
    katet_midpoint_distance_bound → lift_approximation_transfer →
  lattice_weighted_bounds
def conjecture_variant_2_statement : Prop := is_sieve → wasserstein_metric_inequalities → matrix_update_approximation → reduction_implies_step_structure → field_update_discrepancy → base_case_nonnegativity → lift_approximation_transfer →
    lift_elimination
def implication_chain_to_sieve_bilinear_intersection_axioms_11 : Prop := is_sieve → reduction_implies_step_structure → field_update_discrepancy → shifted_summation_bound → lift_approximation_transfer → scaled_valuation_sum_type
def hypothesis_pair_simple : Prop := good_basis_exists → all_fields_have_bounded_basis
def hypothesis_single : Prop := combinatorial_ordering_statement
def hypothesis_pair_conditional : Prop := combinatorial_ordering_statement → matrix_invariance_main_estimates_and_descent
def hypothesis_triple_1 : Prop := matrix_update_approximation → combinatorial_ordering_statement → weight_swap_invariance
def hypothesis_triple_2 : Prop := matrix_update_approximation → combinatorial_ordering_statement → gram_construction
def hypothesis_pair_conditional_2_main_estimates_and_descent_3 : Prop := field_update_discrepancy → lift_gluing_bound
def hypothesis_triple_3 : Prop := is_sieve → top_bot_combination_bound → combinatorial_ordering_statement → large_lift_construction
def conjecture_variant_3_statement : Prop := is_sieve → height_log_max_one_inequalities → reduction_implies_step_structure → field_update_discrepancy → density_prime_property_implications → wasserstein_metric_inequalities →
    weight_swap_invariance →
  large_lift_construction →
  prime_selection_bound
def hypothesis_single_2 : Prop := height_decomposition_bound_main_estimates_and_descent
def conjecture_variant_4_statement : Prop := is_sieve → height_log_max_one_inequalities → matrix_update_approximation → reduction_implies_step_structure → field_update_discrepancy → density_prime_property_implications →
    wasserstein_metric_inequalities →
  katet_midpoint_distance_bound → lift_approximation_transfer → combinatorial_ordering_statement → gram_construction → large_lift_construction → prime_selection_bound → height_decomposition_bound_main_estimates_and_descent →
  lattice_step_insertion
def conjecture_variant_5_statement : Prop := is_sieve → height_log_max_one_inequalities → reduction_implies_step_structure → field_update_discrepancy → density_prime_property_implications → wasserstein_metric_inequalities →
    lift_approximation_transfer →
  combinatorial_ordering_statement → weight_swap_invariance → large_lift_construction → prime_selection_bound → height_decomposition_bound_main_estimates_and_descent →
  lattice_swap_step
def conjecture_variant_6_statement : Prop := is_sieve → reduction_implies_step_structure → field_update_discrepancy → lift_approximation_transfer → lift_basic_properties → growth_sequence_moments →
    combinatorial_ordering_statement → matrix_invariance_main_estimates_and_descent →
  lattice_master_property
def conjecture_variant_7 : Prop := height_log_max_one_inequalities → lift_basic_properties → lift_elimination → combinatorial_ordering_statement → lift_gluing_bound → lattice_swap_step →
    lattice_master_property → lattice_offset_reduction
def condition_d_main_estimates_and_descent_2 : Prop := lift_basic_properties → growth_sequence_moments → lattice_weighted_bounds → lift_elimination → scaled_valuation_sum_type → lift_single_coordinate_bound
def condition_e_main_estimates_and_descent : Prop := lift_basic_properties → lift_single_coordinate_bound → base_case_from_iterated_bound
def condition_f : Prop := lift_basic_properties → combinatorial_ordering_statement → lift_gluing_bound → lattice_step_insertion → lattice_master_property → lattice_subset_sum_bound
def condition_g : Prop := lattice_subset_sum_bound → lattice_offset_reduction → lattice_master_property → lattice_empty_subset_bound
def conjecture_variant_8 : Prop := height_log_max_one_inequalities → combinatorial_ordering_statement → lift_gluing_bound → lattice_swap_step → lattice_offset_reduction → lattice_empty_subset_bound →
    lattice_master_property →
  lattice_constant_weight_bound
def transcendence_to_key_structure_implication : Prop := transcendence_height_bounds → all_kernels_are_good
def prop_d_sieve_bilinear_intersection_axioms : Prop := is_sieve → transcendence_height_bounds → matrix_update_approximation → reduction_implies_step_structure → has_representative_structure → all_kernels_are_good → witt_relation_holds_for_all
def prop_e_sieve_bilinear_intersection_axioms : Prop := scaled_phase_map_valuation_shift
def prop_f_sieve_bilinear_intersection_axioms : Prop := is_sieve → matrix_update_approximation → witt_relation_holds_for_all → scaled_phase_map_valuation_shift → pullback_homogeneity_preservation
def prop_g_sieve_bilinear_intersection_axioms : Prop := witt_relation_holds_for_all → scaled_phase_map_valuation_shift → weight_substitution_preserves_approximation_main_estimates_and_descent
def prop_h_sieve_bilinear_intersection_axioms : Prop := field_update_discrepancy → exponential_pi_parameter_bounds
def prop_i_sieve_bilinear_intersection_axioms : Prop := is_sieve → wasserstein_metric_inequalities → reduction_implies_step_structure → density_prime_property_implications → all_kernels_are_good → approximation_stability_and_error_bounds
def prop_j_sieve_bilinear_intersection_axioms : Prop := approximation_relation_algebraic_properties
def prop_k_sieve_bilinear_intersection_axioms : Prop := is_sieve → matrix_update_approximation → reduction_implies_step_structure → base_case_nonnegativity → scaled_phase_map_valuation_shift → existence_of_approximation_with_degree_bound
def prop_l_group_action_extension : Prop := is_sieve → height_log_max_one_inequalities → reduction_implies_step_structure → top_bot_combination_bound → sqrt_product_mu_bounds
def prop_hypothesis_chain_1 : Prop := is_sieve → height_log_max_one_inequalities → witt_relation_holds_for_all → scaled_phase_map_valuation_shift → exponential_pi_parameter_bounds → approximation_stability_and_error_bounds → sqrt_product_mu_bounds →
    prime_power_approximation_existence
def prop_n_doubling_approximation_via_group_element : Prop := is_sieve → transcendence_height_bounds → reduction_implies_step_structure → coprime_weight_combination → all_kernels_are_good → bilinear_extension_sum_injection_lemmas
def partition_extension_structure : Prop := all_kernels_are_good → witt_relation_holds_for_all → exponential_pi_parameter_bounds → approximation_stability_and_error_bounds → bilinear_extension_sum_injection_lemmas → decomposition_data_entropy_decomposition_determinant
def prop_p_height_pair_bound : Prop := height_inequality_for_lattice_points
def prop_alias_subvariety_intersection_bound : Prop := bilinear_form_bound_via_lattice_data
def prop_alias_filtration_step_properties : Prop := decomposition_structure_exists
def implication_a_weight_compatibility : Prop := decomposition_structure_exists → log_polynomial_estimate
def implication_b : Prop := wasserstein_metric_inequalities → decomposition_structure_exists → decomposition_weight_bounds_exist
def implication_c : Prop := wasserstein_metric_inequalities → decomposition_structure_exists → decomposition_weight_bounds_exist → decomposition_weighted_approximation
def implication_d : Prop := decomposition_structure_exists → existence_of_approximation_with_degree_bound → pullback_homogeneity_preservation → decomposition_data_entropy_decomposition_determinant → decomposition_nonempty_under_std
def implication_e : Prop := is_sieve → transcendence_height_bounds → decomposition_structure_exists → all_kernels_are_good → prime_power_approximation_existence → degree_approximation_bounds
def implication_f : Prop := decomposition_structure_exists → approximation_relation_algebraic_properties → iterated_update_truncated_sums
def prop_hypothesis_chain_2 : Prop := decomposition_structure_exists → decomposition_weight_bounds_exist → witt_relation_holds_for_all → exponential_pi_parameter_bounds → approximation_stability_and_error_bounds → approximation_relation_algebraic_properties →
    iterated_update_truncated_sums → lipschitz_group_action_bound
def implication_h_sieve_bilinear_intersection_axioms : Prop := is_sieve → decomposition_structure_exists → log_polynomial_estimate → exponential_pi_parameter_bounds → prime_unit_zmod_and_sigma_equiv
def implication_i : Prop := distance_squared_lower_bounds → decomposition_weight_bounds_exist → cardinality_iterate_bounds
def implication_j : Prop := lipschitz_group_action_bound → cardinality_iterate_bounds → s_function_inequality
def prop_hypothesis_chain_3 : Prop := has_representative_structure → sup_norm_shift_bounds → all_kernels_are_good → lipschitz_group_action_bound → prime_unit_zmod_and_sigma_equiv → s_function_inequality →
    sqrt_two_power_inequality
def implication_l_sieve_bilinear_intersection_axioms : Prop := decomposition_structure_exists → decomposition_weight_bounds_exist → decomposition_weighted_approximation → pullback_homogeneity_preservation → exponential_pi_parameter_bounds → approximation_stability_and_error_bounds → holds_main_estimates_and_descent_4
def implication_m_sieve_bilinear_intersection_axioms : Prop := decomposition_structure_exists → log_polynomial_estimate → exponential_pi_parameter_bounds → lipschitz_group_action_bound → holds_main_estimates_and_descent_5
def implication_n : Prop := decomposition_structure_exists → decomposition_weight_bounds_exist → witt_relation_holds_for_all → exponential_pi_parameter_bounds → approximation_stability_and_error_bounds → holds_for_zero_one_weights
def prop_implication_chain_a_sieve_bilinear_intersection_axioms : Prop := decomposition_structure_exists → witt_relation_holds_for_all → scaled_phase_map_valuation_shift → exponential_pi_parameter_bounds → approximation_stability_and_error_bounds → log_q_distance_bound_main_estimates_and_descent
def prop_implication_chain_b_sieve_bilinear_intersection_axioms : Prop := decomposition_structure_exists → log_polynomial_estimate → exponential_pi_parameter_bounds → tau_J_bounds_and_integer_map
def prop_implication_chain_c_sieve_bilinear_intersection_axioms : Prop := matrix_update_approximation → scaled_phase_map_valuation_shift → basic_evaluation_property
def prop_hypothesis_chain_4 : Prop := has_representative_structure → decomposition_structure_exists → decomposition_weight_bounds_exist → all_kernels_are_good → witt_relation_holds_for_all → exponential_pi_parameter_bounds →
    approximation_stability_and_error_bounds → main_inequality_bound_sieve_bilinear_intersection_axioms
def implication_chain_b_sieve_bilinear_intersection_axioms : Prop := has_representative_structure → all_kernels_are_good → witt_relation_holds_for_all → integer_step_existence_sieve_bilinear_intersection_axioms
def prop_hypothesis_chain_5 : Prop := decomposition_structure_exists → decomposition_weight_bounds_exist → existence_of_approximation_with_degree_bound → witt_relation_holds_for_all → exponential_pi_parameter_bounds → approximation_stability_and_error_bounds → all_kernels_are_good →
    integer_step_existence_sieve_bilinear_intersection_axioms → nonempty_solution_set_sieve_bilinear_intersection_axioms
def implication_chain_d_sieve_bilinear_intersection_axioms : Prop := is_sieve → matrix_update_approximation → reduction_implies_step_structure → all_kernels_are_good → approximation_step_property_sieve_bilinear_intersection_axioms
def implication_chain_e_sieve_bilinear_intersection_axioms : Prop := is_sieve → lattice_operations_closure
def implication_chain_f_sieve_bilinear_intersection_axioms : Prop := is_sieve → decomposition_structure_exists → exponential_pi_parameter_bounds → lattice_operations_closure → finite_evaluation_and_pair_bound
def implication_chain_g_sieve_bilinear_intersection_axioms : Prop := witt_relation_holds_for_all → scaled_phase_map_valuation_shift → weight_substitution_preserves_approximation_main_estimates_and_descent → approximation_step_property_sieve_bilinear_intersection_axioms → lattice_operations_closure → witness_construction_property_sieve_bilinear_intersection_axioms
def implication_chain_h_sieve_bilinear_intersection_axioms : Prop := is_sieve → basic_evaluation_property → finite_evaluation_and_pair_bound → witness_construction_property_sieve_bilinear_intersection_axioms → evaluated_witness_bound
def implication_chain_l_sieve_bilinear_intersection_axioms : Prop := has_representative_structure → all_kernels_are_good → witt_relation_holds_for_all → evaluated_witness_bound → height_inequality_for_lattice_points → vanishing_coefficient_bound
def implication_chain_m_sieve_bilinear_intersection_axioms : Prop := wasserstein_metric_inequalities → decomposition_structure_exists → witt_relation_holds_for_all → scaled_phase_map_valuation_shift → exponential_pi_parameter_bounds → approximation_stability_and_error_bounds → pair_withbot
def implication_chain_n_sieve_bilinear_intersection_axioms : Prop := has_representative_structure → all_kernels_are_good → scaled_phase_map_valuation_shift → evaluated_witness_bound → evaluation_bound_holds
def implication_chain_o_sieve_bilinear_intersection_axioms : Prop := scaled_phase_map_valuation_shift → finite_evaluation_and_pair_bound → witness_construction_property_sieve_bilinear_intersection_axioms → evaluation_lower_bound_holds
def prop_hypothesis_chain_6 : Prop := height_log_max_one_inequalities → all_kernels_are_good → witt_relation_holds_for_all → scaled_phase_map_valuation_shift → weight_substitution_preserves_approximation_main_estimates_and_descent → sqrt_product_mu_bounds →
    main_inequality_bound_sieve_bilinear_intersection_axioms →
  approximation_step_property_sieve_bilinear_intersection_axioms → finite_evaluation_and_pair_bound → witness_construction_property_sieve_bilinear_intersection_axioms →
  bilinear_bound_holds
def hypothesis_chain_concluding_liouville : Prop := decomposition_structure_exists → witt_relation_holds_for_all → scaled_phase_map_valuation_shift → weight_substitution_preserves_approximation_main_estimates_and_descent → exponential_pi_parameter_bounds → approximation_stability_and_error_bounds → bilinear_form_bound_via_lattice_data →
    evaluated_witness_bound →
  vanishing_coefficient_bound → pair_withbot →
  Liouville
def bound_and_degree_monotonicity : Prop := is_sieve → height_log_max_one_inequalities → decomposition_structure_exists → exponential_pi_parameter_bounds → finite_evaluation_and_pair_bound → witness_construction_property_sieve_bilinear_intersection_axioms →
    reduction_map_structure
def condition_c_sieve_bilinear_intersection_axioms : Prop := bounded_coefficient_list_exists
def condition_d_as_auxiliary_vanishing : Prop := valuation_exp_bounds_2
def condition_e_heights_to_interpolation : Prop := height_log_max_one_inequalities → bounded_coefficient_list_exists → evaluation_preservation
def condition_f_frame_to_modular_transform : Prop := scaled_phase_map_valuation_shift → matrix_unit_factorization
def hypothesis_chain_concluding_factorization : Prop := bounded_coefficient_list_exists → valuation_exp_bounds_2 → matrix_unit_factorization → existence_of_approximant_main_estimates_and_descent → nonempty_solution_set_sieve_bilinear_intersection_axioms →
    evaluation_bound_holds →
  evaluation_lower_bound_holds → bilinear_bound_holds → Liouville → reduction_map_structure → evaluation_preservation →
  cubic_bound_implication
def trivial_condition : Prop := main_existence_statement_main_estimates_and_descent
def condition_h_dyadic_partition_to_configuration_bound : Prop := recursive_finset_cardinality_interval_bound → exponent_set_bound_prop
def condition_j_as_parameter_bounds : Prop := main_size_bounds_prop
def condition_i : Prop := main_size_bounds_prop → auxiliary_tuple_lattice_parameters_property
def condition_l_proposition : Prop := prime_splitting_finiteness → exponent_set_bound_prop → main_size_bounds_prop → base_property_on_exponent_set
def five_hypothesis_chain_prop : Prop := main_size_bounds_prop → auxiliary_tuple_lattice_parameters_property → base_property_on_exponent_set → base_case_from_iterated_bound → main_predicate_with_bound
def condition_m_proposition : Prop := height_log_max_one_inequalities → main_size_bounds_prop → twentieth_root_decomposition
def hypothesis_chain_concluding_size_bounds : Prop := is_sieve → height_log_max_one_inequalities → reduction_implies_step_structure → lift_basic_properties → lattice_constant_weight_bound → main_size_bounds_prop →
    auxiliary_tuple_lattice_parameters_property →
  base_property_on_exponent_set → main_predicate_with_bound →
  sieve_conclusion_properties

structure birational_geometry_bundle_main_estimates_and_descent : Prop where
  finish : implication_chain_to_sieve_bilinear_intersection_axioms_5
  implication_chain_6 : implication_chain_to_sieve_bilinear_intersection_axioms_6
  sieve_axioms_step7 : implication_chain_to_sieve_bilinear_intersection_axioms_7
  hypothesis_chain : conjecture_variant_1_statement
  sieve_axiom_implication : conjecture_variant_2_statement
  h_implication : implication_chain_to_sieve_bilinear_intersection_axioms_11
  hyp_pair_simple : hypothesis_pair_simple
  monomial_ordering_and_counting_main_result : hypothesis_single
  hyp_pair_cond : hypothesis_pair_conditional
  swapAt : hypothesis_triple_1
  hypothesis_triple : hypothesis_triple_2
  lattice_reduction_to_quasi_translation : hypothesis_pair_conditional_2_main_estimates_and_descent_3
  hypothesis_triple_3_2 : hypothesis_triple_3
  h_chain_3 : conjecture_variant_3_statement
  hypothesis_single_2_2 : hypothesis_single_2
  dioph_approx_params : conjecture_variant_4_statement
  condition_a : conjecture_variant_5_statement
  h_condition_b : conjecture_variant_6_statement
  condition_c_estimates : conjecture_variant_7
  main_estimates_descent : condition_d_main_estimates_and_descent_2
  condition_e_descent : condition_e_main_estimates_and_descent
  condition_f_2 : condition_f
  condition_g_2 : condition_g
  h_condition : conjecture_variant_8
  key_implies_structure_holds : transcendence_to_key_structure_implication
  prop_d_main_chain : prop_d_sieve_bilinear_intersection_axioms
  prop_e_bilinear : prop_e_sieve_bilinear_intersection_axioms
  prop_f_sieve_bilinear : prop_f_sieve_bilinear_intersection_axioms
  implies_approximation : prop_g_sieve_bilinear_intersection_axioms
  h_sieve_axioms : prop_h_sieve_bilinear_intersection_axioms
  prop_i_approx_dist : prop_i_sieve_bilinear_intersection_axioms
  prop_j_implies_local_approx : prop_j_sieve_bilinear_intersection_axioms
  prop_k_axiom : prop_k_sieve_bilinear_intersection_axioms
  group_action_extension : prop_l_group_action_extension
  prop_implies_approx_bound : prop_hypothesis_chain_1
  prop_n_doubling_approx : prop_n_doubling_approximation_via_group_element
  power_two_le_n : partition_extension_structure
  upperBound : prop_p_height_pair_bound
  two_t_t2_pow_t : prop_alias_subvariety_intersection_bound
  filtration_from_base : prop_alias_filtration_step_properties
  weight_compat_step : implication_a_weight_compatibility
  weight_bound_from_filtration : implication_b
  existence_from_bounds : implication_c
  nonempty_filtration : implication_d
  opaque_main_result : implication_e
  local_bound_propagation : implication_f
  implication_g_prop : prop_hypothesis_chain_2
  implication_h : implication_h_sieve_bilinear_intersection_axioms
  logarithmic_height_inequality_diophantine_approximation_main_5 : implication_i
  j_prop : implication_j
  implication_k_prop : prop_hypothesis_chain_3
  implication_l : implication_l_sieve_bilinear_intersection_axioms
  h_implication_m : implication_m_sieve_bilinear_intersection_axioms
  implication_n_prop : implication_n
  chain_a_prop : prop_implication_chain_a_sieve_bilinear_intersection_axioms
  chain_two_2 : prop_implication_chain_b_sieve_bilinear_intersection_axioms
  abc_implies_d : prop_implication_chain_c_sieve_bilinear_intersection_axioms
  implication_chain_d : prop_hypothesis_chain_4
  chain_2_field : implication_chain_b_sieve_bilinear_intersection_axioms
  implication_chain_f_main_implication_chain_2 : prop_hypothesis_chain_5
  implication_chain_g_main_implication_chain_2 : implication_chain_d_sieve_bilinear_intersection_axioms
  hypothesis_c : implication_chain_e_sieve_bilinear_intersection_axioms
  chain_2 : implication_chain_f_sieve_bilinear_intersection_axioms
  implication_chain_j : implication_chain_g_sieve_bilinear_intersection_axioms
  chain_k : implication_chain_h_sieve_bilinear_intersection_axioms
  chain_two : implication_chain_l_sieve_bilinear_intersection_axioms
  corner : implication_chain_m_sieve_bilinear_intersection_axioms
  implication_chain_n : implication_chain_n_sieve_bilinear_intersection_axioms
  chain_implication : implication_chain_o_sieve_bilinear_intersection_axioms
  congruence : prop_hypothesis_chain_6
  liouville : hypothesis_chain_concluding_liouville
  reduction : bound_and_degree_monotonicity
  simple_implication : condition_c_sieve_bilinear_intersection_axioms
  simple_implication_b : condition_d_as_auxiliary_vanishing
  triple_impl_cond : condition_e_heights_to_interpolation
  implication_hyp_b : condition_f_frame_to_modular_transform
  long_implication : hypothesis_chain_concluding_factorization
  trivial_condition_2 : trivial_condition
  simple_imp_c : condition_h_dyadic_partition_to_configuration_bound
  prop_a_implies_b_chain : condition_j_as_parameter_bounds
  condition_i_2 : condition_i
  cond_l_prop : condition_l_proposition
  h_chain_prop : five_hypothesis_chain_prop
  condition_m_prop : condition_m_proposition
  cond_n_prop : hypothesis_chain_concluding_size_bounds

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
