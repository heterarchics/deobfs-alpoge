import Proofs.transfer_structure_bundle
import Proofs.prime_fiber_counting
import Proofs.height_log_max_bounds
import Proofs.admissible_weight_sieve
import Proofs.bilinear_form_distance_bound
import Proofs.matrix_update_approximation
import Proofs.matrix_mod_factorization
import Proofs.field_update_discrepancy
import Proofs.measure_exponential_bounds
import Proofs.prop_chain_implication_2
import Proofs.approximation_prop_chain
import Proofs.height_shift_zmod_injectivity
import Proofs.matrix_sieve_amalgamation
import Proofs.approx_map_norm_preservation
import Proofs.distance_squared_bilinear
import Proofs.coprime_weight_combinations
import Proofs.midpoint_distance_bound
import Proofs.dyadic_partition_bound_2
import Proofs.padic_val_log_bound
import Proofs.auxiliary_bounds_transfer
import Proofs.lift_structure_properties
import Proofs.auxiliary_bounds_estimates
import Proofs.lattice_implication_chain
import Proofs.shift_operator_block
import Proofs.scaled_valuation_chain
import Proofs.house_height_bounds
import Proofs.monomial_indicator_counting
import Proofs.transvection_cancellation_ordering
import Proofs.unit_scaling_invariance
import Proofs.bilinear_form_swap_involutive
import Proofs.shift_operator_properties
import Proofs.parameter_bound_estimates
import Proofs.weighted_prime_selection
import Proofs.decomposition_distance_bound
import Proofs.fiber_count_diophantine
import Proofs.trivial_equality
import Proofs.lattice_volume_estimates
import Proofs.main_estimates_descent
import Proofs.kappa_lift_estimates
import Proofs.lift_monotone_estimates
import Proofs.minor_subset_linear_independence
import Proofs.subset_cardinality_bounds
import Proofs.house_bound_descent_estimates
import Proofs.coprime_weight_bounds
import Proofs.unit_determinant_dependence
import Proofs.group_independence_distance
import Proofs.prop_chain_implication_3
import Proofs.sup_norm_shift_bounds
import Proofs.transcendence_main_bounds
import Proofs.modified_weights_transform
import Proofs.scaled_phase_map_valuation
import Proofs.pullback_good_homogeneous
import Proofs.weight_pairing_monotonicity
import Proofs.exponential_pi_parameter_bounds
import Proofs.sieve_bilinear_descent
import Proofs.local_approximation_descent
import Proofs.lattice_approximation
import Proofs.group_action_approximation
import Proofs.scaling_approximation
import Proofs.weight_pairing_separation
import Proofs.iterative_extension_state
import Proofs.step_norm_height_bound
import Proofs.tower_map_compatibility
import Proofs.threshold_count_coefficient_bounds
import Proofs.weighted_lift_decomposition
import Proofs.bilinear_form_kernel_bound
import Proofs.kernel_weighted_sum_bounds
import Proofs.independence_weighted_inequality
import Proofs.diophantine_degree_bounds_2
import Proofs.truncated_sum_estimate
import Proofs.lipschitz_group_action
import Proofs.sieve_filtration_implication
import Proofs.bilinear_convexity_log_height
import Proofs.filtration_log_bound
import Proofs.power_inequality_descent
import Proofs.valuation_length_bound
import Proofs.locality_weight_compat
import Proofs.norm_sqrt_estimates
import Proofs.valuation_extension_descent
import Proofs.valuation_approx_transfer
import Proofs.implication_chain_c
import Proofs.opaque_implication_chain_10
import Proofs.trivial_instance_descent
import Proofs.approx_solution_chain
import Proofs.weighted_sum_metric_bound
import Proofs.lattice_metric_subadditivity_2
import Proofs.approximation_monotonicity
import Proofs.bounded_height_descent
import Proofs.fixed_point_decay_bound
import Proofs.main_estimates_descent_chain
import Proofs.step_zero_approximation
import Proofs.lattice_width_height
import Proofs.log_distance_descent
import Proofs.valuation_fourier_bounds
import Proofs.liouville_condition_estimates
import Proofs.list_measure_bound
import Proofs.tree_leaf_list_bounds
import Proofs.valuation_integer_bounds
import Proofs.div_inequality_bounds
import Proofs.dep_lift_dual_frame
import Proofs.eval_congruence_bridge
import Proofs.discriminant_log_bound_2
import Proofs.dyadic_partition_bound
import Proofs.rank_bound_main_estimates
import Proofs.entropy_exponential_bounds
import Proofs.analytic_descent_inequality
import Proofs.poly_inequality_bound
import Proofs.root_decomposition_bound
import Proofs.real_inequality_bounds

namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure

theorem extended_scheme_structure_instance : main_prop_structure where
  embedding_bounds_implies_sieve_2 := main_result_prop_implication
  height_submultiplicative_main := main_result_height_submultiplicative
  transfer := namespace_alias
  quad_form_bound := quadratic_form_bound_holds
  embedding_exists_alias_2 := embedding_exists_unconditionally
  approx_implies_alias := approximation_data_implies_structure_sieve_bilinear_intersection_axioms_2
  carry_property_2 := is_sieve_bilinear_intersection_axioms
  doubling_alias := prop_alias_f_holds
  prop_chain_3 := prop_chain_a_holds
  prop_chain_b_sieve := prop_chain_b_holds
  prop_chain_c_sieve := prop_chain_c_instance
  prop_chain_4 := prop_chain_d_holds
  prop_chain_e_2 := sieve_implies_representability_chain
  midpoint := bilinear_convexity_bound_alias_sieve_bilinear_intersection_axioms_3
  implication_chain_four := main_result_206
  midpoint_dist_bound := midpoint_distance_bound_alias_sieve_bilinear_intersection_axioms_3
  dyadic_partition_bound_2 := main_result_dyadic_partition_bound
  embedding_bounds_existence := opaque_condition_i_implies_existence

theorem seq_elem : valuation_subring_axioms where
  finish := sieve_quadratic_form_transfer_property
  implication_chain_6 := lift_main_result_proved
  sieve_axioms_step7 := implication_chain_main_result_main_estimates_and_descent_2
  hypothesis_chain := implication_chain_concludes
  sieve_axiom_implication := implication_chain_main_result_main_estimates_and_descent_3
  h_implication := main_implication_chain_result_main_estimates_and_descent_3
  hyp_pair_simple := main_result_implies_four_condition_conjunction
  monomial_ordering_and_counting_main_result := main_result_monomial_ordering_counting
  hyp_pair_cond := monomial_ordering_implies_sieve_sum_preservation
  swapAt := main_result_hypothesis_triple_one
  hypothesis_triple := main_result_main_estimates_and_descent_2
  lattice_reduction_to_quasi_translation := hypothesis_pair_conditional_2_main_estimates_and_descent_2
  hypothesis_triple_3_2 := hypothesis_triple_3_holds
  h_chain_3 := opaque_main_result_365
  hypothesis_single_2_2 := distance_bound_via_decomposition_holds
  dioph_approx_params := shift_by_integer_preserves_lift_result
  condition_a_2 := trivial_equality_main_estimates_and_descent
  h_condition_b := main_result_condition_b
  condition_c_estimates := main_result_main_estimates_and_descent_4
  main_estimates_descent := condition_d_holds
  condition_e_descent := main_result_proof
  condition_f_2 := main_result_condition_f
  condition_g_2 := condition_g_holds_main_estimates_and_descent_3
  prop_chain_2 := prop_implication_a_main_estimates_and_descent_2
  h_condition_4 := main_implication_result_2
  group_independence_transfer_sieve_bilinear_intersection_axioms_2 := group_independence_transfer_sieve_bilinear_intersection_axioms_2
  modular_independence_extension_sieve_bilinear_intersection_axioms_2 := modular_independence_extension_sieve_bilinear_intersection_axioms_2
  main_implies_bound := sieve_implies_combined_approximation_bound
  indep_to_dist := group_independence_to_distance_bound
  full_chain_to_iter_approx := prop_chain_implication_holds
  transcendence_bound := prop_two_hyp_implication_holds
  key_implies_structure_holds := prop_c_holds_main_implication_chain_2
  prop_d_main_chain := opaque_main_result_prop_d
  prop_e_bilinear := instance_main_estimates_and_descent_4
  prop_f_sieve_bilinear := opaque_prop_f_holds
  implies_approximation := opaque_prop_g_implication
  h_sieve_axioms := opaque_main_result
  prop_i_approx_dist := prop_i_chain_implication_holds
  prop_j_implies_local_approx := local_approximation_properties_hold_main_implication_chain_2
  prop_k_axiom := main_entry_point
  group_action_extension := group_action_extension_main_result
  prop_implies_approx_bound := prop_m_main_result
  prop_n_doubling_approx := instance_main_estimates_and_descent_5
  power_two_le_n := partition_extension_structure_holds
  upperBound := main_result_137
  two_t_t2_pow_t := main_result_158
  filtration_from_base := filtration_step_properties_holds
  weight_compat_step := second_main_result
  weight_bound_from_filtration := holds_main_estimates_and_descent_2
  existence_from_bounds := quadratic_form_bound_implies_main_existence
  nonempty_filtration := main_theorem_58
  opaque_main_result_6 := e_main_theorem
  local_bound_propagation_2 := trivial_base_case_main_estimates_and_descent_3
  implication_g_prop := opaque_implication_g_theorem
  implication_h := implication_h_result
  logarithmic_height_inequality_diophantine_approximation_main_5 := bilinear_convexity_to_log_height_implication
  j_prop := main_result_216
  implication_k_prop_2 := implication_k_holds
  implication_l := main_result_261
  h_implication_m := filtration_step_implies_weight_compatibility
  implication_n_prop := implication_n_holds_main_implication_chain_2
  chain_a_prop := opaque_implication_chain_holds
  chain_two_2 := implication_chain_b_holds_unconditionally
  abc_implies_d := prop_implication_chain_c_holds
  implication_chain_d := opaque_implication_chain_main
  chain_2_field := implication_chain_proposition_e
  implication_chain_f_main_implication_chain_2 := main_result_proposition
  implication_chain_g_main_implication_chain_2 := prop_implication_chain_g_result
  hypothesis_c := implication_chain_h_main_implication_chain_2
  chain_2 := main_result_105
  implication_chain_j := public_result_37
  chain_k := main_result_160
  chain_two := prop_implication_chain_l_main_estimates_and_descent
  corner := prop_implication_chain_m_holds
  implication_chain_n := prop_implication_chain_n_theorem
  chain_implication := instance_main_implication_chain_2
  congruence := prop_implication_chain_p_main_result
  liouville := liouville_condition_a_holds
  reduction := main_theorem_21
  simple_implication := condition_c_holds
  simple_implication_b_2 := main_result_131
  triple_impl_cond := main_result_main_implication_chain_2
  implication_hyp_b := main_result_224
  long_implication := opaque_condition_g_theorem
  trivial_condition_2 := main_result_is_trivial_condition
  simple_imp_c := dyadic_partition_bound_main
  prop_a_implies_b_chain := opaque_theorem_9
  condition_i_2 := nested_result_placeholder
  cond_l_prop := condition_l_main_result
  h_chain_prop := main_result_30
  condition_m_prop := condition_m_main
  cond_n_prop := main_result_277

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
