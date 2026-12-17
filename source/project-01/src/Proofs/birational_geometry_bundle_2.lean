import Proofs.filtration_closure_bundle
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
import Proofs.orbit_independence
import Proofs.sieve_symmetry_extension
import Proofs.sup_norm_transcendence
import Proofs.distance_squared_bilinear
import Proofs.coprime_weight_combinations
import Proofs.midpoint_distance_bound
import Proofs.dyadic_partition_bound
import Proofs.padic_val_log_bound
import Proofs.auxiliary_bounds_transfer
import Proofs.lift_structure_properties
import Proofs.auxiliary_bounds_estimates
import Proofs.lattice_implication_chain
import Proofs.shift_operator_block
import Proofs.scaled_valuation_chain
import Proofs.algebraic_number_height_estimates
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
import Proofs.finset_cardinality_bounds
import Proofs.lattice_exponential_descent
import Proofs.transcendence_main_bounds
import Proofs.modified_weights_transform
import Proofs.scaled_phase_map_identities
import Proofs.pullback_good_homogeneous
import Proofs.weight_pairing_monotonicity
import Proofs.exponential_pi_estimates
import Proofs.sieve_bilinear_descent
import Proofs.local_approximation_descent
import Proofs.weighted_sum_descent
import Proofs.group_action_approximation
import Proofs.scaling_approximation_bound
import Proofs.norm_symmetrized_doubling
import Proofs.iterative_extension_state
import Proofs.step_norm_height_bound
import Proofs.tower_map_compatibility
import Proofs.threshold_enumeration
import Proofs.polynomial_lift_decomposition
import Proofs.bilinear_form_descent
import Proofs.kernel_weighted_sum_bound
import Proofs.weighted_inequality_base
import Proofs.degree_approximation_bounds
import Proofs.iterated_poly_update
import Proofs.group_action_lipschitz
import Proofs.prime_unit_mod_pow_2
import Proofs.bilinear_convexity_log_height
import Proofs.filtration_log_bound
import Proofs.power_inequality_sqrt
import Proofs.valuation_filtration_bounds
import Proofs.locality_filtration_transfer
import Proofs.norm_sqrt_estimates
import Proofs.structural_property_chain
import Proofs.valuation_approximation_transfer_2
import Proofs.implication_chain_c
import Proofs.opaque_implication_chain_12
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
import Proofs.log_distance_bounds
import Proofs.valuation_lattice_bounds
import Proofs.liouville_condition_estimates
import Proofs.list_measure_bound
import Proofs.tree_leaf_list_bounds
import Proofs.valuation_exp_bounds
import Proofs.div_inequality_bounds
import Proofs.dep_lift_dual_frame
import Proofs.eval_congruence_bridge
import Proofs.discriminant_log_bound_3
import Proofs.parameter_bounds_descent
import Proofs.real_pow_degree_bound
import Proofs.entropy_large_primes
import Proofs.analytic_descent_inequality
import Proofs.log_discriminant_nonneg
import Proofs.root_decomposition_condition
import Proofs.sparse_approximation_inequalities

namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions

theorem full_closure_structure_instance : full_closure_structure where
  embedding_bounds_implies_sieve_2 := main_result_prop_implication
  height_submultiplicative_main := main_result_height_submultiplicative
  transfer := lift_preserves_property_d_sieve_bilinear_intersection_axioms
  quad_form_bound := quadratic_form_bound_holds
  embedding_exists_alias_2 := embedding_exists_unconditionally
  approx_implies_alias := approximation_data_implies_structure_sieve_bilinear_intersection_axioms_2
  carry_property_2 := is_sieve_bilinear_intersection_axioms
  doubling_alias := prop_alias_f_holds
  prop_chain := prop_chain_a_holds
  prop_chain_b_sieve := prop_chain_b_holds
  prop_chain_c_sieve := prop_chain_c_instance
  prop_chain_4 := prop_chain_d_holds
  prop_chain_e_2 := sieve_implies_representability_chain
  orbit_dist_bound := orbit_distance_bound_instance
  symmetry_extension_under_all_properties := sieve_to_symmetry_extension_implication
  implication_chain_24 := transcendence_to_iterative_bound
  midpoint := bilinear_convexity_bound_alias_sieve_bilinear_intersection_axioms_3
  implication_chain_four := main_result_135
  midpoint_dist_bound := midpoint_distance_bound_alias_sieve_bilinear_intersection_axioms_3
  dyadic_partition_bound_2 := main_result_dyadic_partition_bound
  embedding_bounds_existence := opaque_condition_i_implies_existence

theorem seq_elem : birational_geometry_bundle_valuation_extension_main_theorems where
  finish := main_implication_chain_result_main_estimates_and_descent_2
  implication_chain_6_2 := lift_main_result_proved
  sieve_axioms_step7 := implication_chain_main_result_main_estimates_and_descent_2
  hypothesis_chain_3 := implication_chain_concludes
  sieve_axiom_implication := implication_chain_main_result_main_estimates_and_descent_3
  h_implication := main_implication_chain_result_main_estimates_and_descent_3
  hyp_pair_simple := hypothesis_pair_simple_instance
  monomial_ordering_and_counting_main_result := main_result_monomial_ordering_counting
  hyp_pair_cond := monomial_ordering_implies_sieve_sum_preservation
  swapAt := main_result_hypothesis_triple_one
  hypothesis_triple := main_result_main_estimates_and_descent_2
  lattice_reduction_to_quasi_translation := hypothesis_pair_conditional_2_main_estimates_and_descent_2
  hypothesis_triple_3_2 := hypothesis_triple_3_holds
  h_chain_4 := opaque_main_result_365
  hypothesis_single_2_2 := distance_bound_via_decomposition_holds
  dioph_approx_params := shift_by_integer_preserves_lift_result
  condition_a_2 := trivial_equality_main_estimates_and_descent
  h_condition_b := main_result_condition_b
  condition_c_estimates := main_result_main_estimates_and_descent_4
  main_estimates_descent := condition_d_holds
  condition_e_descent := main_result_proof
  condition_f_2 := main_result_condition_f
  condition_g_2 := condition_g_holds_main_estimates_and_descent_2
  h_condition_2 := main_theorem_statement_holds_main_estimates_and_descent
  key_implies_structure_holds := prop_c_holds_main_implication_chain_2
  prop_d_main_chain := opaque_main_result_prop_d
  prop_e_bilinear := instance_main_estimates_and_descent_4
  prop_f_sieve_bilinear := opaque_prop_f_holds
  implies_approximation := opaque_prop_g_implication
  h_sieve_axioms := prop_h_holds_main_estimates_and_descent
  prop_i_approx_dist := prop_i_chain_implication_holds
  prop_j_implies_local_approx := local_approximation_properties_hold_main_implication_chain_2
  prop_k_axiom := main_entry_point
  group_action_extension := group_action_extension_main_result
  prop_implies_approx_bound := prop_m_holds_main_implication_chain_2
  prop_n_doubling_approx := prop_n_main_result
  power_two_le_n := main_theorem_main_estimates_and_descent_3
  upperBound := main_result_85
  two_t_t2_pow_t := main_result_103
  filtration_from_base := filtration_step_properties_holds
  weight_compat_step := second_main_result_placeholder_main_implication_chain_2
  weight_bound_from_filtration := instance_main_estimates_and_descent_3
  existence_from_bounds := implication_c_holds_main_implication_chain_2
  nonempty_filtration := implication_d_instance
  opaque_main_result_4 := implication_e_public
  local_bound_propagation_2 := trivial_base_case_main_estimates_and_descent_2
  implication_g_prop := implication_g_holds_unconditionally
  implication_h := implication_h_holds_main_implication_chain_2
  logarithmic_height_inequality_diophantine_approximation_main_5 := bilinear_convexity_to_log_height_implication
  j_prop := main_result_143
  implication_k_prop := implication_k_holds
  implication_l := filtration_bound_composed_instance
  h_implication_m := filtration_weight_approximation_implication
  implication_n_prop := implication_n_holds_main_implication_chain_2
  chain_a_prop := structural_property_holds
  chain_two_2 := implication_chain_b_holds_unconditionally
  abc_implies_d := prop_implication_chain_c_holds
  implication_chain_d := opaque_implication_chain_main
  chain_2_field := implication_chain_proposition_e
  implication_chain_f_main_implication_chain_2 := main_result_proposition
  implication_chain_g_main_implication_chain_2 := prop_implication_chain_g_result
  hypothesis_c := implication_chain_h_main_implication_chain_2
  chain_2 := main_result_68
  implication_chain_j := public_result_37
  chain_k := main_result_107
  chain_two := prop_implication_chain_l_main_estimates_and_descent
  corner := prop_implication_chain_m_holds
  implication_chain_n := prop_implication_chain_n_theorem
  chain_implication := main_result_100
  congruence := graded_module_main_result_instance
  liouville := liouville_condition_a_holds
  reduction := main_theorem_22
  simple_implication := condition_c_holds
  simple_implication_b := main_result_82
  triple_impl_cond := main_result_main_implication_chain_2
  implication_hyp_b := main_result_149
  long_implication := opaque_condition_g_theorem
  trivial_condition_2 := trivial_condition_holds
  simple_imp_c := condition_h_dyadic_partition_bound
  prop_a_implies_b_chain := condition_j_equivalence_main_implication_chain_2
  condition_i_2 := condition_i_implication
  cond_l_prop := condition_l_main_result
  h_chain_prop := opaque_condition_j_holds
  condition_m_prop := main_condition_m_holds
  cond_n_prop := eight_hypotheses_imply_opaque_conclusion

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
