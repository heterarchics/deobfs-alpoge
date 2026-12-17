import Proofs.adelic_decomposition_main
import Proofs.prime_fiber_counting
import Proofs.sieve_embedding_height_aliases
import Proofs.matrix_row_update
import Proofs.field_update_discrepancy
import Proofs.approx_map_sieve
import Proofs.bilinear_convexity_bound
import Proofs.lift_parameter_bounds
import Proofs.auxiliary_bounds_estimates
import Proofs.lattice_scaling_property
import Proofs.shift_operator_bounds
import Proofs.transvection_cancellation
import Proofs.unit_scaling_matrix_preservation
import Proofs.bilinear_form_swap_involutive
import Proofs.parameter_bound_estimates
import Proofs.lattice_scaling_bounds
import Proofs.diophantine_fiber_bound
import Proofs.lattice_volume_bounds
import Proofs.descent_main_estimates
import Proofs.kappa_bounds_and_lifts
import Proofs.diophantine_approximation_2
import Proofs.minor_subset_linear_independence
import Proofs.finset_cardinality_bounds
import Proofs.lattice_exponential_descent
import Proofs.modified_weights_transform
import Proofs.lattice_descent_estimates
import Proofs.iterative_extension_state
import Proofs.threshold_count_encoding
import Proofs.bilinear_form_sieve_bound
import Proofs.kernel_weighted_sum_bounds
import Proofs.main_approximation_bound
import Proofs.bilinear_height_inequality
import Proofs.filtration_bound_locality
import Proofs.valuation_approximation_transfer
import Proofs.weighted_height_descent
import Proofs.approximation_monotonicity
import Proofs.fixed_point_decay_bound
import Proofs.main_estimates_descent_chain
import Proofs.log_distance_descent_bounds
import Proofs.valuation_lattice_bounds
import Proofs.liouville_condition_estimates
import Proofs.list_measure_bound
import Proofs.tree_leaf_list_bounds
import Proofs.div_inequality_bounds
import Proofs.eval_congruence_bridge
import Proofs.log_power_bounds
import Proofs.discriminant_growth_bounds
import Proofs.entropy_large_primes
import Proofs.root_decomposition_condition
import Proofs.sparse_approximation_inequalities

namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

theorem full_closure_structure_instance_construction : full_closure_structure_bundle where
  embedding_bounds_implies_sieve_2 := main_result_prop_implication
  height_submultiplicative_main := main_result_height_submultiplicative
  transfer := lift_preserves_property_d_sieve_bilinear_intersection_axioms
  quad_form_bound := quadratic_form_bound_holds
  embedding_exists_alias_2 := root_prop_alias_c_result
  approx_implies_alias := approximation_data_implies_structure_sieve_bilinear_intersection_axioms_2
  carry_property := is_sieve_bilinear_intersection_axioms
  doubling_alias := prop_alias_f_holds
  prop_chain := prop_chain_a_holds
  prop_chain_b_sieve := prop_chain_b_holds
  prop_chain_c_sieve := prop_chain_c_instance
  prop_chain_2 := prop_chain_d_result_sieve_bilinear_intersection_axioms
  prop_chain_e_2 := sieve_implies_representability_chain
  orbit_dist_bound := orbit_distance_bound_alias_sieve_bilinear_intersection_axioms_3
  symmetric_set_action_bound_from_four_hypotheses := sieve_to_symmetry_extension_implication
  implication_chain_2 := transcendence_to_iterative_bound
  midpoint := bilinear_convexity_bound_alias_holds
  implication_chain_four := main_result_33
  midpoint_dist_bound := main_result_module_3
  dyadic_partition_bound := main_result_dyadic_partition_bound
  embedding_bounds_existence := opaque_condition_i_implies_existence

theorem seq_elem : birational_geometry_bundle_main_estimates_and_descent where
  finish := main_implication_chain_result_main_estimates_and_descent_2
  implication_chain_6 := lift_main_result_proved
  sieve_axioms_step7 := implication_chain_main_result_main_estimates_and_descent_2
  hypothesis_chain := main_result_conjecture_variant
  sieve_axiom_implication := implication_chain_main_result_main_estimates_and_descent_3
  h_implication := main_implication_chain_result_main_estimates_and_descent_3
  hyp_pair_simple := hypothesis_pair_simple_instance
  monomial_ordering_and_counting_main_result := main_result_monomial_ordering_counting
  hyp_pair_cond := monomial_ordering_implies_sieve_sum_preservation
  swapAt := main_result_hypothesis_triple_one
  hypothesis_triple := main_result_main_estimates_and_descent_2
  lattice_reduction_to_quasi_translation := hypothesis_pair_conditional_2_main_estimates_and_descent_2
  hypothesis_triple_3_2 := hypothesis_triple_3_holds
  h_chain_3 := conjecture_variant_3_instance
  hypothesis_single_2_2 := distance_bound_via_decomposition_main_estimates_and_descent_3
  dioph_approx_params := main_result_assembly_main_estimates_and_descent
  condition_a := conjecture_variant_5_holds
  h_condition_b := main_result_condition_b
  condition_c_estimates := main_result_main_estimates_and_descent_4
  main_estimates_descent := condition_d_holds
  condition_e_descent := main_result_proof
  condition_f_2 := main_result_condition_f
  condition_g_2 := condition_g_holds_main_estimates_and_descent_2
  h_condition := main_theorem_statement_holds_main_estimates_and_descent
  key_implies_structure_holds := main_theorem_main_estimates_and_descent_2
  prop_d_main_chain := main_result_prop_d_main_estimates_and_descent
  prop_e_bilinear := instance_main_estimates_and_descent_4
  prop_f_sieve_bilinear := opaque_prop_f_holds
  implies_approximation := opaque_proposition_implication_main_estimates_and_descent
  h_sieve_axioms := prop_h_holds_main_estimates_and_descent
  prop_i_approx_dist := theorem_main_estimates_and_descent
  prop_j_implies_local_approx := alias_main_estimates_and_descent_3
  prop_k_axiom := main_entry_point
  group_action_extension := group_action_extension_main_result
  prop_implies_approx_bound := prop_m_standard_approximation_step_bound_main_estimates_and_descent
  prop_n_doubling_approx := prop_n_main_result
  power_two_le_n := main_theorem_main_estimates_and_descent_3
  upperBound := height_pair_bound_prop
  two_t_t2_pow_t := subvariety_intersection_bound_prop
  filtration_from_base := filtration_step_properties_alias_holds
  weight_compat_step := implies_filtration_step_properties_implies_weight_compatibility_properties
  weight_bound_from_filtration := instance_main_estimates_and_descent_3
  existence_from_bounds := main_existence_from_quadratic_form_bound
  nonempty_filtration := E_instance_main_result
  opaque_main_result := implication_e_holds_main_estimates_and_descent
  local_bound_propagation := trivial_base_case_main_estimates_and_descent_2
  implication_g_prop := auxiliary_group_action_distance_bound
  implication_h := implication_h_holds_main_estimates_and_descent
  logarithmic_height_inequality_diophantine_approximation_main_5 := implies_logarithmic_height_inequality
  j_prop := main_result_via_implication_j
  implication_k_prop := implication_k_opaque
  implication_l := filtration_bound_composed_instance
  h_implication_m := filtration_weight_approximation_implication
  implication_n_prop := implication_n_holds_main_estimates_and_descent_2
  chain_a_prop := structural_property_holds
  chain_two_2 := prop_implication_chain_b_holds_main_estimates_and_descent
  abc_implies_d := prop_implication_chain_c_holds
  implication_chain_d := opaque_implication_chain_main
  chain_2_field := trivial_instance_main_estimates_and_descent
  implication_chain_f_main_implication_chain_2 := main_result_proposition
  implication_chain_g_main_implication_chain_2 := prop_implication_chain_g_result
  hypothesis_c := trivial_proposition_instance_main_estimates_and_descent
  chain_2 := main_implication_chain_holds_main_estimates_and_descent
  implication_chain_j := five_hypothesis_implication_chain_main
  chain_k := main_result_22
  chain_two := prop_implication_chain_l_main_estimates_and_descent
  corner := prop_implication_chain_m_holds
  implication_chain_n := prop_implication_chain_n_theorem
  chain_implication := main_result_21
  congruence := graded_module_main_result_instance
  liouville := liouville_condition_a_main_estimates_and_descent_2
  reduction := main_theorem_holds_2
  simple_implication := condition_c_holds
  simple_implication_b := alias_main_estimates_and_descent_2
  triple_impl_cond := main_result_main_estimates_and_descent_3
  implication_hyp_b := main_result_36
  long_implication := opaque_theorem_implies_condition_g
  trivial_condition_2 := trivial_condition_holds
  simple_imp_c := main_result_condition_h_holds
  prop_a_implies_b_chain := condition_j_equivalence_main_estimates_and_descent
  condition_i_2 := condition_i_implication
  cond_l_prop := condition_l_main_result
  h_chain_prop := opaque_condition_j_holds
  condition_m_prop := main_condition_m_holds
  cond_n_prop := eight_hypotheses_imply_opaque_conclusion

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
