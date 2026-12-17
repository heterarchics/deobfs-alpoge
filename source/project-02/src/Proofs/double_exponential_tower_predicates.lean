import Proofs.filtration_step_bounds
import Proofs.trivial_opaque_instance
import Proofs.bounded_presentation_base
import Proofs.tenth_root_bound
import Proofs.power_inequalities
import Proofs.weighted_sum_kernel_bounds
import Proofs.main_implication
import Proofs.exponential_bound_chain
import Proofs.degree_step_bounds
import Proofs.weighted_sum_base_case
import Proofs.good_family_kernel_transfer
import Proofs.prop_chain_implication
import Proofs.partition_error_transfer
import Proofs.feasibility_invariance
import Proofs.graph_partition_weight
import Proofs.local_approximation_loc
import Proofs.scaling_lipschitz_bounds
import Proofs.step_norm_height_bound_2
import Proofs.action_embedding_commute
import Proofs.threshold_enumeration_bounds
import Proofs.valuation_decomposition_identity
import Proofs.kernel_quadratic_bound
import Proofs.weight_kernel_decomposition
import Proofs.weighted_sum_implication
import Proofs.convex_body_sieve_approximation
import Proofs.recursive_linear_combination_update
import Proofs.scaling_lipschitz_bound
import Proofs.unit_mod_prime_pow
import Proofs.log_linear_quadratic_bound
import Proofs.log_pow_bound_chain
import Proofs.diophantine_approximation_main
import Proofs.pointwise_evaluation_commute
import Proofs.norm_quadratic_implication
import Proofs.embedding_implication_chain
import Proofs.coefficient_measure_bounds
import Proofs.conjugation_action_shift
import Proofs.triangular_endomorphism_surjective
import Proofs.prime_unit_mod_pow
import Proofs.implication_chain_d_result
import Proofs.opaque_prop_chain_3
import Proofs.main_bound_implication_chain
import Proofs.equidistribution_transfer
import Proofs.lattice_metric_subadditivity
import Proofs.approximation_param_transfer
import Proofs.lattice_proximity_existence
import Proofs.fixed_point_implication_chain
import Proofs.lattice_norm_polynomial_bound
import Proofs.approximation_step_bounds
import Proofs.weight_unit_bound
import Proofs.voad_tower_bound_chain
import Proofs.elementary_op_reduction
import Proofs.liouville_condition_bounds
import Proofs.ideal_power_containment
import Proofs.list_length_condition_c
import Proofs.free_lattice_evaluation
import Proofs.div_epsilon_bounds
import Proofs.diophantine_exp_bound
import Proofs.power_bound_helpers
import Proofs.cubic_exponential_growth

namespace bounded_height_framework.E.scale_params

theorem seq_elem : valuation_subring_axioms where
  prop_a_implies_b_chain := opaque_theorem_9
  prop_a_implies_bc := opaque_theorem_prop_a_implies_b_c
  h_impl_chain_2 := main_result_module_3
  prop_a_implies_b_c_e_2 := main_prop_implication_chain
  prop_a_implies_b_c_f_chain_2_3 := prop_a_implies_b_c_f_main_implication_chain_2_2
  key_implies_structure_holds := prop_c_holds_main_implication_chain_2
  prop_d_main_chain := opaque_main_result_prop_d
  prop_a_implies_approximation := prop_a_implies_i_assembly
  prop_i_approx_dist := prop_i_chain_implication_holds
  prop_a_transfer_map := opaque_proposition_transfer
  prop_a_implies_approximation_invariance_2 := structure_implies_approximation_invariance
  implies_approximation := opaque_prop_g_implication
  prop_j_implies_local_approx := local_approximation_properties_hold_main_implication_chain_2
  prop_implies_approx_bound := prop_m_main_result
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
  j_prop := main_result_216
  implication_k_prop_2 := implication_k_holds
  implication_l := main_result_261
  h_implication_m := filtration_step_implies_weight_compatibility
  implication_n_prop := implication_n_holds_main_implication_chain_2
  chain_a_prop := opaque_implication_chain_holds
  chain_two_2 := implication_chain_b_holds_unconditionally
  hypothesis_a := prop_a_implies_localization_shift_property
  implication_hyp_b := main_result_224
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
  long_implication := opaque_condition_g_theorem
  simple_imp_c := dyadic_partition_bound_main
  opaque_growth_bound_property := opaque_simple_implication_d

theorem theorem_a_holds_for_double_exponential_tower : local_field_graph_evaluation.bound_growth_property tower_double_exp_approximation_framework := model_dependent_conclusion_from_hypotheses G.base_case_theorem_holds trivial_opaque_structure_instance seq_elem

theorem theorem_b_holds_for_double_exponential_tower : function_satisfies_prime_property tower_double_exp_approximation_framework := local_field_graph_evaluation.existence_of_bound_main tower_double_exp_approximation_framework theorem_a_holds_for_double_exponential_tower

end bounded_height_framework.E.scale_params
