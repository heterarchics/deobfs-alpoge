import Proofs.approximation_step_property
import Proofs.approximation_framework
import Proofs.valuation_approximation_3
import Proofs.exponential_sum_approximation
import Proofs.solution_transfer_bound
import Proofs.rational_projection_conjunction
import Proofs.orbit_displacement_reduction
import Proofs.bilinear_form_invariance
import Proofs.bound_growth_evaluation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.compatible_shift_sequences
open bounded_height_framework.G (partition_block dimension_parameters)

structure bundled_ten_property_structure : Prop where
  var : all_axioms_conjunction_approximation_framework
  construct_triple_from_structure : all_hypotheses_conjunction_approximation_framework
  rep : homogeneous_eval_membership_relation.master_conjunction_of_all_properties_sieve_approximation_implications
  combined_approximation_property_holds : homogeneous_eval_membership_relation.combined_approximation_property_sieve_approximation_implications
  fib : implication_chain_framework.prop_reduced_hypothesis_set
  main_result_e : implication_chain_framework.prop_alias_polynomial_growth
  steps : polynomial_conditions_structure.main_conjunction_prop_rational_projection_lattice_bounds
  lift_to_QD : ultraproduct_transfer_framework.all_approximation_properties_conjunction_axioms_hypotheses_approximation_properties
  exact : compatible_shift_sequences.main_conjunction_structure
  feasible_set_def : local_field_graph_evaluation.up_set_bounded_and_closed

def bounded_set_cardinality_property : Prop := ∀ (n b C Q : ℕ) (c₀ J t : ℝ), growth_param_conditions n b C c₀ J t → 100 ≤ Q → n ≤ Q → (Q : ℝ) ^ 200 ≤ t →
  (∀ z ∈ size_set_main_implication_chain_2 J t Q, t ^ 2 ≤ z ∧ z ≤ 2 * J) ∧ 100 * (n : ℝ) * (size_set_main_implication_chain_2 J t Q).card ≤ t ^ 3
def growth_bound_property_main_implication_chain_2 : Prop := ∀ (n m : ℕ) (J : ℝ), n ≤ m → (tower_double_exp_approximation_framework m : ℝ) ≤ J →
  (SubmoduleExpression 2000 n : ℝ) ≤ J ∧ ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 ≤ Real.log J ∧ (100 * m ^ 3) ^ 12 ≤ tower_double_exp_approximation_framework m

def prop_a_implies_b_main_implication_chain_2 : Prop := bundled_ten_property_structure → parameter_constraints_main_implication_chain_2
def prop_a_implies_b_c : Prop := bundled_ten_property_structure → parameter_constraints_main_implication_chain_2 → conclusion_first_component
def prop_a_implies_b_c_d : Prop := bundled_ten_property_structure → parameter_constraints_main_implication_chain_2 → conclusion_first_component → conclusion_second_component
def prop_a_implies_b_c_e : Prop := bundled_ten_property_structure → parameter_constraints_main_implication_chain_2 → conclusion_first_component → conclusion_third_component
def prop_a_implies_b_c_f_main_implication_chain_2_3 : Prop := bundled_ten_property_structure → parameter_constraints_main_implication_chain_2 → conclusion_first_component → conclusion_fourth_component
def prop_c_main_implication_chain_2 : Prop := bundled_ten_property_structure → key_implies_structure
def prop_d_main_implication_chain_2 : Prop := bundled_ten_property_structure → key_implies_structure → extended_key_implies_structure
def prop_a_implies_approximation_with_transfer : Prop := bundled_ten_property_structure → existence_of_approximation_with_transfer
def prop_i_implies_approximation_distance_bounds : Prop := bundled_ten_property_structure → key_implies_structure → approximation_distance_bounds
def prop_a_implies_transfer_map_top_bot : Prop := bundled_ten_property_structure → existence_of_transfer_map_for_top_bot
def prop_a_implies_approximation_invariance : Prop := bundled_ten_property_structure → approximation_invariance_under_transform
def prop_g_implies_family_approximation_invariance : Prop := bundled_ten_property_structure → approximation_invariance_under_transform → approximation_invariance_under_family_transform
def prop_j_implies_local_approximation_properties : Prop := bundled_ten_property_structure → local_approximation_properties
def prop_m_implies_standard_approximation_step_bound : Prop := bundled_ten_property_structure → extended_key_implies_structure → existence_of_approximation_with_transfer → approximation_distance_bounds → standard_approximation_step_bound
def prop_p_power_of_two_bounds : Prop := bundled_ten_property_structure → tower_evaluation_approximation_condition
def subvariety_bound_from_base_hypothesis : Prop := bundled_ten_property_structure → subvariety_intersection_bound
def filtration_step_from_base_hypothesis : Prop := bundled_ten_property_structure → dependency_implies_structure
def weight_compat_from_filtration_step : Prop := bundled_ten_property_structure → dependency_implies_structure → log_polynomial_estimate
def weight_bound_from_filtration_step : Prop := bundled_ten_property_structure → dependency_implies_structure → implies_weight_bound_properties_main_implication_chain_2
def main_existence_from_weight_bounds : Prop := bundled_ten_property_structure → dependency_implies_structure → implies_weight_bound_properties_main_implication_chain_2 → main_existence_of_approximation_main_implication_chain_2
def nonempty_filtration_from_degree_bound : Prop := bundled_ten_property_structure → dependency_implies_structure → extended_key_implies_structure → implies_nonempty_filtration_data_main_implication_chain_2
def good_prime_from_sieve_and_approximation : Prop := bundled_ten_property_structure → dependency_implies_structure → key_implies_structure → standard_approximation_step_bound → degree_approximation_bounds
def local_bound_propagation_from_approximation : Prop := bundled_ten_property_structure → dependency_implies_structure → local_approximation_properties → iterated_update_truncated_sums
def implication_g_prop : Prop := bundled_ten_property_structure → dependency_implies_structure → implies_weight_bound_properties_main_implication_chain_2 → extended_key_implies_structure → existence_of_approximation_with_transfer → approximation_distance_bounds → local_approximation_properties → iterated_update_truncated_sums → lipschitz_group_action_bound
def implication_h_prop : Prop := bundled_ten_property_structure → dependency_implies_structure → log_polynomial_estimate → existence_of_approximation_with_transfer → prime_unit_zmod_and_sigma_equiv
def implication_j_prop : Prop := bundled_ten_property_structure → lipschitz_group_action_bound → log_linear_quadratic_bound
def implication_k_prop : Prop := bundled_ten_property_structure → key_implies_structure → lipschitz_group_action_bound → prime_unit_zmod_and_sigma_equiv → log_linear_quadratic_bound → sqrt_two_power_inequality
def implication_l_prop : Prop := bundled_ten_property_structure → dependency_implies_structure → implies_weight_bound_properties_main_implication_chain_2 → main_existence_of_approximation_main_implication_chain_2 → extended_key_implies_structure → existence_of_approximation_with_transfer → approximation_distance_bounds → filtration_composed_map_bound
def implication_m_prop : Prop := bundled_ten_property_structure → dependency_implies_structure → log_polynomial_estimate → existence_of_transfer_map_for_top_bot → lipschitz_group_action_bound → filtration_scaled_parameter_bound
def implication_n_prop : Prop := bundled_ten_property_structure → dependency_implies_structure → implies_weight_bound_properties_main_implication_chain_2 → extended_key_implies_structure → existence_of_approximation_with_transfer → approximation_distance_bounds → filtration_weighted_bound_main_implication_chain_2
def implication_chain_a_prop : Prop := bundled_ten_property_structure → dependency_implies_structure → extended_key_implies_structure → existence_of_approximation_with_transfer → approximation_distance_bounds → approximation_invariance_under_transform → filtration_distance_bound_main_implication_chain_2
def implication_chain_a_main_implication_chain_2 : Prop := bundled_ten_property_structure → dependency_implies_structure → log_polynomial_estimate → existence_of_transfer_map_for_top_bot → filtration_multiplicative_existence_main_implication_chain_2
def implication_single_hypothesis_a : Prop := bundled_ten_property_structure → localization_shift_property
def implication_single_hypothesis_b : Prop := bundled_ten_property_structure → existence_of_Z
def prop_a_b_c_implies_d : Prop := bundled_ten_property_structure → existence_of_Z → admissibility_closure_property
def implication_chain_d_main_implication_chain_2 : Prop := bundled_ten_property_structure → dependency_implies_structure → implies_weight_bound_properties_main_implication_chain_2 → key_implies_structure → extended_key_implies_structure → existence_of_approximation_with_transfer → approximation_distance_bounds → scaled_bound_inequality_main_implication_chain_2
def implication_chain_e_main_implication_chain_2 : Prop := bundled_ten_property_structure → key_implies_structure → extended_key_implies_structure → integer_step_existence_main_implication_chain_2
def implication_chain_f_main_implication_chain_2 : Prop := bundled_ten_property_structure → dependency_implies_structure → implies_weight_bound_properties_main_implication_chain_2 → extended_key_implies_structure → existence_of_approximation_with_transfer → approximation_distance_bounds → key_implies_structure → integer_step_existence_main_implication_chain_2 → standard_nonempty_property
def implication_chain_g_main_implication_chain_2 : Prop := bundled_ten_property_structure → implies_weight_bound_properties_main_implication_chain_2 → key_implies_structure → existence_of_Z → approximation_step_property_main_implication_chain_2
def implication_single_hypothesis_c : Prop := bundled_ten_property_structure → condition_approx_monotone_and_union
def implication_chain_i_main_implication_chain_2 : Prop := bundled_ten_property_structure → dependency_implies_structure → existence_of_approximation_with_transfer → condition_approx_monotone_and_union → polynomial_approximation_monotonicity
def implication_chain_j_main_implication_chain_2 : Prop := bundled_ten_property_structure → extended_key_implies_structure → approximation_invariance_under_family_transform → approximation_step_property_main_implication_chain_2 → condition_approx_monotone_and_union → condition_step_and_val_approximation
def implication_chain_k_main_implication_chain_2 : Prop := bundled_ten_property_structure → admissibility_closure_property → polynomial_approximation_monotonicity → condition_step_and_val_approximation → fixed_point_invariance_and_decay_bound
def implication_chain_l_main_implication_chain_2 : Prop := bundled_ten_property_structure → key_implies_structure → extended_key_implies_structure → fixed_point_invariance_and_decay_bound → tower_evaluation_approximation_condition → condition_vanishing_derivative_bound
def implication_chain_m_main_implication_chain_2 : Prop := bundled_ten_property_structure → dependency_implies_structure → extended_key_implies_structure → existence_of_approximation_with_transfer → approximation_distance_bounds → pair_withbot
def implication_chain_n_main_implication_chain_2 : Prop := bundled_ten_property_structure → key_implies_structure → localization_shift_property → fixed_point_invariance_and_decay_bound → lattice_width_height_bounds
def implication_chain_o_main_implication_chain_2 : Prop := bundled_ten_property_structure → polynomial_approximation_monotonicity → condition_step_and_val_approximation → condition_lower_bound_holds
def implication_chain_p_main_implication_chain_2 : Prop := bundled_ten_property_structure → dependency_implies_structure → implies_weight_bound_properties_main_implication_chain_2 → key_implies_structure → extended_key_implies_structure → approximation_invariance_under_family_transform → scaled_bound_inequality_main_implication_chain_2 → approximation_step_property_main_implication_chain_2 → polynomial_approximation_monotonicity → condition_step_and_val_approximation → effective_torsion_bounds
def liouville_implication_chain : Prop := bundled_ten_property_structure → dependency_implies_structure → extended_key_implies_structure → approximation_invariance_under_family_transform → existence_of_approximation_with_transfer → approximation_distance_bounds → subvariety_intersection_bound → fixed_point_invariance_and_decay_bound → condition_vanishing_derivative_bound → pair_withbot → Liouville
def reduction_implication_chain : Prop := bundled_ten_property_structure → dependency_implies_structure → existence_of_approximation_with_transfer → polynomial_approximation_monotonicity → condition_step_and_val_approximation → reduction_map_structure
def simple_implication_a : Prop := bundled_ten_property_structure → kernel_bound_property
def simple_implication_b : Prop := bundled_ten_property_structure → valuation_exp_bounds_2
def triple_implication_condition : Prop := bundled_ten_property_structure → kernel_bound_property → valuation_exp_bounds_2 → division_bounds_and_coefficient_mapping
def long_implication_condition : Prop := bundled_ten_property_structure → kernel_bound_property → valuation_exp_bounds_2 → existence_of_Z → filtration_lattice_element_existence_main_implication_chain_2 → standard_nonempty_property → lattice_width_height_bounds → condition_lower_bound_holds → effective_torsion_bounds → Liouville → reduction_map_structure → division_bounds_and_coefficient_mapping → main_standard_kernel_claim
def simple_implication_c : Prop := bundled_ten_property_structure → bounded_set_cardinality_property
def simple_implication_d : Prop := bundled_ten_property_structure → growth_bound_property_main_implication_chain_2

structure conjunction_bundle_main_implication_framework : Prop where
  prop_a_implies_b_chain : prop_a_implies_b_main_implication_chain_2
  prop_a_implies_bc : prop_a_implies_b_c
  h_impl_chain_2 : prop_a_implies_b_c_d
  prop_a_implies_b_c_e_2 : prop_a_implies_b_c_e
  prop_a_implies_b_c_f_chain_2_3 : prop_a_implies_b_c_f_main_implication_chain_2_3
  key_implies_structure_holds : prop_c_main_implication_chain_2
  prop_d_main_chain : prop_d_main_implication_chain_2
  prop_a_implies_approximation : prop_a_implies_approximation_with_transfer
  prop_i_approx_dist : prop_i_implies_approximation_distance_bounds
  prop_a_transfer_map : prop_a_implies_transfer_map_top_bot
  prop_a_implies_approximation_invariance_2 : prop_a_implies_approximation_invariance
  implies_approximation : prop_g_implies_family_approximation_invariance
  prop_j_implies_local_approx : prop_j_implies_local_approximation_properties
  prop_implies_approx_bound : prop_m_implies_standard_approximation_step_bound
  upperBound : prop_p_power_of_two_bounds
  two_t_t2_pow_t : subvariety_bound_from_base_hypothesis
  filtration_from_base : filtration_step_from_base_hypothesis
  weight_compat_step : weight_compat_from_filtration_step
  weight_bound_from_filtration : weight_bound_from_filtration_step
  existence_from_bounds : main_existence_from_weight_bounds
  nonempty_filtration : nonempty_filtration_from_degree_bound
  opaque_main_result_4 : good_prime_from_sieve_and_approximation
  local_bound_propagation : local_bound_propagation_from_approximation
  implication_g_prop_2 : implication_g_prop
  implication_h : implication_h_prop
  j_prop : implication_j_prop
  implication_k_prop_2 : implication_k_prop
  implication_l : implication_l_prop
  h_implication_m : implication_m_prop
  implication_n_prop_2 : implication_n_prop
  chain_a_prop : implication_chain_a_prop
  chain_two_2 : implication_chain_a_main_implication_chain_2
  hypothesis_a : implication_single_hypothesis_a
  implication_hyp_b : implication_single_hypothesis_b
  abc_implies_d : prop_a_b_c_implies_d
  implication_chain_d : implication_chain_d_main_implication_chain_2
  chain_2_field : implication_chain_e_main_implication_chain_2
  implication_chain_f_main_implication_chain_2_2 : implication_chain_f_main_implication_chain_2
  implication_chain_g_main_implication_chain_2_2 : implication_chain_g_main_implication_chain_2
  hypothesis_c : implication_single_hypothesis_c
  chain_2 : implication_chain_i_main_implication_chain_2
  implication_chain_j : implication_chain_j_main_implication_chain_2
  chain_k : implication_chain_k_main_implication_chain_2
  chain_two : implication_chain_l_main_implication_chain_2
  corner : implication_chain_m_main_implication_chain_2
  implication_chain_n : implication_chain_n_main_implication_chain_2
  chain_implication : implication_chain_o_main_implication_chain_2
  congruence : implication_chain_p_main_implication_chain_2
  liouville : liouville_implication_chain
  reduction : reduction_implication_chain
  simple_implication : simple_implication_a
  simple_implication_b_2 : simple_implication_b
  triple_impl_cond : triple_implication_condition
  long_implication : long_implication_condition
  simple_imp_c : simple_implication_c
  opaque_growth_bound_property : simple_implication_d

end bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
