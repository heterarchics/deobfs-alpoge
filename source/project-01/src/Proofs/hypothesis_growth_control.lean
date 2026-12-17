import Proofs.implication_chain_framework

namespace bounded_height_framework_2.E.implication_chain_framework
open bounded_height_framework_2.E.homogeneous_eval_membership_relation

theorem fourteen_hypotheses_imply_full_hypothesis_set (hV : all_axioms_conjunction_approximation_framework) (hW : all_hypotheses_conjunction_approximation_framework) (hR : master_conjunction_of_all_properties_sieve_approximation_implications)
    (h_theorem_impl_a : theorem_implication_a)
    (theorem_impl_b : theorem_implication_b)
    (h_chain_2 : theorem_implication_c_implication_chain_framework)
    (h_implication_chain_7 : theorem_implication_d_implication_chain_framework)
    (h_impl_chain : prop_implication_chain_a_implication_chain_framework)
    (h_implication_chain_3 : prop_implication_chain_b_implication_chain_framework)
    (h_prop_chain_2 : prop_implication_chain_c_implication_chain_framework)
    (h_implication_chain : prop_implication_chain_d_implication_chain_framework)
    (h_implication_4 : prop_implication_chain_e_implication_chain_framework)
    (h_prop_chain_3 : prop_implication_chain_f_implication_chain_framework)
    (h_chain_variant : implication_chain_variant_1) :
    prop_full_hypothesis_set := by
  have h_pi_prime_bound : nonempty_solution_with_pi_prime_bound := h_theorem_impl_a hV hW hR
  have h_dep_set_measure_bound : dependent_set_measure_bound := theorem_impl_b hV hW hR
  have nonempty_solution_with_pi_bound_solution_existence_and_fibration : nonempty_solution_with_pi_bound_implication_chain_framework := h_chain_2 hV hW hR
  have solution_element_property_solution_existence_and_fibration : solution_element_property_implication_chain_framework := h_implication_chain_7 hV hW hR
  have difference_bound_for_m_invariant : prop_difference_bound := h_impl_chain hV hW hR
  have solution_element_property_implies_height_degree_control : implication_chains_a_b := h_implication_chain_3 hV hW hR solution_element_property_solution_existence_and_fibration
  have solution_element_image_constant_weight : prop_image_constant_weight := h_prop_chain_2 hV hW hR solution_element_property_solution_existence_and_fibration
  have from_hypotheses_scaled_distance_bounds : scaled_distance_bounds := h_implication_chain hV hW hR solution_element_property_solution_existence_and_fibration solution_element_property_implies_height_degree_control solution_element_image_constant_weight
  have trivial_property_instance_update_preservation_bounds : prop_pmt_transfer_estimate := h_implication_4 hV hW hR
  have filtration_from_basis : degree_weight_identities := h_prop_chain_3 hV hW hR solution_element_property_solution_existence_and_fibration solution_element_property_implies_height_degree_control
  have approx_bounds_zmod : prop_main_transfer_estimate := h_chain_variant hV hW hR solution_element_property_solution_existence_and_fibration solution_element_property_implies_height_degree_control solution_element_image_constant_weight difference_bound_for_m_invariant trivial_property_instance_update_preservation_bounds filtration_from_basis
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

theorem full_hypothesis_set_implies_polynomial_growth_control (hV : all_axioms_conjunction_approximation_framework) (hW : all_hypotheses_conjunction_approximation_framework) (hR : master_conjunction_of_all_properties_sieve_approximation_implications) (hF : prop_full_hypothesis_set) (h_implication_2 : implication_chain_h_implication_chain_framework) : prop_alias_polynomial_growth :=
  h_implication_2 hV hW hR hF

theorem derive_alternative_conclusion_from_full_hypotheses (hV : all_axioms_conjunction_approximation_framework) (hW : all_hypotheses_conjunction_approximation_framework) (hR : master_conjunction_of_all_properties_sieve_approximation_implications)
    (h_chain_2 : theorem_implication_c_implication_chain_framework)
    (h_implication_chain_7 : theorem_implication_d_implication_chain_framework)
    (h_impl_chain : prop_implication_chain_a_implication_chain_framework)
    (h_implication_chain_3 : prop_implication_chain_b_implication_chain_framework)
    (h_prop_chain_2 : prop_implication_chain_c_implication_chain_framework)
    (h_implication_chain : prop_implication_chain_d_implication_chain_framework)
    (h_implication_4 : prop_implication_chain_e_implication_chain_framework)
    (h_prop_chain_3 : prop_implication_chain_f_implication_chain_framework)
    (h_chain_variant : implication_chain_variant_1) :
    prop_reduced_hypothesis_set := by
  have nonempty_solution_with_pi_bound_solution_existence_and_fibration : nonempty_solution_with_pi_bound_implication_chain_framework := h_chain_2 hV hW hR
  have solution_element_property_solution_existence_and_fibration : solution_element_property_implication_chain_framework := h_implication_chain_7 hV hW hR
  have difference_bound_for_m_invariant : prop_difference_bound := h_impl_chain hV hW hR
  have solution_element_property_implies_height_degree_control : implication_chains_a_b := h_implication_chain_3 hV hW hR solution_element_property_solution_existence_and_fibration
  have solution_element_image_constant_weight : prop_image_constant_weight := h_prop_chain_2 hV hW hR solution_element_property_solution_existence_and_fibration
  have from_hypotheses_scaled_distance_bounds : scaled_distance_bounds := h_implication_chain hV hW hR solution_element_property_solution_existence_and_fibration solution_element_property_implies_height_degree_control solution_element_image_constant_weight
  have trivial_property_instance_update_preservation_bounds : prop_pmt_transfer_estimate := h_implication_4 hV hW hR
  have filtration_from_basis : degree_weight_identities := h_prop_chain_3 hV hW hR solution_element_property_solution_existence_and_fibration solution_element_property_implies_height_degree_control
  have approx_bounds_zmod : prop_main_transfer_estimate := h_chain_variant hV hW hR solution_element_property_solution_existence_and_fibration solution_element_property_implies_height_degree_control solution_element_image_constant_weight difference_bound_for_m_invariant trivial_property_instance_update_preservation_bounds filtration_from_basis
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

theorem derive_polynomial_growth_from_alternative (hV : all_axioms_conjunction_approximation_framework) (hW : all_hypotheses_conjunction_approximation_framework) (hR : master_conjunction_of_all_properties_sieve_approximation_implications) (hF : prop_reduced_hypothesis_set)
    (h_implication_2 : implication_chain_i_implication_chain_framework) : prop_alias_polynomial_growth :=
  h_implication_2 hV hW hR hF

end bounded_height_framework_2.E.implication_chain_framework
