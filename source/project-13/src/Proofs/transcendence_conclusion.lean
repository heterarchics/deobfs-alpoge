import Proofs.implication_chain_framework

namespace bounded_height_framework.E.implication_chain_framework
open bounded_height_framework.E.homogeneous_eval_membership_relation

theorem derive_alternative_conclusion_from_full_hypotheses (hV : all_entropy_properties_conjunction_approximation_framework_3) (hW : main_hypotheses_conjunction_approximation_framework_3) (hR : all_approximation_properties_conjunction_sieve_approximation_implications)
    (h_chain : theorem_implication_c_implication_chain_framework)
    (h_implication_chain_4 : theorem_implication_d_implication_chain_framework)
    (h_impl_chain : prop_implication_chain_a_implication_chain_framework)
    (h_implication_chain_2 : prop_implication_chain_b_implication_chain_framework)
    (h_prop_chain_2 : prop_implication_chain_c_implication_chain_framework)
    (h_implication_chain : prop_implication_chain_d_implication_chain_framework)
    (h_implication_3 : prop_implication_chain_e_implication_chain_framework)
    (h_prop_chain_3 : prop_implication_chain_f_implication_chain_framework)
    (h_chain_variant : main_conjunction_prop_implication_chain_framework) :
    fibration_sieve_conjunction := by
  have nonempty_fibration_existence_solution_existence_and_fibration : nonempty_fibration_existence_implication_chain_framework := h_chain hV hW hR
  have solution_element_property_solution_existence_and_fibration : fibration_pair_ell_condition := h_implication_chain_4 hV hW hR
  have difference_bound_for_m_invariant : prop_difference_bound := h_impl_chain hV hW hR
  have fibration_degree_and_discriminant_bound_weighted_sum_invariant_bounds : implication_chains_a_b := h_implication_chain_2 hV hW hR solution_element_property_solution_existence_and_fibration
  have fibration_constant_first_component_from_ell_condition : fibration_constant_first_component := h_prop_chain_2 hV hW hR solution_element_property_solution_existence_and_fibration
  have composition_scaled_distance_bounds : scaled_distance_bounds := h_implication_chain hV hW hR solution_element_property_solution_existence_and_fibration fibration_degree_and_discriminant_bound_weighted_sum_invariant_bounds fibration_constant_first_component_from_ell_condition
  have zmod_lattice_distance_bound_update_preservation_bounds : eisenstein_implication_chain_e := h_implication_3 hV hW hR
  have filtration_from_basis : degree_weight_identities := h_prop_chain_3 hV hW hR solution_element_property_solution_existence_and_fibration fibration_degree_and_discriminant_bound_weighted_sum_invariant_bounds
  have approx_bounds_zmod : approximation_bounds_and_zmod := h_chain_variant hV hW hR solution_element_property_solution_existence_and_fibration fibration_degree_and_discriminant_bound_weighted_sum_invariant_bounds fibration_constant_first_component_from_ell_condition difference_bound_for_m_invariant zmod_lattice_distance_bound_update_preservation_bounds filtration_from_basis
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

theorem derive_polynomial_growth_from_alternative (hV : all_entropy_properties_conjunction_approximation_framework_3) (hW : main_hypotheses_conjunction_approximation_framework_3) (hR : all_approximation_properties_conjunction_sieve_approximation_implications) (hF : fibration_sieve_conjunction)
    (h_implication_2 : implication_chain_i_implication_chain_framework) : prop_alias_polynomial_growth :=
  h_implication_2 hV hW hR hF

end bounded_height_framework.E.implication_chain_framework
