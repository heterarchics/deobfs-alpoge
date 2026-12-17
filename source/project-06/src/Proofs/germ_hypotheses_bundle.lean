import Proofs.minkowski_aux_polynomials

namespace bounded_height_framework.algebraic_number_theory_minkowski

structure germ_hypotheses_bundle : Prop where
  code : frame_existence_statement_algebraic_number_theory_minkowski
  auxiliary_polynomial_pair : approximation_to_divisibility
  denominator : ideal_containment_from_sums
  finite : ideal_decomposition_statement
  infinite : relative_decomposition_statement
  kernel : integer_approximation_from_rational_algebraic_number_theory_minkowski_3
  rho_def : main_implication_chain_algebraic_number_theory_minkowski_3
  dual_property_10 : polynomial_evaluation_bounds_2
  extend : frame_extension_statement_algebraic_number_theory_minkowski_2
  value : frame_surjectivity_statement
  generators : secondary_implication_chain_algebraic_number_theory_minkowski_2
  derivative_of_minimal_polynomial : poly_bounds_and_frame_surj_impl_diff_ideal_rep
  conductor : power_of_different_ideal_surjectivity
  maximal : maximal_ideal_finitely_generated_over_Z_algebraic_number_theory_minkowski_3
  annihilator_exists : max_ideal_finitely_gen_impl_annihilator_exists
  power : annihilator_implies_ideal_power_membership
  symbol : prop_implication_d_algebraic_number_theory_minkowski
  prop_implication_2 : prop_implication_e_algebraic_number_theory_minkowski
  truncation_submodule : prop_implication_f_algebraic_number_theory_minkowski
  aux_element_construction : auxiliary_element_construction_algebraic_number_theory_minkowski
  normal : existence_of_auxiliary_data_algebraic_number_theory_minkowski
  inverse : factorization_existence_algebraic_number_theory_minkowski_2
  parameter : approximation_with_ideal_membership
  small : prop_implication_g_algebraic_number_theory_minkowski
  monomial : triangularity_of_evaluation
  shift : prop_implication_h_algebraic_number_theory_minkowski
  order : monomial_ordering_and_counting
  flag : prop_implication_i_algebraic_number_theory_minkowski_3
  main_result_instance_1_algebraic_number_theory_minkowski_2 : extension_to_larger_index
  presentation : main_implication_chain_algebraic_number_theory_minkowski_2
  data : prop_implication_j_algebraic_number_theory_minkowski

theorem germ_bundle_implies_conclusion (h : germ_hypotheses_bundle) : main_existence_statement_algebraic_number_theory_minkowski_2 :=
  have derivative_of_minimal_polynomial := h.derivative_of_minimal_polynomial h.dual_property_10 h.value
  h.data (h.presentation (h.rho_def h.code h.auxiliary_polynomial_pair h.denominator h.finite h.infinite h.kernel) h.code h.extend) h.value
    derivative_of_minimal_polynomial h.aux_element_construction
    (h.flag h.conductor
      (h.truncation_submodule h.dual_property_10 (h.symbol h.dual_property_10 h.value (h.generators h.dual_property_10 h.value) derivative_of_minimal_polynomial
        (h.power (h.annihilator_exists h.maximal))) (h.prop_implication_2 h.dual_property_10))
      h.normal h.inverse (h.shift (h.small h.parameter) h.monomial) h.order)
    h.main_result_instance_1_algebraic_number_theory_minkowski_2

end bounded_height_framework.algebraic_number_theory_minkowski
