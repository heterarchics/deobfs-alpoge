import Proofs.minkowski_lattice_construction

namespace bounded_height_framework.algebraic_number_theory_minkowski

structure hypotheses_bundle : Prop where
  code : frame_existence_statement_algebraic_number_theory_minkowski
  auxiliary_polynomial_pair : approximation_to_divisibility
  denominator : ideal_containment_from_sums
  finite : ideal_decomposition_statement
  infinite : relative_decomposition_statement
  kernel : integer_approximation_from_rational_algebraic_number_theory_minkowski_3
  build_covering_data : main_implication_chain_algebraic_number_theory_minkowski_3
  dual_property_10 : polynomial_evaluation_bounds_2
  extend : frame_extension_statement_algebraic_number_theory_minkowski_2
  value : frame_surjectivity_statement
  generators : secondary_implication_chain_algebraic_number_theory_minkowski_2
  derivative_of_minimal_polynomial : poly_bounds_and_frame_surj_impl_diff_ideal_rep
  maximal : maximal_ideal_finitely_generated_over_Z_algebraic_number_theory_minkowski_3
  annihilator_exists : max_ideal_finitely_gen_impl_annihilator_exists
  power : annihilator_implies_ideal_power_membership
  symbol : prop_implication_d_algebraic_number_theory_minkowski
  prop_implication_2 : prop_implication_e_algebraic_number_theory_minkowski
  truncation_submodule : prop_implication_f_algebraic_number_theory_minkowski
  integral_basis_implies_lattice_exists_algebraic_number_theory_minkowski_2 : integral_basis_implies_lattice_exists_algebraic_number_theory_minkowski_3
  presentation : main_implication_chain_algebraic_number_theory_minkowski_2
  data : main_implication_chain_algebraic_number_theory_minkowski_5

theorem main_existence (h : hypotheses_bundle) : main_existence_statement_algebraic_number_theory_minkowski_2 :=
  h.data (h.presentation (h.build_covering_data h.code h.auxiliary_polynomial_pair h.denominator h.finite h.infinite h.kernel) h.code h.extend) h.dual_property_10
    (h.truncation_submodule h.dual_property_10 (h.symbol h.dual_property_10 h.value (h.generators h.dual_property_10 h.value) (h.derivative_of_minimal_polynomial h.dual_property_10 h.value)
      (h.power (h.annihilator_exists h.maximal))) (h.prop_implication_2 h.dual_property_10))
    h.integral_basis_implies_lattice_exists_algebraic_number_theory_minkowski_2

end bounded_height_framework.algebraic_number_theory_minkowski
