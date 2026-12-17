module
public import Proofs.bounding_exponent_conditions

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.One

structure hypothesis_bundle_height_bound_main_4 : Prop where
  intermediate_field_of_rat_func : rational_function_split
  inherit : denominator_clearing_height
  cramer : cramer_rule_determinant
  tangent : jacobian_degree_bound
  natural : kappa_map_commutes
  sizes : polynomial_height_bound
  branch_shift : problem_data_encoding
  span : matrix_sum_elim
  equations : degree_height_transfer
  std_index_map : variable_type_substitution
  mk_coordinate_ring_data : ball_containment_aeval
  values : height_and_degree_bounds
  etale : tower_specialization_property
  model : evaluation_consistency_2
  gate : power_bound_inequalities_4
  submodule_derivative_comparison : main_implication_3

theorem main_theorem_height_bound_main_4 (t : hypothesis_bundle_height_bound_main_4) (bounded : polynomial_l1_norm_height) : theorem_chain_two_field_jacobian_criterion_main :=
  t.submodule_derivative_comparison t.etale (t.values (t.tangent bounded t.cramer) t.intermediate_field_of_rat_func t.natural t.sizes t.branch_shift) t.span t.branch_shift
    (t.model bounded t.inherit t.equations t.std_index_map t.mk_coordinate_ring_data t.natural) t.gate

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
