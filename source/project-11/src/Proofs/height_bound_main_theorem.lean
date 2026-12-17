import Proofs.bounding_exponent_chain

section

namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
open bounded_height_framework bounded_height_framework.V.algebraic_independence_bounding witt_vector_height_assembly.hensel_lift_transcendence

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
  std_index_map : tangent_and_span_property
  sigma_type_weight_level_sets : ball_containment_aeval
  values : height_and_degree_bounds
  etale : lattice_solution_property
  model : evaluation_consistency
  gate : chain_of_upper_bounds
  submodule_derivative_comparison : jacobian_nonzero_bounds

theorem bounded_implies_bounded_height_main_theorem (t : hypothesis_bundle_height_bound_main_4) (bounded : polynomial_l1_norm_height) : degree_bound_transfer_hensel_lift_transcendence :=
  t.submodule_derivative_comparison t.etale (t.values (t.tangent bounded t.cramer) t.intermediate_field_of_rat_func t.natural t.sizes t.branch_shift)
      t.span t.branch_shift
    (t.model bounded t.inherit t.equations t.std_index_map t.sigma_type_weight_level_sets t.natural) t.gate

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
