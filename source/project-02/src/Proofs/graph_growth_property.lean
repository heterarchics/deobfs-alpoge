module
public import Proofs.nested_iterate_growth_bound
public import Proofs.iterate_growth_lower_bound
public import Proofs.vanishing_ideal_span
public import Proofs.computable_iterate

@[expose] public section

namespace valuation_height_bounds_3.derivations_and_power_series_independence

theorem graph_growth_bound {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : bounded_height_framework.V.algebraic_independence_bounding.level_relation 4 G G')
    (hL : bounded_height_framework.V.algebraic_independence_bounding.lift_chain_structure G bounded_height_framework.V.algebraic_independence_bounding.has_nat_size.entropy_admissibility) (bound_result_2 : bounded_height_framework.V.algebraic_independence_bounding.Field.existence_field_extension_field_extension_transfer)
    (h_lt_two_pow_2 : bounded_height_framework.V.algebraic_independence_bounding.Field.transfer_property_field_extension_transfer) (h_equivariant_perm : bounded_height_framework.V.algebraic_independence_bounding.Field.field_jacobian_criterion)
    (h_meromorphic_entries : bounded_height_framework.V.algebraic_independence_bounding.lift_chain_structure G bounded_height_framework.V.algebraic_independence_bounding.Field.field_nonvanishing_polynomial)
    (h_subalgebra_le : bounded_height_framework.V.algebraic_independence_bounding.lift_chain_structure G bounded_height_framework.V.algebraic_independence_bounding.Field.field_integral_bound)
    (hF : bounded_height_framework.V.algebraic_independence_bounding.auxiliary_height_bound_multivariable G (bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_algebraic_independence_bounding G)) :
    height_bound_with_degree_split G' (bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_algebraic_independence_bounding G') :=
  main_theorem_54 G G' left_kernel_of_one_minus_eps hL bound_result_2 h_lt_two_pow_2 h_equivariant_perm h_meromorphic_entries h_subalgebra_le hF

theorem graph_property_weaker_hypotheses {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : bounded_height_framework.V.algebraic_independence_bounding.level_relation 4 G G')
    (hL : bounded_height_framework.V.algebraic_independence_bounding.lift_chain_structure G bounded_height_framework.V.algebraic_independence_bounding.has_nat_size.entropy_admissibility) (h_lt_two_pow_2 : bounded_height_framework.V.algebraic_independence_bounding.Field.transfer_property_field_extension_transfer)
    (hF : bounded_height_framework.V.algebraic_independence_bounding.auxiliary_height_bound_multivariable G (bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_algebraic_independence_bounding G)) :
    height_upper_bound_statement (bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_algebraic_independence_bounding G') :=
  growth_function_transfer_property_derivation_height_main_3 G G' left_kernel_of_one_minus_eps hL h_lt_two_pow_2 hF

theorem full_hypotheses_imply_opaque_property {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : bounded_height_framework.V.algebraic_independence_bounding.level_relation 4 G G')
    (hL : bounded_height_framework.V.algebraic_independence_bounding.lift_chain_structure G bounded_height_framework.V.algebraic_independence_bounding.has_nat_size.entropy_admissibility) (bound_result_2 : bounded_height_framework.V.algebraic_independence_bounding.Field.existence_field_extension_field_extension_transfer)
    (h_lt_two_pow_2 : bounded_height_framework.V.algebraic_independence_bounding.Field.transfer_property_field_extension_transfer) (h_equivariant_perm : bounded_height_framework.V.algebraic_independence_bounding.Field.field_jacobian_criterion)
    (h_meromorphic_entries : bounded_height_framework.V.algebraic_independence_bounding.lift_chain_structure G bounded_height_framework.V.algebraic_independence_bounding.Field.field_nonvanishing_polynomial)
    (h_subalgebra_le : bounded_height_framework.V.algebraic_independence_bounding.lift_chain_structure G bounded_height_framework.V.algebraic_independence_bounding.Field.field_integral_bound)
    (hF : bounded_height_framework.V.algebraic_independence_bounding.auxiliary_height_bound_multivariable G (bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_algebraic_independence_bounding G)) : main_height_bound_statement_derivations_and_power_series_independence :=
  theorem_derivations_and_power_series_independence_2 _ _ (graph_growth_bound left_kernel_of_one_minus_eps hL bound_result_2 h_lt_two_pow_2 h_equivariant_perm h_meromorphic_entries h_subalgebra_le hF)

theorem weaker_hypotheses_imply_opaque_property {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : bounded_height_framework.V.algebraic_independence_bounding.level_relation 4 G G')
    (hL : bounded_height_framework.V.algebraic_independence_bounding.lift_chain_structure G bounded_height_framework.V.algebraic_independence_bounding.has_nat_size.entropy_admissibility) (h_lt_two_pow_2 : bounded_height_framework.V.algebraic_independence_bounding.Field.transfer_property_field_extension_transfer)
    (hF : bounded_height_framework.V.algebraic_independence_bounding.auxiliary_height_bound_multivariable G (bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_algebraic_independence_bounding G)) : auxiliary_height_bound_statement_derivations_and_power_series_independence :=
  theorem_derivations_and_power_series_independence_3 _ (graph_property_weaker_hypotheses left_kernel_of_one_minus_eps hL h_lt_two_pow_2 hF)

end valuation_height_bounds_3.derivations_and_power_series_independence
