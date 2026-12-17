import Proofs.iterated_tower_growth
import Proofs.diophantine_height_bounds_3
set_option autoImplicit false

namespace hilbert_function_degree_bounds
open bounded_height_framework_2 bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.diophantine_approximation_bounds bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data

theorem trace_ball : polynomial_l1_norm_height := bounded_poly_closure_properties_holds
theorem lifts_to_property : option_elimination_reduction.uniform_fiber_transfer := option_elimination_reduction.nullstellensatz_implies_uniform_fiber_transfer additive_point_functor.hilbert_nullstellensatz_instance
theorem small : option_elimination_reduction.diophantine_vanishing := sub_equiv_mapped_inductive.option_elimination_reduction.product_manifold_instance lifts_to_property
theorem is_hilbert_function_degree_bounds_4 : height_bound_framework_2.recursive_height_bound_chain.extension_field_existence := height_bound_framework_2.recursive_height_bound_chain.extension_field_existence_2
theorem option_to_mv_poly (a : ℕ) : coefficient_height_bound_number_field_approximation_and_witt_vectors a (step_three a 2) :=
  have s := auxiliary_vanishing_and_main_results.growth_hierarchy_bundle_construction growth_hierarchy_axioms_hold
  s.factor a _ _ (relation_between_iterates_number_field_approximation_and_witt_vectors (i := 1) growth_hierarchy_axioms_hold) (successor_preserves_property s a s.root 0) (successor_preserves_property s a s.height 0)
theorem scaled_difference : additive_point_functor.polynomial_height_and_nat_abs_sum fun g => 2 ^ 2 ^ 2 ^ (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1 := diophantine_height_inequalities.tower_growth_bound_iteration

end hilbert_function_degree_bounds
