import Proofs.root_height_computability
import Proofs.cubic_bound_height
import Proofs.computable_root_height
import Proofs.defining_poly_specialization

namespace bounded_height_framework.D

def def_triple_function : ℕ → ℕ → ℕ → ℕ := second_transformed_triple_function_via_composition cubic_bound_function

theorem triple_function_satisfies_property : explicit_root_height_bound def_triple_function := second_transformed_preserves_property cubic_bound_satisfies_requirements

theorem combined_degree_parameter_is : existence_of_root_height_bound := root_height_bound_existence_from_triple_function cubic_bound_satisfies_requirements

private theorem triple_function_computable :
    Computable fun q : ℕ × ℕ × ℕ => cubic_bound_function q.1 q.2.1 q.2.2 := by
  unfold cubic_bound_function
  exact computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 100) (computable_pow_bounded_height_framework (computable_add_bounded_height_framework (computable_add_bounded_height_framework (computable_mul_bounded_height_framework Computable.fst (Computable.fst.comp Computable.snd))
    (Computable.snd.comp Computable.snd)) (computable_const_bound_expression_positivity 2)) (computable_const_bound_expression_positivity 3))

theorem submodular_inequality_basic : computable_root_height_bound :=
  computability_preservation_under_transform cubic_bound_satisfies_requirements computability_preservation_applied triple_function_computable

theorem submodular_property_one : polynomial_height_bounds_4.height_bound_exists_polynomial_height_bounds_5 := height_bound_exists_from_triple_function cubic_bound_satisfies_requirements

theorem submodular_property_two : polynomial_height_bounds_4.height_bound_effective :=
  effective_height_bound_from_triple_function cubic_bound_satisfies_requirements computability_preservation_applied triple_function_computable

end bounded_height_framework.D
