import Proofs.diagonal_computability
import Proofs.primitive_recursive_closure
import Proofs.computability_degree_bound

namespace bounded_height_framework_2.E.weak_weight_structure
open bounded_height_framework_2 bounded_height_framework_2.E bounded_height_framework_2.number_field_data

theorem e_abbrev_prop_2_instance : combined_function_computability := by
  have hC := computability_of_tower_height_holds primrec2_pow_primitive_recursive_computability_2 primcodable_arithmetic_closure_proof
  refine ⟨(computable_pow_bounded_height_framework (computable_const_bound_expression_positivity 2) (computable_pow_bounded_height_framework (computable_const_bound_expression_positivity 2) (completion_additive (mu_smul (computable_const_bound_expression_positivity 100000) Computable.id) (computable_const_bound_expression_positivity 100000)))).of_eq fun m => rfl,
    fun D P hD hP => ?_⟩
  have integrality_iff_real_cast : Computable (composite_bound_p D P) :=
    (hP.comp (mu_smul (mu_smul (computable_const_bound_expression_positivity 2) Computable.id) (hD.comp (mu_smul (computable_const_bound_expression_positivity 20) (computable_pow_bounded_height_framework Computable.id (computable_const_bound_expression_positivity 4)))))).of_eq
      fun k => rfl
  have cq_ne_zero : Computable (scaled_f_bound_defined_via_tower_height (composite_bound_p D P)) := (mu_smul (completion_additive (integrality_iff_real_cast.comp hC) (computable_const_bound_expression_positivity 1)) hC).of_eq fun k => rfl
  exact (computable_pow_bounded_height_framework (mu_smul (mu_smul (computable_const_bound_expression_positivity (10 ^ 4)) (computable_pow_bounded_height_framework Computable.id (computable_const_bound_expression_positivity 8)))
    (completion_additive (cq_ne_zero.comp (mu_smul (computable_const_bound_expression_positivity 1000) (computable_pow_bounded_height_framework Computable.id (computable_const_bound_expression_positivity 8)))) (computable_const_bound_expression_positivity 1))) (computable_const_bound_expression_positivity 2)).of_eq fun k => rfl

end bounded_height_framework_2.E.weak_weight_structure
