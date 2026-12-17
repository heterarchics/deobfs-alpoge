import Proofs.diagonal_computability
import Proofs.primitive_recursive_closure
import Proofs.computability_degree_bound

namespace bounded_height_framework.E.weak_weight_structure
open bounded_height_framework bounded_height_framework.E bounded_height_framework.height_bound_monomial_system

theorem e_abbrev_prop_2_instance : combined_function_computability := by
  have hC := computability_of_tower_height_holds primrec2_pow_primitive_recursive_computability_2 primcodable_arithmetic_closure_proof
  refine ⟨(integral_pow_diff (computable_const_bound_expression_positivity 2) (integral_pow_diff (computable_const_bound_expression_positivity 2) (composition_respects_addition (sandwich_mul_distrib (computable_const_bound_expression_positivity 100000) Computable.id) (computable_const_bound_expression_positivity 100000)))).of_eq fun m => rfl,
    fun D P hD hP => ?_⟩
  have integrality_iff_real_cast : Computable (composite_bound_p D P) :=
    (hP.comp (sandwich_mul_distrib (sandwich_mul_distrib (computable_const_bound_expression_positivity 2) Computable.id) (hD.comp (sandwich_mul_distrib (computable_const_bound_expression_positivity 20) (integral_pow_diff Computable.id (computable_const_bound_expression_positivity 4)))))).of_eq
      fun k => rfl
  have cq_ne_zero : Computable (scaled_f_bound_defined_via_tower_height (composite_bound_p D P)) := (sandwich_mul_distrib (composition_respects_addition (integrality_iff_real_cast.comp hC) (computable_const_bound_expression_positivity 1)) hC).of_eq fun k => rfl
  exact (integral_pow_diff (sandwich_mul_distrib (sandwich_mul_distrib (computable_const_bound_expression_positivity (10 ^ 4)) (integral_pow_diff Computable.id (computable_const_bound_expression_positivity 8)))
    (composition_respects_addition (cq_ne_zero.comp (sandwich_mul_distrib (computable_const_bound_expression_positivity 1000) (integral_pow_diff Computable.id (computable_const_bound_expression_positivity 8)))) (computable_const_bound_expression_positivity 1))) (computable_const_bound_expression_positivity 2)).of_eq fun k => rfl

end bounded_height_framework.E.weak_weight_structure
