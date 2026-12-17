import Proofs.primitive_recursive_computability
import Proofs.computable_height_framework

namespace bounded_height_framework.E.weak_weight_structure
open bounded_height_framework bounded_height_framework.height_bound_monomial_system

theorem computability_of_composed_function_holds : computability_of_composed_function := fun _ _ s _ _ hm hk =>
  have cl := computable_composition_with_binary_fn s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  computable_composition_with_six_args s Computable.fst (computable_bounded_height_framework Computable.fst Computable.snd) cl (hm.comp cl) (hk.comp cl)

theorem computability_of_nested_composition_holds : computability_of_nested_composition := fun _ _ _ _ _ hc left_kernel_of_one_minus_eps hQ => computable_composition_with_binary_and_unary hc Computable.fst Computable.snd left_kernel_of_one_minus_eps hQ

theorem computability_of_combined_degree_bound_holds : computability_of_primitive_recursive_computability_2 := fun _ _ =>
  sandwich_mul_distrib (sandwich_mul_distrib (computable_const_bound_expression_positivity 32) (integral_pow_diff (composition_respects_addition Computable.id (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 2)))
    (composition_respects_addition (composition_respects_addition (sandwich_mul_distrib (sandwich_mul_distrib (computable_const_bound_expression_positivity 128) (integral_pow_diff (composition_respects_addition Computable.id (computable_const_bound_expression_positivity 2)) (computable_const_bound_expression_positivity 2)))
      (integral_pow_diff (composition_respects_addition Computable.id (computable_const_bound_expression_positivity 2)) (computable_const_bound_expression_positivity 5))) (sandwich_mul_distrib (computable_const_bound_expression_positivity 16) (integral_pow_diff (composition_respects_addition Computable.id (computable_const_bound_expression_positivity 2)) (computable_const_bound_expression_positivity 5))))
      (sandwich_mul_distrib (computable_const_bound_expression_positivity 16) (integral_pow_diff (composition_respects_addition Computable.id (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 3))))

theorem computability_of_tower_height_holds : computability_of_primitive_recursive_computability_3 := fun _ _ =>
  integral_pow_diff (computable_const_bound_expression_positivity 2) (integral_pow_diff (computable_const_bound_expression_positivity 2) (integral_pow_diff (computable_const_bound_expression_positivity 2) (composition_respects_addition Computable.id (computable_const_bound_expression_positivity 4))))

theorem computability_of_extended_degree_bound_holds : computability_of_primitive_recursive_computability_4 := fun _ _ =>
  sandwich_mul_distrib (computable_const_bound_expression_positivity 100) (composition_respects_addition (sandwich_mul_distrib (computable_const_bound_expression_positivity 100) (integral_pow_diff (composition_respects_addition Computable.fst (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 3)))
    (sandwich_mul_distrib (composition_respects_addition Computable.fst (computable_const_bound_expression_positivity 1)) (integral_pow_diff Computable.snd (computable_const_bound_expression_positivity 4))))

end bounded_height_framework.E.weak_weight_structure
