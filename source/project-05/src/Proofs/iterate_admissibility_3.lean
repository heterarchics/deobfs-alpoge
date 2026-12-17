import Proofs.iterate_admissibility_conjectures
import Proofs.dual_instance
import Proofs.monotone_triple_composition

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 recursive_height_bound_chain

namespace iterate_growth_preservation

private theorem iterate_preserves_property_iterate_growth_preservation {A : ℕ → ℕ} (hA : admissible_growth_conditions A) {n : ℕ} (hn : 0 < n) : modular_action_structure A^[n] :=
  hA.2.2.1 _ fun _ => hA.1.lift_iterate_monotone (i := 1) hn le_rfl

end iterate_growth_preservation

open iterate_growth_preservation in
theorem main_result_iterated_operator_height_bounds : iterate_growth_preservation := by
  intro A hA G' hG'
  have hG := hA.1
  have ke : number_field_linear_dependence_bound A^[99 ^ 1] :=
    valuation_algebraic_properties_and_monotonicity.monotone_instance_valuation_algebraic_properties_and_monotonicity.kernel _ _ (hG.lift_from_iterate_dominates 0 fun _ => le_rfl) (iterate_preserves_property_iterate_growth_preservation hA (by positivity)).1.2.2.1
  have scaled_lambda : algebraic_dependence_height_bound_height_bound_descent_and_lift A^[99 ^ 2] :=
    valuation_algebraic_properties_and_monotonicity.monotone_instance_valuation_algebraic_properties_and_monotonicity.relative _ _ (hG.lift_from_iterate_dominates 1 fun _ => le_rfl) ke
  exact valuation_algebraic_properties_and_monotonicity.monotone_instance_valuation_algebraic_properties_and_monotonicity.push valuation_algebraic_properties_and_monotonicity.pole_instance.pm_map_sigma_mul_G_identity valuation_algebraic_properties_and_monotonicity.pole_instance.expansion _ _
    (hG.lift_from_iterate_dominates 2 fun b => (hG.pow_99_iterate_bounded_by_f_omega (i := 3) (by norm_num) b).trans (hG' b))
    (iterate_preserves_property_iterate_growth_preservation hA (by positivity)).1.1 (iterate_preserves_property_iterate_growth_preservation hA (by positivity)).2.1 scaled_lambda

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
