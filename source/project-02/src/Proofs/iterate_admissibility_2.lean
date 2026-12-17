import Proofs.iterate_admissibility_conjectures
import Proofs.monotone_triple_composition

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 recursive_height_bound_chain

theorem iterate_admissibility_height_bound_holds : prop_h_iterate_admissibility_algebraic_dependence_height := by
  intro A hA
  have h₀ : good_function_structure_probabilistic_independence_bounds A := hA.1
  have to_rat_alg_hom : height_bound_from_witness A^[99 ^ 0] := (hA.2.2.1 _ fun _ => le_rfl).1.2.2.1
  have ke : lift_chain_structure A^[99 ^ 1] number_field_linear_dependence_bound :=
    h₀.lift_induction_step 0 fun _ h => bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.monotone_instance_valuation_algebraic_properties_and_monotonicity.kernel _ _ h to_rat_alg_hom
  have scaled_lambda : lift_chain_structure A^[99 ^ 2] algebraic_dependence_height_bound_height_bound_descent_and_lift :=
    h₀.lift_induction_step 1 fun _ h => bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.monotone_instance_valuation_algebraic_properties_and_monotonicity.relative _ _ h (ke.at h₀ 1)
  exact scaled_lambda.next h₀

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
