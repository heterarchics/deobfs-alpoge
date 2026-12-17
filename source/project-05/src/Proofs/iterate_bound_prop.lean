import Proofs.ackermann_bound_props

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.E bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2

theorem iterate_bound_prop_holds : iterate_bound_prop_iterated_operator_height_bounds := by
  intro b
  have h := (iterate_iterate_ack_bound tower_bound_bounded_by_iterated_ack4 8 b).trans (iterate_ack_bound_algebraic_independence_bounding 12 5 b)
  rw [iterated_triple_composition_a, Nat.add_comm b 5]
  exact h

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
