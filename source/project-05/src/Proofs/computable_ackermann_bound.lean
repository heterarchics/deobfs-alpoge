import Proofs.ackermann_bound_props

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.V.height_bound_framework_2

theorem computable_bound_prop_holds : ackermann_bound_computability := by
  unfold ackermann_bound_computability
  have h : iterated_triple_composition_a = fun g => ack 13 (g + 5) := rfl
  rw [h]
  exact computable₂_ack.comp (Computable.const 13)
    (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
