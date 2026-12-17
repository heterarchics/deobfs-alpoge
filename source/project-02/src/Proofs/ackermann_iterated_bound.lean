import Proofs.iterated_ackermann_bound

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open bounded_height_framework.V.algebraic_independence_bounding

theorem iterated_ackermann_bound_ball_containment_transcendence (b : ℕ) : iterated_99_composition^[15] (iterated_99_composition^[8] (tower_bound_function_algebraic_independence_bounding E.e_base_sequence combined_degree_bound_bounded_height_framework)) b ≤ ack 28 (b + 5) := by
  rw [← Function.iterate_add_apply, Nat.add_comm b]
  exact (iterate_iterate_ack_bound tower_bound_bounded_by_iterated_ack4 23 b).trans (iterate_ack_bound_algebraic_independence_bounding 27 5 b)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
