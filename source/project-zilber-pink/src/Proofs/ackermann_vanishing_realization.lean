import Proofs.ackermann_iterate_monotone

namespace fast_growing_bounds_algebraic.J
def ackermann_lower_bound_7 (F : Sc) : Prop := ∀ R, ack 7 R ≤ F R
theorem ackermann_7_realization : period_domain_seminorm_axiom_bundle 7 0 ackermann_lower_bound_7 := fun _ _ l R => (ack_le_bounding_function 7 R).trans (l R)
def eight_dim_index (F : Sc) : Prop := ∀ R, ack 8 R ≤ F R
theorem ackermann_8_realization : period_domain_seminorm_axiom_bundle 8 0 eight_dim_index := fun _ _ l R => (ack_le_bounding_function 8 R).trans (l R)
def ackermann_lower_bound_9 (F : Sc) : Prop := ∀ R, ack 9 R ≤ F R
theorem ackermann_9_realization : period_domain_seminorm_axiom_bundle 9 0 ackermann_lower_bound_9 := fun _ _ l R => (ack_le_bounding_function 9 R).trans (l R)
def ackermann_lower_bound_10 (F : Sc) : Prop := ∀ R, ack 10 R ≤ F R
theorem ackermann_10_realization : period_domain_seminorm_axiom_bundle 10 0 ackermann_lower_bound_10 := fun _ _ l R => (ack_le_bounding_function 10 R).trans (l R)
end fast_growing_bounds_algebraic.J
