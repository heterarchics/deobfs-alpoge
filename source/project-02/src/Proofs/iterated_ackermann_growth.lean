import Proofs.root_separation_bounds
import Proofs.fast_growing_dependence_bounds

namespace bounded_height_framework.height_bound_conjectures_2

def iterated_ack_function : ℕ → ℕ := V.algebraic_independence_bounding.iterated_99_composition^[24] fun b => ack (4 * b + 21) (b + 5)

def iterated_ack_dominance : Prop :=
  Computable iterated_ack_function ∧ ∀ g d : ℕ, d ≤ g → conjunction_all_bounds d g (1 / (g + 1)) (iterated_ack_function g)

end bounded_height_framework.height_bound_conjectures_2
