import Proofs.height_bound_polynomials
import Proofs.fast_growing_dependence_bounds

namespace bounded_height_framework.height_bound_conjectures_2

def iterated_ackermann_composite_height_bound_conjectures_3 (n : ℕ) : ℕ → ℕ := V.algebraic_independence_bounding.iterated_99_composition^[n] fun b => ack (4 * b + 21) (b + 5)

def computability_and_bound_for_iter22 : Prop := Computable (iterated_ackermann_composite_height_bound_conjectures_3 22) ∧
  ∀ s g : ℕ, 0 < g → g ≤ s → uniform_height_bound_statement_height_bound_conjectures_3_2 g s (1 / (s + 1)) (iterated_ackermann_composite_height_bound_conjectures_3 22 s)

def computability_and_bound_for_iter23 : Prop := Computable (iterated_ackermann_composite_height_bound_conjectures_3 23) ∧
  ∀ s δ : ℕ, 3 ≤ δ → δ ≤ s → height_bound_for_homogeneous_polynomial_zeros δ s (1 / (s + 1)) (iterated_ackermann_composite_height_bound_conjectures_3 23 s)

end bounded_height_framework.height_bound_conjectures_2
