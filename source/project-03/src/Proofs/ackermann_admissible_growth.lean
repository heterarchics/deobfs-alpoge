module
public import Proofs.strong_growth_ackermann_bound

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2

def ackermann_composite (b : ℕ) : ℕ := ack (4 * b + 21) (b + 5)

def admissible_growth_conditions (A : ℕ → ℕ) : Prop :=
  good_function_structure_probabilistic_independence_bounds A ∧ lift_chain_structure A strong_growth_condition ∧ lift_chain_structure A modular_action_structure ∧ lift_chain_structure A fun G => bounded_degree_inequality G fun _ => True

def iterate_admissibility (k : ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ A : ℕ → ℕ, admissible_growth_conditions A → lift_chain_structure (iterated_99_composition^[k] A) P

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
