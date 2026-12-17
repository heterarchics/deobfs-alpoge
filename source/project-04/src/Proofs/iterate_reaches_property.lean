module
public import Proofs.strong_growth_ackermann_bound

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding

def iterate_reaches_property (k : ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G : ℕ → ℕ, good_function_structure_probabilistic_independence_bounds G → uniform_bound_existence_algebraic_independence_bounding G → lift_chain_structure (iterated_99_composition^[k] G) P

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
