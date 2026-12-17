module
public import Proofs.iterated_bound_height

@[expose] public section

namespace bounded_height_framework.V.bounded_height_number_field_structure.equal_sums_powers_main

open diophantine_approximation_height_bounds NumberField Height Module bounded_height_framework.V.algebraic_independence_bounding

def prop_lift_preserves_height_bound_2_2 : Prop :=
  growth_hierarchy_axioms_algebraic_independence_bounding → ∀ G : ℕ → ℕ, good_function_structure_probabilistic_independence_bounds G → good_function_structure_probabilistic_independence_bounds (iterated_function_composition G) ∧ ∀ b, G b ≤ iterated_function_composition G b

def prop_lift_preserves_height_bound_2_3 : Prop :=
  ∀ G H : ℕ → ℕ, (∀ b, G b ≤ H b) → main_auxiliary_statement G (shifted_bound_function_algebraic_independence_bounding G) → main_auxiliary_statement H (shifted_bound_function_algebraic_independence_bounding H)

def log_height_coefficient : Prop := parametrized_height_bounds.log_height_coefficient

def valuation_homomorphism_properties : Prop := parametrized_height_bounds.valuation_homomorphism_properties

def lift_preserves_height_bound_error : Prop := parametrized_height_bounds.lift_preserves_height_bound_error

end bounded_height_framework.V.bounded_height_number_field_structure.equal_sums_powers_main
