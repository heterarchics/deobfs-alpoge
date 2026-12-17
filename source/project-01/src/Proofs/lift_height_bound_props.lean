module
public import Proofs.iterated_bound_height

@[expose] public section

namespace bounded_height_framework_2.V.bounded_height_number_field_conditions.uniform_filtration_lift_structure

open diophantine_approximation_height_bounds NumberField Height Module bounded_height_framework_2.V.primcodable_structure

def prop_lift_preserves_height_bound_2_2 : Prop :=
  growth_hierarchy_axioms_algebraic_independence_bounding → ∀ G : ℕ → ℕ, good_basis_data G → good_basis_data (shifted_count_evaluation G) ∧ ∀ b, G b ≤ shifted_count_evaluation G b

def prop_lift_preserves_height_bound_2_3 : Prop :=
  ∀ G H : ℕ → ℕ, (∀ b, G b ≤ H b) → main_auxiliary_statement G (shifted_bound_function_algebraic_independence_bounding G) → main_auxiliary_statement H (shifted_bound_function_algebraic_independence_bounding H)

def log_height_coefficient : Prop := orbit_height_bound.log_height_coefficient

def valuation_homomorphism_properties : Prop := orbit_height_bound.valuation_homomorphism_properties

def lift_preserves_height_bound_error : Prop := orbit_height_bound.lift_preserves_height_bound_error

end bounded_height_framework_2.V.bounded_height_number_field_conditions.uniform_filtration_lift_structure
