module
public import Proofs.iterate_reaches_property

@[expose] public section

namespace bounded_height_framework_2.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.primcodable_structure.height_bound_implication_chain bounded_height_framework_2.V.height_bound_framework_2

def iterate3_reaches_all_properties_conjunction : Prop := iterate_reaches_property 3 size_bound_class.entropy_admissibility

def iterate3_reaches_main_bounding_property : Prop := iterate_reaches_property 3 main_bounding_property

def iterate4_reaches_boundary_divisor_structure : Prop := iterate_reaches_property 4 boundary_divisor_structure

def iterate7_reaches_all_height_bounds_conjunction : Prop := iterate_reaches_property 7 all_height_bounds_conjunction_parametrized_height_bounds_3

def lift_iterate_seven_bound : Prop := iterate_reaches_property 8 ratio_bound_statement

def lift_iterate_dominance : Prop := iterate_reaches_property 8 valuation_derivation_height_inequality

def prop_8_trivial_predicate : Prop := iterate_reaches_property 8 fun G => matrix_word_data.existence_of_rho_for_height_bound G fun _ => True

def iterate8_reaches_height_bounded_jacobian_perturbation : Prop := iterate_reaches_property 8 iterative_reduction_property

def iterate_ninety_nine_bound : Prop := iterate_reaches_property 8 Field.field_specialization_transfer

def lift_iterated_growth_bound : Prop := iterate_reaches_property 8 coefficient_norm_nullstellensatz

def iterate_reaches_height_lower_bound_at_8 : Prop := iterate_reaches_property 8 height_growth_inequalities

def iterate_reaches_system_height_bound_at_8 : Prop := iterate_reaches_property 8 system_height_bound_height_bound_implication_chain

def iterate_reaches_system_height_transfer_at_8 : Prop := iterate_reaches_property 8 system_height_transfer

def iterate_reaches_polynomial_root_height_bound_at_8 : Prop := iterate_reaches_property 8 orbit_height_bound.log_height_bounds_2

def iterate_lift_bound_lemma : Prop := iterate_reaches_property 8 fun G => orbit_height_bound.height_bound_with_error_term_parametrized_height_bounds_2 G (shifted_bound_function_algebraic_independence_bounding G)

end bounded_height_framework_2.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
