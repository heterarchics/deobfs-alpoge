module
public import Proofs.ackermann_admissible_growth

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.constructible_set_conclusion_bundle bounded_height_framework.V.height_bound_framework_2 recursive_height_bound_chain transcendence_height_bounds weighted_family

def ackermann_composite_growth : Prop := admissible_growth_conditions ackermann_composite

def conjecture_2_iterated_germ_extension : Prop := iterate_admissibility 0 fun G => good_function_structure_probabilistic_independence_bounds G → lift_chain_structure (iterated_99_composition^[2] G) (rational_point_bound_property G)

def conjecture_4a_iterate_admissibility_padic_matrix : Prop := iterate_admissibility 4 padic_matrix_existence

def conjecture_4b_iterate_admissibility_iterated_bound : Prop := iterate_admissibility 4 hydra_growth_complexity_bounds

def iterate_composition_bounds : Prop := iterate_admissibility 8 valuation_conductor_and_jacobian

def conjecture_9_iterate_admissibility : Prop := iterate_admissibility 9 pairwise_property

def iterate_nine_bound : Prop := iterate_admissibility 10 multivariate_height_bound_height_bounds_transfer

def iterate_lift_from_bound : Prop := iterate_admissibility 10 pair_height_bound_height_bounds_transfer

def prop_a_shift_difference_iterate_admissibility : Prop := iterate_admissibility 10 shift_difference_property

def prop_b_height_bound_additive_error_iterate_admissibility : Prop := iterate_admissibility 10 fun G => parametrized_height_bounds.height_bound_with_additive_error G G

def prop_c_finiteness_special_set_iterate_admissibility : Prop := iterate_admissibility 1 finiteness_of_special_set

def prop_d_polynomial_root_preservation_iterate_admissibility : Prop := iterate_admissibility 1 polynomial_root_preservation

def prop_e_minpoly_degree_bound_iterate_admissibility : Prop := iterate_admissibility 1 approximability_minpoly

def prop_f_iterate_admissibility_valuation_lower_bound : Prop := iterate_admissibility 1 valuation_lower_bound_approximation_derivation_extension

def prop_g_iterate_admissibility_number_field_linear_dependence : Prop := iterate_admissibility 1 number_field_linear_dependence_bound

def prop_h_iterate_admissibility_algebraic_dependence_height : Prop := iterate_admissibility 1 algebraic_dependence_height_bound_height_bound_descent_and_lift

def iterate_growth_preservation : Prop := iterate_admissibility 1 valuation_height_transfer

def monotone_degree_bound_for_iterates : Prop := ∀ (d : ℕ) (e C e' C' : ℕ → ℕ), (∀ n, e n ≤ e' n) → (∀ n, C n ≤ C' n) →
  elimination_height_bounds.height_bound_condition_elimination_height_bounds d e C → elimination_height_bounds.height_bound_condition_elimination_height_bounds d e' C'

def degree_monotonicity_and_quadratic_forms : Prop := parametrized_height_bounds.lift_preserves_height_bound_additive

def computability_of_iterated_ackermann_composition : Prop := Computable iterated_ackermann_composition

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
