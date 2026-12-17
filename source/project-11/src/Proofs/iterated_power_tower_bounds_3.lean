import Proofs.separation_variable_elimination
import Proofs.number_field_counting_bounds_2

section

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy _root_.diophantine_approximation_height_bounds bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.number_field_counting_bounds minimal_poly_height_bounds.number_field_counting_bounds_2

def bound_function_d_g (d g : ℕ) : ℕ := sub_fin_succ 5 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)

def bound_properties_conjunction : Prop := ramification_counting bound_function_d_g ∧
  fixed_discriminant_counting bound_function_d_g ∧ discriminant_bound_counting bound_function_d_g ∧ index_restricted_counting bound_function_d_g ∧
      class_group_torsion_bound_number_field_counting_bounds_3 fun d l g => bound_function_d_g ((d + 1) * l) g

def bound_function_n_c_g (n c g : ℕ) : ℕ := sub_fin_succ 4 (10 ^ 7 * (2 ^ (n + 4) ^ 4 * (c + g + 1)) ^ 6)

def second_bound_properties : Prop :=
  minpoly_coefficient_bounds → extended_family_existence → minpoly_coeff_bound_condition → finite_set_cardinality_hypothesis →
      number_field_counting_bounds_2.cardinality_bound_property_number_field_counting_bounds_2 bound_function_n_c_g

def bound_comparison_properties : Prop := (∀ d g, adjusted_genus_parameter (number_field_counting_bounds_2.exponent_bound_formula_number_field_counting_bounds_2 number_field_counting_bounds_2.degree_shift_formula
    bound_function_n_c_g) d g ≤
  bound_function_d_g d g) ∧ ∀ d l g, derived_counting_constant bound_function_d_g d l g ≤ bound_function_d_g ((d + 1) * l) g

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
