import Proofs.bad_set_cardinality_bound

section

namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
open witt_vector_height_assembly.step_finite_decomposition witt_vector_height_assembly.hensel_lift_transcendence

def bounding_exponent (a g : ℕ) : ℕ := (a + g + 2) ^ (6 * a + 50)

def chain_of_upper_bounds : Prop := ∀ a g N s' W D l' : ℕ, N ≤ a → s' ≤ a → W ≤ a ^ 3 → D ≤ W → l' ≤ D →
  2 * g + bad_set_cardinality_bound N s' W ≤ bounding_exponent a g ∧ height_bound_expression_height_bound_main_4 N g W D l' ≤ bounding_exponent a g ∧
    2 * (combined_degree_bound_height_bound_main_4 N g W D l' + 1) * (bad_set_cardinality_bound N s' W * height_bound_expression_height_bound_main_4 N g W D l' + 1) ≤ bounding_exponent a g ∧
    degree_bound_formula_height_bound_main_4 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ bounding_exponent a g ∧ 4 * (W + 1) * (D + l' + N + 2) ≤
        bounding_exponent a g ∧
    bounding_exponent a g ≤ tower_growth_function_number_field_approximation_and_witt_vectors a g

def jacobian_nonzero_bounds : Prop := lattice_solution_property → absolute_value_and_determinant_bounds → matrix_sum_elim → problem_data_encoding →
  transfer_solution_prop → chain_of_upper_bounds → degree_bound_transfer_hensel_lift_transcendence

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
