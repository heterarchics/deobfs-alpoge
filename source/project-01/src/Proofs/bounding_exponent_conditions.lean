module
public import Proofs.bad_set_height_bound

@[expose] public section

namespace bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
open bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.One

def bounding_exponent (a g : ℕ) : ℕ := (a + g + 2) ^ (6 * a + 50)

def power_bound_inequalities_4 : Prop := ∀ a g N s' W D l' : ℕ, N ≤ a → s' ≤ a → W ≤ a ^ 3 → D ≤ W → l' ≤ D →
  2 * g + bad_set_cardinality_bound N s' W ≤ bounding_exponent a g ∧ height_bound_expression_height_bound_main_4 N g W D l' ≤ bounding_exponent a g ∧
    2 * (combined_degree_bound_height_bound_main_4 N g W D l' + 1) * (bad_set_cardinality_bound N s' W * height_bound_expression_height_bound_main_4 N g W D l' + 1) ≤ bounding_exponent a g ∧
    degree_bound_formula_height_bound_main_4 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ bounding_exponent a g ∧ 4 * (W + 1) * (D + l' + N + 2) ≤ bounding_exponent a g ∧
    bounding_exponent a g ≤ tower_growth_function_number_field_approximation_and_witt_vectors a g

def main_implication_11 : Prop := no_common_zero_property → main_bad_set_prop_height_bound_main_4 → matrix_sum_elim → problem_data_encoding → transfer_property_prop → power_bound_inequalities_4 →
  theorem_chain_two_field_jacobian_criterion_main

end bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
