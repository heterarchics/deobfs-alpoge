import Proofs.diophantine_tower_degree
import Proofs.single_sequence_growth_bounds

namespace bounded_height_framework_2.tower_growth_bound_functions
open valuation_height_bounds_3

def tower_growth_function_tower_growth_bound_functions (d n : ℕ) : ℕ := 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2)

theorem bound_function_identity_1 : helper_C_seven_times_plus_seventy_two tower_growth_function_tower_growth_bound_functions =
    fun d m => 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72 := by
  funext d m
  rw [helper_C_seven_times_plus_seventy_two, tower_growth_function_tower_growth_bound_functions, linear_formula_36m40, add_assoc (36 * m)]

theorem bound_function_identity_2 : helper_C_two_times_plus_fifteen tower_growth_function_tower_growth_bound_functions =
    fun d m => 2 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (3 * m + 9) ^ 2) + 15 := by
  funext d m
  rw [helper_C_two_times_plus_fifteen, tower_growth_function_tower_growth_bound_functions, linear_formula_3m7, add_assoc (3 * m)]

theorem approximation_property_of_growth_function (d t : ℕ) : diophantine_approximation_height_bounds.height_bound_property_diophantine_approximation_height_bounds d (1 / ((t : ℝ) + 1)) (tower_growth_function_tower_growth_bound_functions d t) := by
  rw [tower_growth_function_tower_growth_bound_functions]
  exact witt_vector_valuation_filtration.diophantine_approximation_bound_witt_vector_valuation_filtration_3_4 d t

theorem explicit_height_bound_theorem : ∀ C, (C = fun d m : ℕ => 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72) →
    faltings_height_bound_C C ∧ conductor_height_bound_C C ∧ minimal_discriminant_height_bound_C C := fun C hC => by
  rw [hC, ← bound_function_identity_1]
  exact ⟨(double_sequence_growth_result_b _ approximation_property_of_growth_function).1, (double_sequence_growth_result_b _ approximation_property_of_growth_function).2,
    (bounded_function_yields_two_properties_valuation_height_bounds_5_2 _ approximation_property_of_growth_function).1⟩

theorem bound_function_property_single :
    szpiro_height_bound_with_normalized_discriminant_term fun d m => 2 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (3 * m + 9) ^ 2) + 15 := by
  rw [← bound_function_identity_2]
  exact (bounded_function_yields_two_properties_valuation_height_bounds_5_2 _ approximation_property_of_growth_function).2

end bounded_height_framework_2.tower_growth_bound_functions
