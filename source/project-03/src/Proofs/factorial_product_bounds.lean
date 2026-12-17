import Proofs.complexity_bound_genus

namespace matrix_quadratic_forms

open multivariable_power_series_bounds

def four_times_factorial_power_bound (g : ℕ) : ℕ := 4 * def_factorial_power_bound g

def composite_bound_g_M (g M : ℕ) : ℕ := exponential_bound_multivariable_power_series_bounds (complexity_bound_gN g M) 8 (4 * (g + 1)) (4 ^ g)

def exponential_product_bound_matrix_quadratic_forms (g M : ℕ) : ℕ := auxiliary_degree_bound_multivariable_power_series_bounds (composite_bound_g_M g M) ^ (4 * M ^ 2) *
  (M ^ (8 * (g + 1))) ^ (complexity_bound_B (composite_bound_g_M g M) * (4 * M ^ 2) * 4 ^ g)

def factorial_of_bound (g M : ℕ) : ℕ := (exponential_product_bound_matrix_quadratic_forms g M).factorial

end matrix_quadratic_forms
