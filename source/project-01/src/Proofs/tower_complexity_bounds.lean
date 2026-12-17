import Proofs.analytic_family_bounds
import Proofs.theta_series_quadratic_forms
import Proofs.empty_module_27

namespace matrix_quadratic_forms_2

open bounded_height_framework_2.gaussian_theta_transformations multivariable_power_series_bounds

def triangular_number_plus_one (g : ℕ) : ℕ := g * (g + 1) / 2 + 1

def complexity_bound_a (g : ℕ) : ℕ :=
  def_factorial_power_bound g + 2 * (2 * triangular_number_plus_one g).factorial * ((triangular_number_plus_one g).factorial * (triangular_number_plus_one g * 2 ^ triangular_number_plus_one g))

def complexity_bound_b (g e : ℕ) : ℕ := complexity_bound_a g + 512 * 4 ^ g * e * triangular_number_plus_one g * g ^ 2 * (g + 1).factorial

def tower_bound_b (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) + M ^ (2 * g * triangular_number_plus_one g) +
  4 * ((triangular_number_plus_one g + 1) * (M ^ 2 + 2 + 2 * g + (g + 1) ^ 2) + (triangular_number_plus_one g).factorial) +
  M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) +
  M ^ (8 * triangular_number_plus_one g) * ((triangular_number_plus_one g).factorial * (12 ^ (4 * (g + 1).factorial * g)) ^ triangular_number_plus_one g) ^ 4

def iterated_bound_composition (g M e : ℕ) : ℕ := auxiliary_height_coefficient (exponential_bound_multivariable_power_series_bounds (tower_bound_b g M) (4 * dimension_formula_g g) 0 (4 ^ g * e))

def aux_bound_sq (g N : ℕ) : ℕ := 2 * N ^ 2 * 4 ^ N ^ (2 * g)

def tower_bound_explicit_matrix_quadratic_forms (g M : ℕ) : ℕ :=
  aux_bound_sq g (M * ((g + 1) * ((g + 1) * M ^ 2) ^ g)) * (((g + 1) * M ^ 2) ^ g) ^ M ^ (2 * g)

end matrix_quadratic_forms_2
