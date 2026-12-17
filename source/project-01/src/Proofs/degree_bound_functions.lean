module
public import Mathlib

@[expose] public section

namespace bounded_height_framework_2.diophantine_approximation_bounds_2.height_and_lattice_definitions

def two_d_times_d_plus_one (d : ℕ) : ℕ := 2 * d * (d + 1)

def exp_poly_linear_combo (C : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ := fun n _ d => 2 ^ n * n + n ^ 2 + n * C d

def six_times_product_bound (n R d : ℕ) : ℕ := 6 * ((n + 1) ^ 2 * (d + 1) ^ 2 * (R ^ n + d + 2))

def cubic_exp_bound (C₃ : ℕ → ℕ → ℕ → ℕ) (n R d : ℕ) : ℕ :=
  n * C₃ n R d + 16 * (R ^ n + 1) * 2 ^ n * (n + 1) ^ 3

def two_d_plus_two (d : ℕ) : ℕ := 2 * d + 2

def factorial_quadratic_bound (d : ℕ) : ℕ := 2 * d.factorial ^ 2 + 2 * d.factorial * d ^ 2 * (d + 2)

end bounded_height_framework_2.diophantine_approximation_bounds_2.height_and_lattice_definitions
