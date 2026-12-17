import Proofs.bounded_height_framework

namespace bounded_height_framework.E.witt_approximation_core

def four_power_bound (b l : ℕ) : ℕ := 4 ^ ((l + b + 1) / 2) - 1

def triangular_number_times_two (N : ℕ) : ℕ := (N + 1) * N

def iterate_triangular_product (S N : ℕ) : ℕ := triangular_number_times_two^[S] N

def constant_six : ℕ := 6

def constant_twenty_two : ℕ := 22

def derived_natural_number : ℕ := constant_six + 1 + 2 * constant_twenty_two

def var_six : ℕ := derived_natural_number + 3

def four_power_bound_at_base (l : ℕ) : ℕ := four_power_bound constant_six l

end bounded_height_framework.E.witt_approximation_core
