import Proofs.monotone_bounded_height

namespace bounded_height_framework.E.witt_approximation_core

def power_bound_formula (b l : ℕ) : ℕ := 4 ^ ((l + b + 1) / 2) - 1
def base_parameter_b : ℕ := 6
def geometric_decay_term_power_sum_bounds : ℕ := 22
def combined_param : ℕ := base_parameter_b + 1 + 2 * geometric_decay_term_power_sum_bounds
def final_param : ℕ := combined_param + 3
def four_power_bound_at_base (l : ℕ) : ℕ := power_bound_formula base_parameter_b l

end bounded_height_framework.E.witt_approximation_core
