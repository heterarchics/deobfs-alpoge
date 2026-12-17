import Proofs.bounded_height_computation

namespace bounded_height_framework.E.witt_approximation_core

def power_bound_formula (b l : ℕ) : ℕ := 4 ^ ((l + b + 1) / 2) - 1
def next_n_formula (N : ℕ) : ℕ := (N + 1) * N
def iterate_next_n (S N : ℕ) : ℕ := next_n_formula^[S] N
def base_parameter_b : ℕ := 6
def geometric_decay_term_power_sum_bounds : ℕ := 22
def combined_param : ℕ := base_parameter_b + 1 + 2 * geometric_decay_term_power_sum_bounds
def Q_times_opaque_zero_le_J : ℕ := combined_param + 3
def specialized_power_bound (l : ℕ) : ℕ := power_bound_formula base_parameter_b l
def main_bound_power_sum_bounds (l : ℕ) : ℕ := iterate_next_n (2 * specialized_power_bound l) (2 * (8 * (specialized_power_bound l + 1) ^ 2 * (l + (combined_param + 2))))

theorem final_param_eq_54 : Q_times_opaque_zero_le_J = 54 := rfl

end bounded_height_framework.E.witt_approximation_core
