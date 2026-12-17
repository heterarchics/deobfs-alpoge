module
public import Proofs.index_type_constructions

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

def eight_n_t_plus_one (N t : ℕ) : ℕ := 8 * N * (t + 1) + 1
def log_two_bound (N q : ℕ) : ℕ := 2 * (Nat.log 2 (q * N) + 4)
def scaled_square_minus_one (N q t : ℕ) : ℕ := eight_n_t_plus_one N t ^ 2 * log_two_bound N q - 1
def scaled_square_minus_linear_minus_one (N q t : ℕ) : ℕ := eight_n_t_plus_one N t ^ 2 * log_two_bound N q - eight_n_t_plus_one N t * log_two_bound N q - 1
def triple_linear_plus_one (N q t : ℕ) : ℕ := 3 * eight_n_t_plus_one N t * log_two_bound N q + 1
def double_d_n2_sum_plus_one (N q d t : ℕ) : ℕ := 2 * d * N ^ 2 * (scaled_square_minus_linear_minus_one N q t + triple_linear_plus_one N q t) + 1
def quadruple_a_plus_eight_b_plus_five (N q d t : ℕ) : ℕ := 4 * scaled_square_minus_one N q t + 8 * double_d_n2_sum_plus_one N q d t + 5
def d_n_times_sum_squared_plus_one (N q d t : ℕ) : ℕ := d * (N * (scaled_square_minus_linear_minus_one N q t + triple_linear_plus_one N q t) ^ 2 + 1)
def n_times_sum_times_combined (N q d t : ℕ) : ℕ := N * (scaled_square_minus_linear_minus_one N q t + triple_linear_plus_one N q t) * quadruple_a_plus_eight_b_plus_five N q d t
def count_bound_formula (N q t : ℕ) : ℕ := 16 * N * scaled_square_minus_one N q t * (t + 1)
def difference_times_scaled_square (N q t : ℕ) : ℕ := (count_bound_formula N q t - scaled_square_minus_one N q t) * scaled_square_minus_linear_minus_one N q t
def power_plus_linear_term (N q d t : ℕ) : ℕ := (2 * n_times_sum_times_combined N q d t) ^ 4 ^ scaled_square_minus_one N q t + (scaled_square_minus_one N q t + 1) * n_times_sum_times_combined N q d t
def d_n_u_plus_one_times_complex (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * quadruple_a_plus_eight_b_plus_five N q d t * (2 * double_d_n2_sum_plus_one N q d t * d_n_times_sum_squared_plus_one N q d t + 2 * double_d_n2_sum_plus_one N q d t) + quadruple_a_plus_eight_b_plus_five N q d t +
    2 * power_plus_linear_term N q d t * N)
def recursive_sequence_j (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * power_plus_linear_term N q d t
  | j + 2 => recursive_sequence_j N q d t u (j + 1) + power_plus_linear_term N q d t +
      (d - 1) * (4 * (recursive_sequence_j N q d t u (j + 1) + power_plus_linear_term N q d t) + 2 + d_n_u_plus_one_times_complex N q d t u)
def step_increment_height_and_lattice_definitions (N q d t u j : ℕ) : ℕ := 4 * (recursive_sequence_j N q d t u (j - 1) + power_plus_linear_term N q d t) + 2 + d_n_u_plus_one_times_complex N q d t u
def shifted_sequence (N q d t u : ℕ) : ℕ → ℕ
  | 0 => quadruple_a_plus_eight_b_plus_five N q d t
  | j + 1 => step_increment_height_and_lattice_definitions N q d t u (j + 2)
def def_param_count (N q d t : ℕ) : ℕ :=
  4 * double_d_n2_sum_plus_one N q d t * d_n_times_sum_squared_plus_one N q d t + difference_times_scaled_square N q t * q * N + 4 * double_d_n2_sum_plus_one N q d t + 4 * N + 4
def scaled_k_pow8 (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + scaled_square_minus_one N q t + count_bound_formula N q t + double_d_n2_sum_plus_one N q d t + quadruple_a_plus_eight_b_plus_five N q d t + d_n_times_sum_squared_plus_one N q d t + difference_times_scaled_square N q t + n_times_sum_times_combined N q d t +
    power_plus_linear_term N q d t + d_n_u_plus_one_times_complex N q d t u + recursive_sequence_j N q d t u (d + 1) + step_increment_height_and_lattice_definitions N q d t u (d + 1) + def_param_count N q d t + 10) ^ 8

def def_height_map (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) : index_type_injections N q d → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * double_d_n2_sum_plus_one N q d t + 1 / (2 * d_n_times_sum_squared_plus_one N q d t)
  | .inr (.inr (.inl (ρ, i, _))) => 2 * double_d_n2_sum_plus_one N q d t + c ρ i + 1 / (2 * d_n_times_sum_squared_plus_one N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * double_d_n2_sum_plus_one N q d t - (scaled_square_minus_linear_minus_one N q t * ∑ i, c ρ i + N * triple_linear_plus_one N q t) + 1 / (2 * d_n_times_sum_squared_plus_one N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * double_d_n2_sum_plus_one N q d t : ℝ), (2 * double_d_n2_sum_plus_one N q d t + 1 / (2 * d_n_times_sum_squared_plus_one N q d t)) * d_n_times_sum_squared_plus_one N q d t + 2 * double_d_n2_sum_plus_one N q d t, def_param_count N q d t,
      (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N, def_param_count N q d t, def_param_count N q d t] : Fin 8 → ℝ) k
  | _ => def_param_count N q d t

def def_weight_sequence (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * double_d_n2_sum_plus_one N q d t * d_n_times_sum_squared_plus_one N q d t + double_d_n2_sum_plus_one N q d t + 1) * quadruple_a_plus_eight_b_plus_five N q d t
  | j + 1 => d * (quadruple_a_plus_eight_b_plus_five N q d t * ((2 * double_d_n2_sum_plus_one N q d t + 1 / (2 * d_n_times_sum_squared_plus_one N q d t)) * d_n_times_sum_squared_plus_one N q d t + 2 * double_d_n2_sum_plus_one N q d t) +
      power_plus_linear_term N q d t * N) + (1 + 1 / (4 * d)) * h' * recursive_sequence_j N q d t u (j + 2)

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
