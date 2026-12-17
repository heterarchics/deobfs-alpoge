import Proofs.constraint_polynomial_system
import Proofs.growth_rate_bounds

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

def base_dim_64 (N t : ℕ) : ℕ := 64 * N * (t + 1)
def squared_base_times_linear_param (N q t : ℕ) : ℕ := base_dim_64 N t ^ 2 * (2 * log_bound_height_and_lattice_definitions N q) - 1
def linear_in_derived_param (N q t : ℕ) : ℕ := 48 * N * (squared_base_times_linear_param N q t + 1) * (t + 1)
def cubic_expansion_param (N q d t : ℕ) : ℕ := (4 * squared_base_times_linear_param N q t + 4) * (squared_base_times_linear_param N q t + 1) * (linear_in_derived_param N q t + 1) + 8 * quadratic_form_height_and_lattice_definitions N
    q d t + 5
def scaled_product_param (N q d t : ℕ) : ℕ := d * ((squared_base_times_linear_param N q t + 1) * N * (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q) + 1)
def triple_product_param (N q d t : ℕ) : ℕ := N * (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q) * cubic_expansion_param N q d t
def diff_times_count (N q t : ℕ) : ℕ := (linear_in_derived_param N q t - squared_base_times_linear_param N q t) * scaled_offset N q t
def count_times_N_times_f (N q t : ℕ) : ℕ := scaled_offset N q t * N * linear_in_derived_param N q t
def composite_bound_function_witt_vector_filtration_2 (N q d t : ℕ) : ℕ := degree_bound_base (squared_base_times_linear_param N q t) (triple_product_param N q d t)
def energy_coefficient (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * cubic_expansion_param N q d t * (2 * quadratic_form_height_and_lattice_definitions N q d t * scaled_product_param N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t) + cubic_expansion_param
      N q d t +
    2 * composite_bound_function_witt_vector_filtration_2 N q d t * N)
def recursive_sequence_bound_witt_vector_filtration_2 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * composite_bound_function_witt_vector_filtration_2 N q d t
  | j + 2 => recursive_sequence_bound_witt_vector_filtration_2 N q d t u (j + 1) + composite_bound_function_witt_vector_filtration_2 N q d t +
      (d - 1) * (4 * (recursive_sequence_bound_witt_vector_filtration_2 N q d t u (j + 1) + composite_bound_function_witt_vector_filtration_2 N q d t) + 2 + energy_coefficient N q d t u)
def step_increment_witt_vector_filtration_2 (N q d t u j : ℕ) : ℕ := 4 * (recursive_sequence_bound_witt_vector_filtration_2 N q d t u (j - 1) + composite_bound_function_witt_vector_filtration_2 N q d t) + 2 + energy_coefficient N q d t u
def secondary_sequence_with_step (N q d t u : ℕ) : ℕ → ℕ
  | 0 => cubic_expansion_param N q d t
  | j + 1 => step_increment_witt_vector_filtration_2 N q d t u (j + 2)
def q_times_N (N q _t : ℕ) : ℕ := q * N
def eight_N_f_t_plus_one (N q t : ℕ) : ℕ := 8 * N * linear_in_derived_param N q t * (t + 1)
def composite_bound_expression_witt_vector_filtration_2 (N q d t : ℕ) : ℕ :=
  4 * quadratic_form_height_and_lattice_definitions N q d t * scaled_product_param N q d t + 4 * quadratic_form_height_and_lattice_definitions N q d t + count_times_N_times_f N q t * q_times_N N q t * (8 * d * N + 8) +
      4 * N + 4
def grand_bound_to_the_eight (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + squared_base_times_linear_param N q t + linear_in_derived_param N q t + quadratic_form_height_and_lattice_definitions N q d t + cubic_expansion_param N q d t + scaled_product_param N q d t + count_times_N_times_f N q t +
    triple_product_param N q d t + composite_bound_function_witt_vector_filtration_2 N q d t + energy_coefficient N q d t u + recursive_sequence_bound_witt_vector_filtration_2 N q d t u (d + 1) + step_increment_witt_vector_filtration_2 N q d t u (d + 1) +
    composite_bound_expression_witt_vector_filtration_2 N q d t + q_times_N N q t + 10) ^ 8

def node_weight_assignment (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) : index_type_injections N q d → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * quadratic_form_height_and_lattice_definitions N q d t + 1 / (2 * scaled_product_param N q d t)
  | .inr (.inr (.inl (ρ, i, _))) => 2 * quadratic_form_height_and_lattice_definitions N q d t + c ρ i + 1 / (2 * scaled_product_param N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * quadratic_form_height_and_lattice_definitions N q d t - (scaled_offset N q t * ∑ i, c ρ i + N * offset_bound_height_and_lattice_definitions N q) + 1 / (2 * scaled_product_param N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * quadratic_form_height_and_lattice_definitions N q d t : ℝ), (2 * quadratic_form_height_and_lattice_definitions N q d t + 1 / (2 * scaled_product_param N q d t)) * scaled_product_param N q d t + 2 * quadratic_form_height_and_lattice_definitions
        N q d t,
      composite_bound_expression_witt_vector_filtration_2 N q d t, (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N, composite_bound_expression_witt_vector_filtration_2 N q d t, composite_bound_expression_witt_vector_filtration_2 N q d t] :
                                                          Fin 8 → ℝ) k
  | _ => composite_bound_expression_witt_vector_filtration_2 N q d t

def weighted_sum_sequence (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * quadratic_form_height_and_lattice_definitions N q d t * scaled_product_param N q d t + quadratic_form_height_and_lattice_definitions N q d t + 1) * cubic_expansion_param N q d t
  | j + 1 => d * (cubic_expansion_param N q d t * ((2 * quadratic_form_height_and_lattice_definitions N q d t + 1 / (2 * scaled_product_param N q d t)) * scaled_product_param N q d t + 2 * quadratic_form_height_and_lattice_definitions N
      q d t) +
      composite_bound_function_witt_vector_filtration_2 N q d t * N) + (1 + 1 / (4 * d)) * h' * recursive_sequence_bound_witt_vector_filtration_2 N q d t u (j + 2)

theorem diff_bound_by_product {N : ℕ} (q t : ℕ) (hN : 1 ≤ N) : diff_times_count N q t ≤ count_times_N_times_f N q t :=
  (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans <| (mul_comm _ _).trans_le <|
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hN)

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
