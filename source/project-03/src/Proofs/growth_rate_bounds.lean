module
public import Proofs.case_sum_injections
public import Proofs.teichmuller_witt_construction

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

def growth_rate_bound_height_and_lattice_definitions (N t : ℕ) : ℕ := 24 * N * (N + 1) * (t + 1)
def squared_growth_rate_bound (N t : ℕ) : ℕ := growth_rate_bound_height_and_lattice_definitions N t ^ 2
def log_bound_height_and_lattice_definitions (N q : ℕ) : ℕ := Nat.log 2 (8 * (q + 1) * N) + 1
def linear_bound_height_and_lattice_definitions (N q : ℕ) : ℕ := N + (log_bound_height_and_lattice_definitions N q + 1) * N + log_bound_height_and_lattice_definitions N q
def offset_bound_height_and_lattice_definitions (N q : ℕ) : ℕ := log_bound_height_and_lattice_definitions N q + 2 * linear_bound_height_and_lattice_definitions N q + 4
def scaled_offset (N q t : ℕ) : ℕ := 16 * N * offset_bound_height_and_lattice_definitions N q * (t + 1)
def power_of_four_bound (N q t : ℕ) : ℕ := 4 ^ ((scaled_offset N q t + 3 + log_bound_height_and_lattice_definitions N q + 1) / 2) - 1
def quadratic_form_height_and_lattice_definitions (N q d t : ℕ) : ℕ := 2 * d * N ^ 2 * (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q) + 1
def cubic_expression (N q d t : ℕ) : ℕ := (4 * power_of_four_bound N q t + 1) * (power_of_four_bound N q t + 1) * (squared_growth_rate_bound N t + 1) + 8 * quadratic_form_height_and_lattice_definitions N q d t + 5
def linear_in_d_bound (N q d t : ℕ) : ℕ := d * ((power_of_four_bound N q t + 1) * N * (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q) + 1)
def scaled_cubic (N q d t : ℕ) : ℕ := N * (scaled_offset N q t + offset_bound_height_and_lattice_definitions N q) * cubic_expression N q d t
def sum_adjusted_bound (N q t : ℕ) (g : index_type_q_r N q (squared_growth_rate_bound N t)) : ℕ :=
  scaled_offset N q t * ((∑ i, (g.2 i : ℕ)) - 1) - offset_bound_height_and_lattice_definitions N q
def triple_product_height_and_lattice_definitions (N q t : ℕ) : ℕ := scaled_offset N q t * N * squared_growth_rate_bound N t
def auxiliary_degree_composition (N q d t : ℕ) : ℕ := auxiliary_degree_bound_height_and_lattice_definitions (power_of_four_bound N q t) (scaled_cubic N q d t)
def recursive_step_base (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * cubic_expression N q d t * (2 * quadratic_form_height_and_lattice_definitions N q d t * linear_in_d_bound N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t) + cubic_expression N q d t +
    2 * auxiliary_degree_composition N q d t * N)
def recursive_sequence_height_and_lattice_definitions (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * auxiliary_degree_composition N q d t
  | j + 2 => recursive_sequence_height_and_lattice_definitions N q d t u (j + 1) + auxiliary_degree_composition N q d t +
      (d - 1) * (4 * (recursive_sequence_height_and_lattice_definitions N q d t u (j + 1) + auxiliary_degree_composition N q d t) + 2 + recursive_step_base N q d t u)
def recurrence_term (N q d t u j : ℕ) : ℕ := 4 * (recursive_sequence_height_and_lattice_definitions N q d t u (j - 1) + auxiliary_degree_composition N q d t) + 2 + recursive_step_base N q d t u
def recursive_sequence_step (N q d t u : ℕ) : ℕ → ℕ
  | 0 => cubic_expression N q d t
  | j + 1 => recurrence_term N q d t u (j + 2)
def scaled_power_bound_height_and_lattice_definitions (N q t : ℕ) : ℕ := q * (squared_growth_rate_bound N t + 1) ^ N
def composite_bound_expression_height_and_lattice_definitions_2 (N q d t : ℕ) : ℕ :=
  4 * quadratic_form_height_and_lattice_definitions N q d t * linear_in_d_bound N q d t + 4 * quadratic_form_height_and_lattice_definitions N q d t + triple_product_height_and_lattice_definitions N q t * scaled_power_bound_height_and_lattice_definitions N q t * (8 * d * N + 8) + 4 * N + 4
def large_bound_to_eighth (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + power_of_four_bound N q t + squared_growth_rate_bound N t + quadratic_form_height_and_lattice_definitions N q d t + cubic_expression N q d t + linear_in_d_bound N q d t + triple_product_height_and_lattice_definitions N q t +
    scaled_cubic N q d t + auxiliary_degree_composition N q d t + recursive_step_base N q d t u + recursive_sequence_height_and_lattice_definitions N q d t u (d + 1) + recurrence_term N q d t u (d + 1) +
    composite_bound_expression_height_and_lattice_definitions_2 N q d t + scaled_power_bound_height_and_lattice_definitions N q t + 10) ^ 8

def case_split_real_bound (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) : case_sum_type N q d (squared_growth_rate_bound N t) → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * quadratic_form_height_and_lattice_definitions N q d t + 1 / (2 * linear_in_d_bound N q d t)
  | .inr (.inr (.inl (ρ, i, _))) => 2 * quadratic_form_height_and_lattice_definitions N q d t + c ρ i + 1 / (2 * linear_in_d_bound N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * quadratic_form_height_and_lattice_definitions N q d t - (scaled_offset N q t * ∑ i, c ρ i + N * offset_bound_height_and_lattice_definitions N q) + 1 / (2 * linear_in_d_bound N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * quadratic_form_height_and_lattice_definitions N q d t : ℝ), (2 * quadratic_form_height_and_lattice_definitions N q d t + 1 / (2 * linear_in_d_bound N q d t)) * linear_in_d_bound N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t,
      composite_bound_expression_height_and_lattice_definitions_2 N q d t, (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N, composite_bound_expression_height_and_lattice_definitions_2 N q d t, composite_bound_expression_height_and_lattice_definitions_2 N q d t] : Fin 8 → ℝ) k
  | _ => composite_bound_expression_height_and_lattice_definitions_2 N q d t

def recursive_real_sequence_height_and_lattice_definitions (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * quadratic_form_height_and_lattice_definitions N q d t * linear_in_d_bound N q d t + quadratic_form_height_and_lattice_definitions N q d t + 1) * cubic_expression N q d t
  | j + 1 => d * (cubic_expression N q d t * ((2 * quadratic_form_height_and_lattice_definitions N q d t + 1 / (2 * linear_in_d_bound N q d t)) * linear_in_d_bound N q d t + 2 * quadratic_form_height_and_lattice_definitions N q d t) +
      auxiliary_degree_composition N q d t * N) + (1 + 1 / (4 * d)) * h' * recursive_sequence_height_and_lattice_definitions N q d t u (j + 2)

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
