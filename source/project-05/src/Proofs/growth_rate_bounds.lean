module
public import Proofs.case_sum_injections
public import Proofs.teichmuller_witt_construction

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

def roth_subspace_kappa4_eq (N t : ℕ) : ℕ := 24 * N * (N + 1) * (t + 1)
def roth_subspace_kappa5_eq (N t : ℕ) : ℕ := roth_subspace_kappa4_eq N t ^ 2
def roth_subspace_kappa6_eq (N q : ℕ) : ℕ := Nat.log 2 (8 * (q + 1) * N) + 1
def roth_subspace_kappa7_eq (N q : ℕ) : ℕ := N + (roth_subspace_kappa6_eq N q + 1) * N + roth_subspace_kappa6_eq N q
def roth_subspace_kappa8_eq (N q : ℕ) : ℕ := roth_subspace_kappa6_eq N q + 2 * roth_subspace_kappa7_eq N q + 4
def scaled_offset (N q t : ℕ) : ℕ := 16 * N * roth_subspace_kappa8_eq N q * (t + 1)
def power_of_four_bound (N q t : ℕ) : ℕ := 4 ^ ((scaled_offset N q t + 3 + roth_subspace_kappa6_eq N q + 1) / 2) - 1
def roth_subspace_kappa11_eq (N q d t : ℕ) : ℕ := 2 * d * N ^ 2 * (scaled_offset N q t + roth_subspace_kappa8_eq N q) + 1
def cubic_expression (N q d t : ℕ) : ℕ := (4 * power_of_four_bound N q t + 1) * (power_of_four_bound N q t + 1) * (roth_subspace_kappa5_eq N t + 1) + 8 * roth_subspace_kappa11_eq N q d t + 5
def linear_in_d_bound (N q d t : ℕ) : ℕ := d * ((power_of_four_bound N q t + 1) * N * (scaled_offset N q t + roth_subspace_kappa8_eq N q) + 1)
def scaled_cubic (N q d t : ℕ) : ℕ := N * (scaled_offset N q t + roth_subspace_kappa8_eq N q) * cubic_expression N q d t
def sum_adjusted_bound (N q t : ℕ) (g : index_type_q_r N q (roth_subspace_kappa5_eq N t)) : ℕ :=
  scaled_offset N q t * ((∑ i, (g.2 i : ℕ)) - 1) - roth_subspace_kappa8_eq N q
def kappa15_eq_reference (N q t : ℕ) : ℕ := scaled_offset N q t * N * roth_subspace_kappa5_eq N t
def kappa16_eq_reference (N q d t : ℕ) : ℕ := roth_subspace_kappa2_eq (power_of_four_bound N q t) (scaled_cubic N q d t)
def recursive_step_base (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * cubic_expression N q d t * (2 * roth_subspace_kappa11_eq N q d t * linear_in_d_bound N q d t + 2 * roth_subspace_kappa11_eq N q d t) + cubic_expression N q d t +
    2 * kappa16_eq_reference N q d t * N)
def kappa18_eq_reference (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * kappa16_eq_reference N q d t
  | j + 2 => kappa18_eq_reference N q d t u (j + 1) + kappa16_eq_reference N q d t +
      (d - 1) * (4 * (kappa18_eq_reference N q d t u (j + 1) + kappa16_eq_reference N q d t) + 2 + recursive_step_base N q d t u)
def recurrence_term (N q d t u j : ℕ) : ℕ := 4 * (kappa18_eq_reference N q d t u (j - 1) + kappa16_eq_reference N q d t) + 2 + recursive_step_base N q d t u
def recursive_sequence_step (N q d t u : ℕ) : ℕ → ℕ
  | 0 => cubic_expression N q d t
  | j + 1 => recurrence_term N q d t u (j + 2)
def kappa20_eq_reference (N q t : ℕ) : ℕ := q * (roth_subspace_kappa5_eq N t + 1) ^ N
def kappa21_eq_reference (N q d t : ℕ) : ℕ :=
  4 * roth_subspace_kappa11_eq N q d t * linear_in_d_bound N q d t + 4 * roth_subspace_kappa11_eq N q d t + kappa15_eq_reference N q t * kappa20_eq_reference N q t * (8 * d * N + 8) + 4 * N + 4
def kappa22_eq_reference (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + power_of_four_bound N q t + roth_subspace_kappa5_eq N t + roth_subspace_kappa11_eq N q d t + cubic_expression N q d t + linear_in_d_bound N q d t + kappa15_eq_reference N q t +
    scaled_cubic N q d t + kappa16_eq_reference N q d t + recursive_step_base N q d t u + kappa18_eq_reference N q d t u (d + 1) + recurrence_term N q d t u (d + 1) +
    kappa21_eq_reference N q d t + kappa20_eq_reference N q t + 10) ^ 8

def case_split_real_bound (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) : case_sum_type N q d (roth_subspace_kappa5_eq N t) → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * roth_subspace_kappa11_eq N q d t + 1 / (2 * linear_in_d_bound N q d t)
  | .inr (.inr (.inl (ρ, i, _))) => 2 * roth_subspace_kappa11_eq N q d t + c ρ i + 1 / (2 * linear_in_d_bound N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * roth_subspace_kappa11_eq N q d t - (scaled_offset N q t * ∑ i, c ρ i + N * roth_subspace_kappa8_eq N q) + 1 / (2 * linear_in_d_bound N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * roth_subspace_kappa11_eq N q d t : ℝ), (2 * roth_subspace_kappa11_eq N q d t + 1 / (2 * linear_in_d_bound N q d t)) * linear_in_d_bound N q d t + 2 * roth_subspace_kappa11_eq N q d t,
      kappa21_eq_reference N q d t, (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N, kappa21_eq_reference N q d t, kappa21_eq_reference N q d t] : Fin 8 → ℝ) k
  | _ => kappa21_eq_reference N q d t

def recursive_real_sequence_height_and_lattice_definitions (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * roth_subspace_kappa11_eq N q d t * linear_in_d_bound N q d t + roth_subspace_kappa11_eq N q d t + 1) * cubic_expression N q d t
  | j + 1 => d * (cubic_expression N q d t * ((2 * roth_subspace_kappa11_eq N q d t + 1 / (2 * linear_in_d_bound N q d t)) * linear_in_d_bound N q d t + 2 * roth_subspace_kappa11_eq N q d t) +
      kappa16_eq_reference N q d t * N) + (1 + 1 / (4 * d)) * h' * kappa18_eq_reference N q d t u (j + 2)

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
