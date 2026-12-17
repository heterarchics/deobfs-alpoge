import Proofs.diophantine_auxiliary_bounds

section

namespace multivariate_polynomial_homogeneous.liouville_witt_cardinality
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2

def bound_exponent_liouville_witt_cardinality (S N : ℕ) : ℕ := (N + S + 4) ^ (2 * S + 2)

def total_bound_liouville_witt_cardinality (n d t : ℕ) : ℕ := bound_exponent_liouville_witt_cardinality (2 * (n - 1)) (aux_32ndt n d t) + aux_d1n2 n d t + 4 * n

def compute_index_n_d_t (n d t : ℕ) : ℕ := 6 * total_bound_liouville_witt_cardinality n d t + aux_32ndt n d t + 8 * (d + 2)

def apply_B_to_index (B : ℕ → ℕ) (n d t : ℕ) : ℕ :=
  aux_c_d (aux_j0qk (B (compute_index_n_d_t n d t)) (B (compute_index_n_d_t n d t)) (compute_index_n_d_t n d t)) d

def admissible_bound_existence (k : ℕ → ℕ → ℕ → ℕ) (adm : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ : ℕ, parameter_constraints_diophantine_approximation_bounds_3_3 n d (k n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      main_property_diophantine_approximation_bounds_3_2 n d (k n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1))

end multivariate_polynomial_homogeneous.liouville_witt_cardinality
