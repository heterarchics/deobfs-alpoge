module
public import Proofs.binomial_product_bound

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

def exponential_bound_base_equal_sums_powers_main (T : ℕ → ℕ → ℕ) (d H j : ℕ) : ℕ := 3 ^ (d * T (d + 1) j * (1 + H))

def factorial_shifted_bound (T : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ :=
  exponential_bound_base_equal_sums_powers_main T k (Nat.factorial (k + 1)) j + 1

def quadratic_coefficient_bound_equal_sums_powers_main (c : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ := c k (2 * j + 1) ^ 2 * (k + 1) ^ (2 * k)

def composed_quadratic_bound (T : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ :=
  quadratic_coefficient_bound_equal_sums_powers_main (factorial_shifted_bound T) k j

def scaled_linear_bound_equal_sums_powers_main (R : ℕ → ℕ → ℕ → ℕ) (d H j : ℕ) : ℕ := (d + 1) * H * R d H j

def composed_scaled_bound (T : ℕ → ℕ → ℕ) (d H j : ℕ) : ℕ := scaled_linear_bound_equal_sums_powers_main (exponential_bound_base_equal_sums_powers_main T) d H j

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
