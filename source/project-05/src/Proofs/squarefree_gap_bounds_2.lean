module
public import Proofs.squarefree_gap_density_5
public import Proofs.binomial_product_bound

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

def cubic_form_sq_plus_one (c : ℕ → ℕ → ℕ) (k : ℕ) : ℕ := (4 ^ (60 * k) * c (60 * k) 1) ^ 2 + 1

def quadratic_bound_k (k : ℕ) : ℕ := (60 * k) ^ 2 + 100

def exponential_bound_k_equal_sums_powers_main (k : ℕ) : ℕ := 2 * quadratic_bound_k k ^ k + 5 * (1200 * k) ^ k

def squarefree_below_bound (z n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ^ 2 ∣ n

def minimal_squarefree_gap (z g m : ℕ) : Prop :=
  squarefree_below_bound z m ∧ squarefree_below_bound z (m + g) ∧
    ∀ i : ℕ, 1 ≤ i → i < g → ¬ squarefree_below_bound z (m + i)

def factorial_weighted_expression (g j : ℕ) : ℕ :=
  128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1 + g +
    8 * (j + 1) * Nat.factorial (8 * (g + 1) * (j + 1) + 1) ^ 2

def summation_upper_bound (a j : ℕ) : ℕ := 8 * 2 ^ (a + 3) * (2 * exponential_bound_k_equal_sums_powers_main (a + 2)) * (j + 1) + 1

def composite_arithmetic_expression (c : ℕ → ℕ → ℕ) (a j : ℕ) : ℕ :=
  8 * (j + 1) * cubic_form_sq_plus_one c (a + 2) ^ (a + 1) +
    ∑ g ∈ Finset.range (summation_upper_bound a j + 1),
      factorial_weighted_expression g (2 * (j + 1) * summation_upper_bound a j ^ (a + 1))

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
