module
public import Proofs.squarefree_number_gaps
public import Proofs.vojta_height_conjectures
public import Proofs.radical_abc_bound

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density

open diophantine_approximation_height_bounds valuation_height_bounds_4

def factorial_shift_lower_bound : Prop :=
  ∀ b : ℤ, b ≠ 0 → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    c * n * Real.log n ≤ largest_prime_factor ((Nat.factorial n : ℤ) + b).natAbs

def exponential_shift_lower_bound : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, b ≠ 0 → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    c * n ≤ largest_prime_factor ((a : ℤ) ^ n + b).natAbs

def radical_upper_bound_by_four_to_omega : Prop := ∀ m : ℕ, radical_diophantine_approximation_height_bounds m ≤ 4 ^ largest_prime_factor m

def stirling_inequality_squarefree_gap_density_3 : Prop :=
  ∀ n : ℕ, (n : ℝ) * Real.log n - n ≤ Real.log (Nat.factorial n)

def factorial_bounds : Prop :=
  radical_upper_bound_by_four_to_omega → stirling_inequality_squarefree_gap_density_3 → (∃ K, factorial_plus_b_bound 1 K) →
    factorial_shift_lower_bound

def exponential_shift_implication : Prop := radical_upper_bound_by_four_to_omega → lower_bound_largest_prime_factor_exponential → exponential_shift_lower_bound

end bounded_height_framework.squarefree_gap_density
