module
public import Proofs.fibonacci_prime_divisibility
public import Proofs.abc_height_properties

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds valuation_height_bounds_4 bounded_height_framework.squarefree_gap_density

def k_squared_scaled (k : ℕ) : ℕ := (3600 * k) ^ 2

def C_linear_expression (C : ℕ) : ℕ := 27 * (48 * C + 101)

def power_of_two_composite (k : ℕ) : ℕ := 2 ^ (C_linear_expression (k_squared_scaled k) + 2)

def fib_ratio_bound_prop (C : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ((Nat.fib n / squarefree_kernel (Nat.fib n) : ℕ) : ℝ) ≤ (C : ℝ) * (Nat.fib n : ℝ) ^ (1 / 16 : ℝ)

def counting_lower_bound_special_prime_fib_divisors (N₀ : ℕ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N →
    (N : ℝ) ≤ 5 * ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ prime_exact_fib_divisor p n}.ncard : ℝ)

def log_prime_count_bound (c X₀ : ℕ) : Prop :=
  ∀ X : ℕ, X₀ ≤ X →
    Real.log X ≤
      (c : ℝ) * ({p : ℕ | p ≤ X ∧ p.Prime ∧ p ≠ 5 ∧ ¬ p ^ 2 ∣ Nat.fib (neighbor_of_five_residue p)}.ncard : ℝ)

def radical_quotient_bounds : Prop :=
  perfect_power_bound → ∀ k : ℕ, fibonacci_square_bound (1 / 64) k → fib_ratio_bound_prop (k_squared_scaled k)

def counting_bound_from_chain : Prop :=
  ∀ C : ℕ, fib_ratio_bound_prop C → radical_lower_bound_product → inverse_squares_sum_bounds → golden_ratio_fibonacci_bounds →
    counting_lower_bound_special_prime_fib_divisors (C_linear_expression C)

def fibonacci_index_uniqueness : Prop :=
  ∀ N₀ : ℕ, counting_lower_bound_special_prime_fib_divisors N₀ →
    (∀ p n : ℕ, p ≠ 2 → p ≠ 5 → prime_exact_fib_divisor p n → ¬ p ^ 2 ∣ Nat.fib (neighbor_of_five_residue p)) →
      golden_ratio_fibonacci_bounds → log_prime_count_bound 10 (2 ^ (N₀ + 2))

def primitive_recursive_power : Prop := Computable power_of_two_composite

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
