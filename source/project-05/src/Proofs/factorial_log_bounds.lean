module
public import Proofs.abc_height_properties
public import Proofs.factorial_shift_bounds_2
public import Proofs.factorial_partition_gap

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds valuation_height_bounds_4

open scoped Nat

def bound_K0_B (K₀ B : ℕ) : ℕ := B + 1 + 2400 * ((K₀ + 1) * B ^ 3) ^ 2

def bound_K0_a_B (K₀ a B : ℕ) : ℕ := B + 2 * ((K₀ + 1) * B ^ 3 * a ^ 2)

def power_one_plus_km (m k : ℕ) : ℕ := (1 + k * m) ^ k

def composite_bound_m_k_K0 (m k K₀ : ℕ) : ℕ :=
  (1 + power_one_plus_km m k) *
    ((K₀ + 1) ^ k * (power_one_plus_km m k * k ^ k) ^ (k + 1)) ^ k

def power_four (k : ℕ) : ℕ := 4 ^ ((k + 1) * k)

def composite_bound_m_k (m k K₀ : ℕ) : ℕ :=
  4 * composite_bound_m_k_K0 m k K₀ * power_four k ^ 2 + 2 * k ^ k

def sum_bound_K_m (K : ℕ → ℕ) (m : ℕ) : ℕ :=
  1 + ∑ k ∈ Finset.range (m + 2), composite_bound_m_k m k (K (k - 1))

def log_factorial_bound_property (N : ℕ → ℕ) : Prop :=
  ∀ b : ℤ, b ≠ 0 → ∀ n : ℕ, N b.natAbs ≤ n →
    (n : ℝ) * Real.log n ≤ 6 * (largest_prime_factor ((n ! : ℤ) + b).natAbs : ℝ)

def power_factorial_bound_property (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, b ≠ 0 → ∀ n : ℕ, N a b.natAbs ≤ n →
    n ≤ 8 * largest_prime_factor ((a : ℤ) ^ n + b).natAbs

def factorial_factor_gap_property (N : ℕ → ℕ) : Prop :=
  ∀ m n : ℕ, N m ≤ n → ∀ s : Finset ℕ, 2 ≤ s.card → ∏ a ∈ s, a = n ! →
    ∃ a ∈ s, ∃ b ∈ s, a + m < b

def shifted_product_factorial_bound (K : ℕ → ℕ) : Prop :=
  ∀ m k : ℕ, 2 ≤ k → ∀ D : Finset ℕ, D ⊆ Finset.range (m + 1) → D.card = k →
    ∀ x n : ℕ, 1 ≤ x → ∏ d ∈ D, (x + d) = n ! → n ≤ composite_bound_m_k m k (K (k - 1))

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
