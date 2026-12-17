module
public import Proofs.squarefree_number_gaps
public import Proofs.radical_abc_bound

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density

open diophantine_approximation_height_bounds valuation_height_bounds_4

def prime_exact_fib_divisor (p n : ℕ) : Prop :=
  p.Prime ∧ p ∣ Nat.fib n ∧ ¬ p ^ 2 ∣ Nat.fib n ∧ ∀ m : ℕ, 1 ≤ m → m < n → ¬ p ∣ Nat.fib m

def positive_density_fibonacci_primes : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    c * Real.log X ≤
      ({p : ℕ | p ≤ X ∧ p.Prime ∧ p ≠ 5 ∧ ¬ p ^ 2 ∣ Nat.fib (neighbor_of_five_residue p)}.ncard : ℝ)

def fibonacci_adjoin_root : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    (Nat.fib p : ZMod p) = 5 ^ (p / 2) ∧ 2 * (Nat.fib (p + 1) : ZMod p) = 1 + 5 ^ (p / 2)

def legendre_symbol_five : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → ((5 : ZMod p) ^ (p / 2) = 1 ↔ p % 5 = 1 ∨ p % 5 = 4)

def prime_divides_fib_rank : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ Nat.fib (neighbor_of_five_residue p)

def prime_nonzero_in_zmod : Prop := fibonacci_adjoin_root → legendre_symbol_five → prime_divides_fib_rank

def fib_mul_congruence : Prop :=
  ∀ n k : ℕ, 1 ≤ k →
    (Nat.fib (n * k) : ℤ) ≡ k * Nat.fib n * Nat.fib (n + 1) ^ (k - 1) [ZMOD (Nat.fib n : ℤ) ^ 2]

def no_square_division_under_coprime_mult : Prop :=
  ∀ p n k : ℕ, p.Prime → p ∣ Nat.fib n → ¬ p ^ 2 ∣ Nat.fib n → ¬ p ∣ k → ¬ p ^ 2 ∣ Nat.fib (n * k)

def congruence_implies_no_square_division : Prop := fib_mul_congruence → no_square_division_under_coprime_mult

def exact_divisor_not_square_divides_fib_rank_squarefree_gap_density_2 : Prop :=
  prime_divides_fib_rank → no_square_division_under_coprime_mult →
    ∀ p n : ℕ, p ≠ 2 → p ≠ 5 → prime_exact_fib_divisor p n → ¬ p ^ 2 ∣ Nat.fib (neighbor_of_five_residue p)

def radical_subpolynomial_growth : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    ((Nat.fib n / squarefree_kernel (Nat.fib n) : ℕ) : ℝ) ≤ C * (Nat.fib n : ℝ) ^ ε

def subpolynomial_radical_chain : Prop :=
  perfect_power_bound → (∀ ε : ℝ, 0 < ε → ∃ K, fibonacci_square_bound ε K) → radical_subpolynomial_growth

def radical_lower_bound_product : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∀ p : ℕ, ¬ prime_exact_fib_divisor p n) →
    squarefree_kernel (Nat.fib n) ≤ ∏ l ∈ n.primeFactors, Nat.fib (n / l)

def inverse_squares_sum_bounds : Prop :=
  ∀ N : ℕ,
    ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (7 / 8 : ℝ) ≤ ∑ l ∈ n.primeFactors, (1 / l : ℝ)}.ncard : ℝ) ≤
      16 / 21 * N

def golden_ratio_fibonacci_bounds : Prop :=
  ∀ n : ℕ, 1 ≤ n → ((1 + Real.sqrt 5) / 2) ^ n ≤ 3 * (Nat.fib n : ℝ) ∧
    (Nat.fib n : ℝ) ≤ ((1 + Real.sqrt 5) / 2) ^ n

def positive_density_exact_divisor_primes : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    c * N ≤ ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ prime_exact_fib_divisor p n}.ncard : ℝ)

def conditional_main_result_prop : Prop :=
  radical_subpolynomial_growth → radical_lower_bound_product → inverse_squares_sum_bounds → golden_ratio_fibonacci_bounds →
    positive_density_exact_divisor_primes

def conditional_fibonacci_result_prop : Prop :=
  positive_density_exact_divisor_primes →
    (∀ p n : ℕ, p ≠ 2 → p ≠ 5 → prime_exact_fib_divisor p n → ¬ p ^ 2 ∣ Nat.fib (neighbor_of_five_residue p)) →
      golden_ratio_fibonacci_bounds → positive_density_fibonacci_primes

end bounded_height_framework.squarefree_gap_density
