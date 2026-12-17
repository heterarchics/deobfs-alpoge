module
public import Proofs.power_sum_injectivity

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

def nonzero_digit_count (g N : ℕ) : ℕ := ((Nat.digits g N).filter (· ≠ 0)).length

def bounded_digits_polynomial_bound : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k : ℕ, ∃ κ C : ℝ, ∀ N : ℕ, 0 < N → N.Coprime g →
    nonzero_digit_count g N ≤ k → (N : ℝ) ≤ C * (radical_diophantine_approximation_height_bounds N : ℝ) ^ κ

def hypothesis_implies_bounded_digits_bound : Prop := exists_bounded_coefficient_valuation_height_bounds_5 → bounded_digits_polynomial_bound

def bounded_digits_power_bound : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k : ℕ, ∃ Q : ℕ, ∀ N y q : ℕ, N.Coprime g → nonzero_digit_count g N ≤ k →
    2 ≤ y → N = y ^ q → q ≤ Q

def hypothesis_implies_power_bound : Prop := exists_bounded_coefficient_valuation_height_bounds_5 → bounded_digits_power_bound

def bounded_digits_large_prime_factor : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → N.Coprime g →
    nonzero_digit_count g N ≤ k → ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ c * Real.log N ≤ p

def hypothesis_implies_large_prime_factor : Prop := exists_bounded_coefficient_valuation_height_bounds_5 → bounded_digits_large_prime_factor

def base_g_digit_representation : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ N : ℕ, ∃ (E : Finset ℕ) (d : ℕ → ℕ), E.card = nonzero_digit_count g N ∧
    (∀ i ∈ E, 0 < d i ∧ d i < g) ∧ N = ∑ i ∈ E, d i * g ^ i

def digit_rep_implies_bounded_digits_bound : Prop := exists_bounded_coefficient_valuation_height_bounds_5 → base_g_digit_representation → bounded_digits_polynomial_bound

def bounded_digits_bound_implies_power_bound : Prop := bounded_digits_polynomial_bound → bounded_digits_power_bound

def bounded_digits_bound_implies_large_prime_factor : Prop := bounded_digits_polynomial_bound → bounded_digits_large_prime_factor

end valuation_height_bounds_4
