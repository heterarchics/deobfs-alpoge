module
public import Proofs.main_conjecture_consequences

@[expose] public section

namespace valuation_height_bounds_4.polynomial_bound_primitive_recursive
open diophantine_approximation_height_bounds

def bound_d_M (d M : ℕ) : ℕ := 2 * ((d + 1) * M) ^ (d + 1)

def composite_bound_polynomial_bound_primitive_recursive (K d M : ℕ) : ℕ :=
  bound_d_M d M + 3 * 256 ^ d + Nat.log 2 ((K ^ 2 * bound_d_M d M ^ 9) ^ d)

def tower_bound_polynomial_bound_primitive_recursive (K j : ℕ) : ℕ :=
  13 + 6 * Nat.log 2 K + (8 * (6 * (j + 1)) ^ (2 ^ (6 * (j + 1)) + 1)) ^ (6 * (j + 1))

def factorial_evaluation_bound (d : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (P : Polynomial ℤ) (M : ℕ), P.natDegree = d → (∀ i, |P.coeff i| ≤ (M : ℤ)) →
    ∀ (x : ℤ) (n : ℕ), P.eval x = (n.factorial : ℤ) → n ≤ B M ∧ |x| ≤ (M : ℤ) + n.factorial

def logarithm_bound_via_wieferisch_primes (c : ℕ) : Prop :=
  ∀ a X : ℕ, 2 ≤ a → Nat.log a X ≤ 5 * (((Finset.range (X + 1)).filter
    (fun p => p.Prime ∧ ¬ p ∣ a ∧ a ^ (p - 1) % p ^ 2 ≠ 1)).card + c)

def fibonacci_prime_divisor (c : ℕ) : Prop :=
  ∀ y n : ℕ, c + 10 * y ≤ n → ∃ p : ℕ, p.Prime ∧ y < p ∧ p ∣ Nat.fib n ∧ ¬ p ^ 2 ∣ Nat.fib n

def order_prime_lower_bound (N : ℕ → ℕ) : Prop :=
  ∀ a j n : ℕ, 2 ≤ a → N j ≤ n →
    ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ (n : ℝ) ^ (2 - 1 / ((j : ℝ) + 1)) ≤ p

def combined_hypothesis_polynomial_bound_primitive_recursive (K : ℕ → ℕ) : Prop :=
  (∀ e : ℕ, factorial_evaluation_bound (e + 2) (composite_bound_polynomial_bound_primitive_recursive (K (2 * e + 3)) (e + 2))) ∧
    logarithm_bound_via_wieferisch_primes (84 + 24 * Nat.log 2 (K 23)) ∧
    fibonacci_prime_divisor (80 + 8 * Nat.log 2 (K 5)) ∧
    order_prime_lower_bound (tower_bound_polynomial_bound_primitive_recursive (K 1))

def factorial_growth_bound_polynomial_bound_primitive_recursive : Prop :=
  ∀ n B T : ℕ, 1 ≤ T → n.factorial ≤ B * T ^ n → n ≤ 3 * T + Nat.log 2 B

def polynomial_evaluation_approximation : Prop :=
  ∀ (P : Polynomial ℤ) (e M : ℕ), P.natDegree = e + 2 → (∀ i, |P.coeff i| ≤ (M : ℤ)) → ∀ x : ℤ, x ≠ 0 →
    |((e + 2 : ℕ) : ℤ) ^ (e + 2) * P.coeff (e + 2) ^ (e + 1) * P.eval x -
        (((e + 2 : ℕ) : ℤ) * P.coeff (e + 2) * x + P.coeff (e + 1)) ^ (e + 2)| ≤
      (bound_d_M (e + 2) M : ℤ) * |x| ^ e

def polynomial_value_and_root_bound : Prop :=
  ∀ (P : Polynomial ℤ) (M : ℕ), 1 ≤ P.natDegree → (∀ i, |P.coeff i| ≤ (M : ℤ)) → ∀ x : ℤ,
    |P.eval x| ≤ (P.natDegree + 1) * M * max 1 |x| ^ P.natDegree ∧ |x| ≤ M + |P.eval x|

def main_conditional_result_polynomial_bound_primitive_recursive : Prop :=
  factorial_growth_bound_polynomial_bound_primitive_recursive → polynomial_evaluation_approximation → polynomial_value_and_root_bound → ∀ e K : ℕ,
    power_plus_factorial_bound (1 / (((2 * e + 3 : ℕ) : ℝ) + 1)) K →
      factorial_evaluation_bound (e + 2) (composite_bound_polynomial_bound_primitive_recursive K (e + 2))

def divisor_bound_23_condition_2 : Prop :=
  ∀ K : ℕ, digit_sum_bound (1 / (((23 : ℕ) : ℝ) + 1)) K → logarithm_bound_via_wieferisch_primes (84 + 24 * Nat.log 2 K)

def divisor_bound_5_condition : Prop :=
  ∀ K : ℕ, fibonacci_square_bound (1 / (((5 : ℕ) : ℝ) + 1)) K → fibonacci_prime_divisor (80 + 8 * Nat.log 2 K)

def divisor_power_bound : Prop :=
  ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → n.divisors.card ^ k ≤ k ^ (k * 2 ^ k) * n

def conditional_divisor_growth_polynomial_bound_primitive_recursive_2 : Prop :=
  divisor_power_bound → ∀ K : ℕ, power_plus_b_bound (1 / (((1 : ℕ) : ℝ) + 1)) K →
    order_prime_lower_bound (tower_bound_polynomial_bound_primitive_recursive K)

theorem main_composite_theorem_polynomial_bound_primitive_recursive (hG : factorial_growth_bound_polynomial_bound_primitive_recursive) (hD : polynomial_evaluation_approximation) (hV : polynomial_value_and_root_bound)
    (hF : main_conditional_result_polynomial_bound_primitive_recursive) (hW : divisor_bound_23_condition_2) (h_fiber_count : divisor_bound_5_condition)
    (hτ : divisor_power_bound) (hL : conditional_divisor_growth_polynomial_bound_primitive_recursive_2) {K : ℕ → ℕ}
    (hK : ∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) : combined_hypothesis_polynomial_bound_primitive_recursive K := by
  have hpos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hcf (n : ℕ) : abc_conjecture_for_triples (1 / ((n : ℝ) + 1)) (K n) :=
    alias_main_radical_bound radical_submultiplicative_properties_bundle _ _ (hpos n) (hK n)
  have house_one_le_one_house_function_and_theta_polynomials (n : ℕ) : (1 : ℝ) ≤ K n := by
    rcases Nat.eq_zero_or_pos (K n) with h | h
    · have := hK n 1 1 2 one_pos one_pos (by simp) rfl
      rw [h] at this
      norm_num at this
    · exact_mod_cast h
  exact ⟨fun e => hF hG hD hV e _
      (positive_epsilon_implies_abc_conclusion radical_submultiplicative_properties_bundle radical_bound_by_prime_power_valuation_height_bounds_5_3 _ _ (hpos _) (hcf _)),
    hW _ (unit_bound_epsilon_implies_digit_sum_bound radical_submultiplicative_properties_bundle alias_of_main_theorem_4 _ _ (hpos _) (house_one_le_one_house_function_and_theta_polynomials _) (hK _)),
    h_fiber_count _ (positive_epsilon_implies_fibonacci_square_bound radical_submultiplicative_properties_bundle fibonacci_lucas_identity_valuation_height_bounds_5_3 _ _ (hpos _) (hcf _)),
    hL hτ _ (module_padic_val_bundle radical_submultiplicative_properties_bundle _ _ (hpos _) (hcf _))⟩

end valuation_height_bounds_4.polynomial_bound_primitive_recursive
