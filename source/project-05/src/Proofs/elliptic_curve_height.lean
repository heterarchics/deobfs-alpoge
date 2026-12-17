module
public import Proofs.elliptic_curve_height_2

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real Polynomial

def extract_denominator_from_elliptic_curve_point {A B : ℤ} : elliptic_curve_points_type A B → ℕ
  | .zero => 0
  | .some x _ _ => x.den

def point_prime_factors_in_set {A B : ℤ} (S : Finset ℕ) : elliptic_curve_points_type A B → Prop
  | .zero => False
  | .some x _ _ => ∀ p ∈ x.den.primeFactors, p ∈ S

def bounded_multiples_by_prime_support : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → no_high_power_divisibility A B → ∀ P : elliptic_curve_points_type A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℤ, is_integer_point (n • P) → n.natAbs ≤ N

def bounded_multiples_implication : Prop := canonical_height_lower_bound_log_max_valuation_height_bounds_5_3 → elliptic_curve_height_bound_valuation_height_bounds_5_2 → bounded_multiples_by_prime_support

def quadratic_bound_on_multiples_valuation_height_bounds_5_2 : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → no_high_power_divisibility A B → ∀ P : elliptic_curve_points_type A B,
    ¬ IsOfFinAddOrder P → ∀ (S : Finset ℕ) (n : ℤ), point_prime_factors_in_set S (n • P) →
      (n : ℝ) ^ 2 ≤ C * (1 + (∑ p ∈ S, Real.log p) / log_height_bound_valuation_height_bounds_5_3 A B)

def quadratic_bound_implication : Prop := canonical_height_lower_bound_log_max_valuation_height_bounds_5_3 → height_bound_squarefree_roots → quadratic_bound_on_multiples_valuation_height_bounds_5_2

def unique_prime_divisor_beyond_bound : Prop :=
  ∃ N : ℕ, ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → no_high_power_divisibility A B → ∀ P : elliptic_curve_points_type A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ p ∣ extract_denominator_from_elliptic_curve_point (n • P) ∧
      ∀ m : ℕ, 0 < m → m < n → ¬ p ∣ extract_denominator_from_elliptic_curve_point (m • P)

def bounded_multiples_from_hypotheses : Prop :=
  height_axioms_bundle → height_naive_approximation_bound → bounded_multiples_implication

def height_bound_by_conductor_and_primes : Prop :=
  ∃ c : ℝ, ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ (S : Finset ℕ) (x y : ℚ),
    y ^ 2 = x ^ 3 + A * x + B → (∀ p ∈ x.den.primeFactors, p ∈ S) →
      Height.logHeight₁ x ≤ c * (1 + log_height_bound_valuation_height_bounds_5_3 A B + ∑ p ∈ S, Real.log p)

def height_bound_implication_valuation_height_bounds_5_3 : Prop := height_bound_squarefree_roots → height_bound_by_conductor_and_primes

def quadratic_bound_from_height_and_others : Prop :=
  height_axioms_bundle → height_naive_approximation_bound → height_bound_by_conductor_and_primes → canonical_height_lower_bound_log_max_valuation_height_bounds_5_3 → quadratic_bound_on_multiples_valuation_height_bounds_5_2

def denominator_is_perfect_square : Prop :=
  ∀ (A B : ℤ) (x y : ℚ), y ^ 2 = x ^ 3 + A * x + B →
    ∃ b : ℕ, x.den = b ^ 2 ∧ ∃ w : ℤ, y * (b : ℚ) ^ 3 = w

def height_log_denominator_bound : Prop :=
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ x y : ℚ, y ≠ 0 →
    y ^ 2 = x ^ 3 + A * x + B →
      (1 / 2 - ε) * Height.logHeight₁ x ≤ Real.log (radical_diophantine_approximation_height_bounds x.den) + C * log_height_bound_valuation_height_bounds_5_3 A B

def denominator_divisibility_closure_valuation_height_bounds_5_2 : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ p : ℕ, p.Prime → ∀ P Q : elliptic_curve_points_type A B,
    p ∣ extract_denominator_from_elliptic_curve_point P → p ∣ extract_denominator_from_elliptic_curve_point Q → p ∣ extract_denominator_from_elliptic_curve_point (-P) ∧ p ∣ extract_denominator_from_elliptic_curve_point (P + Q)

def denominator_square_divisibility : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ P : elliptic_curve_points_type A B, ¬ IsOfFinAddOrder P → ∀ n : ℕ, 2 ≤ n →
    (∀ p : ℕ, p.Prime → p ∣ extract_denominator_from_elliptic_curve_point (n • P) → ∃ m : ℕ, 0 < m ∧ m < n ∧ p ∣ extract_denominator_from_elliptic_curve_point (m • P)) →
      radical_diophantine_approximation_height_bounds (extract_denominator_from_elliptic_curve_point (n • P)) ^ 2 ∣ ∏ l ∈ n.primeFactors, extract_denominator_from_elliptic_curve_point ((n / l) • P)

def divisibility_properties_conjunction_valuation_height_bounds_5_2 : Prop := denominator_divisibility_closure_valuation_height_bounds_5_2 → denominator_is_perfect_square → denominator_square_divisibility

def prime_factor_sum_and_count_bounds : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ l ∈ n.primeFactors, (1 : ℝ) / (l : ℝ) ^ 2 ≤ 3 / 4 ∧
    (n.primeFactors.card : ℝ) ≤ Real.logb 2 n

def canonical_height_main_implication_chain : Prop :=
  height_axioms_bundle → height_naive_approximation_bound → height_log_denominator_bound → denominator_square_divisibility → prime_factor_sum_and_count_bounds →
    canonical_height_lower_bound_log_max_valuation_height_bounds_5_3 → unique_prime_divisor_beyond_bound

end valuation_height_bounds_4
