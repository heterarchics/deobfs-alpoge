module
public import Proofs.elliptic_height_bounds
public import Proofs.elliptic_curve_height
public import Proofs.valuation_implication_chain

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real Polynomial

def separable_cubic_height_bound (E : ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = 3 → ∀ H : ℝ, 2 ≤ H →
    (∀ i, |(f.coeff i : ℝ)| ≤ H) → ∀ a b : ℤ, IsCoprime a b → b * homogenized_polynomial_value f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((3 : ℝ) - 1 - 1 / 16) ≤
        H ^ (E : ℝ) * (radical_diophantine_approximation_height_bounds (b * homogenized_polynomial_value f a b).natAbs : ℝ)

def bounded_multiples_existence (N : ℕ) : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → no_high_power_divisibility A B → ∀ P : elliptic_curve_points_type A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℤ, is_integer_point (n • P) → n.natAbs ≤ N

def quadratic_bound_on_multiples_valuation_height_bounds_5_3 (C : ℕ) : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → no_high_power_divisibility A B → ∀ P : elliptic_curve_points_type A B,
    ¬ IsOfFinAddOrder P → ∀ (S : Finset ℕ) (n : ℤ), point_prime_factors_in_set S (n • P) →
      (n : ℝ) ^ 2 ≤ C * (1 + (∑ p ∈ S, Real.log p) / log_height_bound_valuation_height_bounds_5_3 A B)

def large_prime_divisor_existence (N : ℕ) : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → no_high_power_divisibility A B → ∀ P : elliptic_curve_points_type A B,
    ¬ IsOfFinAddOrder P → ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ p ∣ extract_denominator_from_elliptic_curve_point (n • P) ∧
      ∀ m : ℕ, 0 < m → m < n → ¬ p ∣ extract_denominator_from_elliptic_curve_point (m • P)

def threshold_K_c (K c : ℕ) : ℕ := (c + base_exponent_eight) * combined_bound_valuation_height_bounds_5_2 K

def threshold_K_c_seven (K c : ℕ) : ℕ := (7 * c + base_exponent_eight) * combined_bound_valuation_height_bounds_5_2 K

def threshold_K_E (K E : ℕ) : ℕ := 2 * (8 * combined_bound_valuation_height_bounds_5_2 K * (2 * E + 20) + 1) + 1

def prop_bounded_height_function_K_c : Prop :=
  ∀ K c : ℕ, hall_conjecture_with_radical_inequality (1 / 50) K → elliptic_curve_height_bound_property c →
    bounded_multiples_existence (threshold_K_c K c)

def prop_bounded_function_K_c_alt : Prop :=
  ∀ K c : ℕ, hall_conjecture_with_radical_inequality (1 / 50) K → power_integral_point_height_bound 1 3 {2} c →
    quadratic_bound_on_multiples_valuation_height_bounds_5_3 (threshold_K_c_seven K c)

def prop_bounded_function_K_E : Prop :=
  ∀ K E : ℕ, hall_conjecture_with_radical_inequality (1 / 50) K → separable_cubic_height_bound E →
    large_prime_divisor_existence (threshold_K_E K E)

def prop_all_three_functions_computable : Prop :=
  Computable₂ threshold_K_c ∧ Computable₂ threshold_K_c_seven ∧
    Computable₂ threshold_K_E

def prop_log_height_bound (c : ℝ) : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ (S : Finset ℕ) (x y : ℚ),
    y ^ 2 = x ^ 3 + A * x + B → (∀ p ∈ x.den.primeFactors, p ∈ S) →
      Height.logHeight₁ x ≤ c * (1 + log_height_bound_valuation_height_bounds_5_3 A B + ∑ p ∈ S, Real.log p)

def prop_denominator_log_bound (ε C : ℝ) : Prop :=
  ∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ x y : ℚ, y ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    (1 / 2 - ε) * Height.logHeight₁ x ≤ Real.log (radical_diophantine_approximation_height_bounds x.den) + C * log_height_bound_valuation_height_bounds_5_3 A B

def prop_height_bound_from_density : Prop :=
  ∀ c D : ℕ, height_axioms_bundle → height_approximation_bound_valuation_height_bounds_5 base_exponent_eight → canonical_height_lower_bound_valuation_height_bounds_5_2 (1 / (D : ℝ)) →
    elliptic_curve_height_bound_property c → bounded_multiples_existence ((c + base_exponent_eight) * D)

def prop_log_height_bound_from_condition : Prop :=
  ∀ c : ℕ, power_integral_point_height_bound 1 3 {2} c → prop_log_height_bound (2 * c)

def prop_height_bound_combined : Prop :=
  ∀ c D : ℕ, height_axioms_bundle → height_approximation_bound_valuation_height_bounds_5 base_exponent_eight →
    prop_log_height_bound (2 * c) → canonical_height_lower_bound_valuation_height_bounds_5_2 (1 / (D : ℝ)) →
      quadratic_bound_on_multiples_valuation_height_bounds_5_3 ((7 * c + base_exponent_eight) * D)

def prop_denominator_bound_from_E : Prop :=
  ∀ E : ℕ, denominator_is_perfect_square → separable_cubic_height_bound E → prop_denominator_log_bound (1 / 16) (E + 2)

def prop_height_bound_combined_E_D : Prop :=
  ∀ D E : ℕ, height_axioms_bundle → height_approximation_bound_valuation_height_bounds_5 base_exponent_eight →
    prop_denominator_log_bound (1 / 16) (E + 2) → denominator_square_divisibility → prime_factor_sum_and_count_bounds →
      canonical_height_lower_bound_valuation_height_bounds_5_2 (1 / (D : ℝ)) →
        large_prime_divisor_existence (2 * (8 * D * (2 * E + 20) + 1) + 1)

end valuation_height_bounds_4
