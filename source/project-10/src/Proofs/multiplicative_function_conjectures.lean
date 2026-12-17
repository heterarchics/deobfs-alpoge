module
public import Proofs.weierstrass_discriminant_arithmetic

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd

def multiplicative_function_properties : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, stable_mod_p_for_p_2_3 f →
    counting_function_weierstrass_curve_modular_arithmetic f 0 = 0 ∧ counting_function_weierstrass_curve_modular_arithmetic f 1 = 1 ∧
    ∀ m n : ℕ, m.Coprime n → counting_function_weierstrass_curve_modular_arithmetic f (m * n) = counting_function_weierstrass_curve_modular_arithmetic f m * counting_function_weierstrass_curve_modular_arithmetic f n

def conjecture_multiplicative_sum_product_implication : Prop :=
  multiplicative_sum_product → modular_congruence_property → coefficient_bounded_property → multiplicative_function_properties

def recurrence_relation_for_prime_ge5 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ A B : ℤ,
    (local_sign p 1 A B : ℝ) =
      -(indicator_prop (coprime_power_divides p 2 A B) + indicator_prop (p_pow_divisibility_weierstrass_curve_modular_arithmetic p 1 2 A B)) ∧
    local_sign p 2 A B = 0 ∧
    ∀ k : ℕ, 1 ≤ k → (local_sign p (k + 2) A B : ℝ) =
      indicator_prop (coprime_power_divides p (k + 1) A B) - indicator_prop (coprime_power_divides p (k + 2) A B) +
      (if 5 ≤ k then
        indicator_prop (p_exact_divisibility_cond p (k - 4) A B) - indicator_prop (p_exact_divisibility_cond p (k - 3) A B)
      else 0) + local_factor_contribution p A B k

def prime_power_value_property : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ), p.Prime → 5 ≤ p →
    counting_function_weierstrass_curve_modular_arithmetic f p = -1 / (p : ℝ) ^ 2 ∧
    ∀ k : ℕ, counting_function_weierstrass_curve_modular_arithmetic f (p ^ (k + 2)) = explicit_error_bound_term p k * ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6)

def conjecture_prime_power_value_implication : Prop := recurrence_relation_for_prime_ge5 → local_density_prime_ge5 → local_density_trivial_bound → local_density_shifted_prime_ge5 → prime_power_value_property

def series_convergence_property : Prop :=
  ∀ p : ℕ, 5 ≤ p →
    (∀ k : ℕ, 0 ≤ explicit_error_bound_term p k ∧ explicit_error_bound_term p k ≤ 3 / (p : ℝ) ^ (k + 1)) ∧
    HasSum (fun k : ℕ => explicit_error_bound_term p k * ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6))
      (local_density_factor_weierstrass_curve_modular_arithmetic p - 1 + 1 / (p : ℝ) ^ 2) ∧ 1 ≤ local_density_factor_weierstrass_curve_modular_arithmetic p

def small_prime_value_property : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ), (p = 2 ∨ p = 3) →
    counting_function_weierstrass_curve_modular_arithmetic f p = -1 ∧ (∀ k : ℕ, counting_function_weierstrass_curve_modular_arithmetic f (p ^ (k + 2)) = density_contribution_at_k f p k) ∧
    (∀ k : ℕ, 0 ≤ density_contribution_at_k f p k ∧
      density_contribution_at_k f p k ≤ (p : ℝ) ^ 12 * (p : ℝ) ^ (-(k : ℝ) / 6)) ∧ 0 < density_contribution_at_k f p 0

def prop_implication_small_primes : Prop := local_density_small_primes_bound → small_prime_value_property

def prop_large_prime_sum_bound : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ), p.Prime → 5 ≤ p →
    HasSum (fun e : ℕ => counting_function_weierstrass_curve_modular_arithmetic f (p ^ e)) (local_density_factor_weierstrass_curve_modular_arithmetic p) ∧
    ∀ E : ℕ, ∑ e ∈ Finset.range E, |counting_function_weierstrass_curve_modular_arithmetic f (p ^ e)| * ((p : ℝ) ^ e) ^ ((1 : ℝ) / 36) ≤
      1 + 20 * (p : ℝ) ^ (-(13 : ℝ) / 12)

def prop_implication_b_weierstrass_curve_modular_arithmetic : Prop := prime_power_value_property → series_convergence_property → prop_large_prime_sum_bound

def prop_small_prime_sum_bound : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ), (p = 2 ∨ p = 3) →
    HasSum (fun e : ℕ => counting_function_weierstrass_curve_modular_arithmetic f (p ^ e)) (total_density_at_p f p) ∧ 0 < total_density_at_p f p ∧
    ∀ E : ℕ, ∑ e ∈ Finset.range E, |counting_function_weierstrass_curve_modular_arithmetic f (p ^ e)| * ((p : ℝ) ^ e) ^ ((1 : ℝ) / 36) ≤
      (p : ℝ) ^ 17

def prop_implication_c_weierstrass_curve_modular_arithmetic : Prop := small_prime_value_property → prop_small_prime_sum_bound

def prop_partial_sum_bound : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, stable_mod_p_for_p_2_3 f → ∀ N : ℕ,
    ∑ n ∈ Finset.Icc 1 N, |counting_function_weierstrass_curve_modular_arithmetic f n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ constant_six_seventeen_three_twentyforty

def prop_implication_d_weierstrass_curve_modular_arithmetic : Prop :=
  multiplicative_function_properties → divisor_sum_euler_product → prop_large_prime_sum_bound → prop_small_prime_sum_bound → prop_partial_sum_bound

def prop_euler_product_approximation : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, stable_mod_p_for_p_2_3 f →
    Multipliable (fun p : Nat.Primes => local_factor_weierstrass_curve_modular_arithmetic f p) ∧ ∀ Y : ℝ, 1 ≤ Y →
      |∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, counting_function_weierstrass_curve_modular_arithmetic f n - ∏' p : Nat.Primes, local_factor_weierstrass_curve_modular_arithmetic f p| ≤
        constant_six_seventeen_three_twentyforty * Y ^ (-(1 : ℝ) / 36)

def prop_implication_e_weierstrass_curve_modular_arithmetic : Prop :=
  multiplicative_function_properties → prop_partial_sum_bound → prop_large_prime_sum_bound → prop_small_prime_sum_bound → prop_euler_product_approximation

def prop_implication_multipliability : Prop :=
  prop_euler_product_approximation → series_convergence_property → prop_small_prime_sum_bound → volume_asymptotic_formula → multipliable_positive_constant_property

def prop_implication_g_weierstrass_curve_modular_arithmetic_2 : Prop :=
  prop_euler_product_approximation → volume_asymptotic_formula → ∀ C₁ C₂ : ℕ → ℕ, cardinality_bound_nonzero_norm_exponent C₂ → cubic_condition_counting_bound C₁ →
    cardinality_asymptotic_formula C₁ C₂ → counting_error_bound_property (global_bound_expression C₁ C₂)

def prop_implication_counting_asymptotic : Prop :=
  0 < E_product_special → counting_error_bound_epsilon → counting_function_asymptotic_equivalence

def prop_implication_computability : Prop := computability_of_derived_sequences_abc_discriminant_gcd_2 → computability_of_constructed_sequence

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
