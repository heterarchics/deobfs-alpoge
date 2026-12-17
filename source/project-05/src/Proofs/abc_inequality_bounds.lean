module
public import Proofs.primitive_recursive_bounds_3
public import Proofs.binomial_poly_bounds
public import Proofs.polynomial_root_bound
public import Proofs.recursive_bound_estimate
public import Proofs.primitive_prime_divisor
public import Proofs.prime_factor_power_bound_2

@[expose] public section

namespace valuation_height_bounds_4.polynomial_bound_primitive_recursive

open diophantine_approximation_height_bounds

private theorem epsilon_condition_implies_K_ge_one {ε : ℝ} {K : ℕ} (hK : abc_inequality ε K) : (1 : ℝ) ≤ K := by
  rcases Nat.eq_zero_or_pos K with rfl | h
  · have := hK 1 1 2 one_pos one_pos (by simp) rfl
    norm_num at this
  · exact_mod_cast h

theorem log_bound_at_half {K : ℕ} (hK : abc_inequality (1 / (((23 : ℕ) : ℝ) + 1)) K) :
    logarithm_bound_via_wieferisch_primes (84 + 24 * Nat.log 2 K) :=
  divisor_bound_23_condition K
    (implies_from_valuation_height_bounds_5_2 (by positivity) (epsilon_condition_implies_K_ge_one hK) hK)

theorem bound_for_odd_parameter (hG : factorial_growth_bound_polynomial_bound_primitive_recursive) {e K : ℕ}
    (hK : abc_inequality (1 / (((2 * e + 3 : ℕ) : ℝ) + 1)) K) :
    factorial_evaluation_bound (e + 2) (composite_bound_polynomial_bound_primitive_recursive K (e + 2)) :=
  main_result_41 hG polynomial_evaluation_approximation_bound polynomial_value_and_root_bound_main e K
    (abc_inequality_implies_power_plus_factorial_bound (by positivity) hK)

theorem bound_at_epsilon_half (hτ : divisor_power_bound) {K : ℕ}
    (hK : abc_inequality (1 / (((1 : ℕ) : ℝ) + 1)) K) : order_prime_lower_bound (tower_bound_polynomial_bound_primitive_recursive K) :=
  conditional_divisor_growth_polynomial_bound_primitive_recursive_3 hτ K (implies_from_valuation_height_bounds_5_3 (by positivity) hK)

theorem uniform_bound_family (hG : factorial_growth_bound_polynomial_bound_primitive_recursive) (h_fiber_count : divisor_bound_5_condition)
    (hτ : divisor_power_bound) {K : ℕ → ℕ} (hK : ∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) :
    combined_hypothesis_polynomial_bound_primitive_recursive K :=
  main_composite_theorem_polynomial_bound_primitive_recursive hG polynomial_evaluation_approximation_bound polynomial_value_and_root_bound_main
    main_result_41 divisor_bound_23_condition h_fiber_count hτ
    conditional_divisor_growth_polynomial_bound_primitive_recursive_3 hK

end valuation_height_bounds_4.polynomial_bound_primitive_recursive
