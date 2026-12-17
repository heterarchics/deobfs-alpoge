module
public import Proofs.abc_conjecture_equivalences

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

def radical_equals : Prop := ∀ m : ℕ, radical_diophantine_approximation_height_bounds m = UniqueFactorizationMonoid.radical m

def radical_submultiplicative_properties : Prop :=
  (∀ m n : ℕ, radical_diophantine_approximation_height_bounds (m * n) ≤ radical_diophantine_approximation_height_bounds m * radical_diophantine_approximation_height_bounds n) ∧ (∀ m k : ℕ, 0 < k → radical_diophantine_approximation_height_bounds (m ^ k) = radical_diophantine_approximation_height_bounds m) ∧
    (∀ m : ℕ, 0 < m → radical_diophantine_approximation_height_bounds m ≤ m) ∧ (∀ m n : ℕ, m ∣ n → n ≠ 0 → radical_diophantine_approximation_height_bounds m ≤ radical_diophantine_approximation_height_bounds n)

def perfect_power_bound : Prop := ∀ k n : ℕ, def_kth_power_free k n → radical_diophantine_approximation_height_bounds n ^ k ≤ n

def radical_bound_by_prime_power_valuation_height_bounds_5_2 : Prop :=
  ∀ m y : ℕ, m ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ m → p ≤ y) → radical_diophantine_approximation_height_bounds m ≤ 4 ^ y

def monotone_in_K_valuation_height_bounds_5 : Prop := ∀ ε K K' : ℝ, K ≤ K' → abc_inequality ε K → abc_inequality ε K'

def egyptian_fraction_bound_valuation_height_bounds_5_2 : Prop :=
  ∀ p q r : ℕ, 0 < p → 0 < q → 0 < r → (1 : ℚ) / p + 1 / q + 1 / r < 1 →
    (1 : ℚ) / p + 1 / q + 1 / r ≤ 41 / 42

def polynomial_shift_decomposition : Prop :=
  ∀ P : Polynomial ℤ, 2 ≤ P.natDegree → ∃ R : Polynomial ℤ, R.natDegree ≤ P.natDegree - 2 ∧
    ∀ x : ℤ, (P.natDegree : ℤ) ^ P.natDegree * P.leadingCoeff ^ (P.natDegree - 1) * P.eval x =
      (P.natDegree * P.leadingCoeff * x + P.coeff (P.natDegree - 1)) ^ P.natDegree +
        R.eval (P.natDegree * P.leadingCoeff * x + P.coeff (P.natDegree - 1))

def factorial_perfect_power_bound : Prop :=
  ∀ (c z : ℤ) (d n : ℕ), 2 ≤ d → c ≠ 0 → c * (Nat.factorial n : ℤ) = z ^ d → n < 2 * c.natAbs

def fibonacci_lucas_identity_valuation_height_bounds_5_2 : Prop :=
  ∀ n : ℕ, (2 * (Nat.fib (n + 1) : ℤ) - Nat.fib n) ^ 2 = 5 * (Nat.fib n : ℤ) ^ 2 + 4 * (-1) ^ n

def wireless_conjecture_like : Prop :=
  ∀ a n p : ℕ, 2 ≤ a → p.Prime → p ∣ a ^ n - 1 → ¬ p ^ 2 ∣ a ^ n - 1 →
    ¬ p ∣ a ∧ a ^ (p - 1) % p ^ 2 ≠ 1

def divisor_count_polynomial_bound_valuation_height_bounds_5_2 : Prop :=
  ∀ h : ℝ, 0 < h → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ h

def squarefree_kernel (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors.filter (fun p => m.factorization p = 1), p

def abc_conjecture_for_triples (ε K : ℝ) : Prop :=
  ∀ a b c : ℤ, a + b + c = 0 → a ≠ 0 → b ≠ 0 → c ≠ 0 →
    ((max |a| (max |b| |c|) : ℤ) : ℝ) ≤ K * (Int.gcd a b : ℝ) *
      (def_abs_int_to_nat (a / (Int.gcd a b : ℤ) * (b / (Int.gcd a b : ℤ)) * (c / (Int.gcd a b : ℤ))) : ℝ) ^
        (1 + ε)

def generalized_abc_powers (ε K : ℝ) : Prop :=
  ∀ (A B x y : ℤ) (m n : ℕ), A ≠ 0 → B ≠ 0 → x ≠ 0 → y ≠ 0 → 1 ≤ m → 1 ≤ n →
    A * x ^ m - B * y ^ n ≠ 0 →
    (max |(A : ℝ) * (x : ℝ) ^ m| |(B : ℝ) * (y : ℝ) ^ n|) ^ (1 - (1 + ε) * ((1 : ℝ) / m + 1 / n)) ≤
      K * ((def_abs_int_to_nat (A * B) : ℝ) * |((A * x ^ m - B * y ^ n : ℤ) : ℝ)|) ^ (1 + ε)

def generalized_abc_linear (ε K : ℝ) : Prop :=
  ∀ (A B C u v w : ℤ) (p q r : ℕ), 1 ≤ p → 1 ≤ q → 1 ≤ r → A * B * C * u * v * w ≠ 0 →
    Int.gcd (Int.gcd u v) w = 1 → def_kth_power_free p u.natAbs → def_kth_power_free q v.natAbs → def_kth_power_free r w.natAbs →
    A * u + B * v = C * w →
    (max |(A : ℝ) * u| (max |(B : ℝ) * v| |(C : ℝ) * w|)) ^
        (1 - (1 + ε) * ((1 : ℝ) / p + 1 / q + 1 / r)) ≤ K * |(A : ℝ) * B * C| ^ (2 + ε)

def radical_coincidence_bound (K : ℝ) : Prop :=
  ∀ x y : ℕ, 0 < x → x < y → (∀ i ≤ 2, radical_diophantine_approximation_height_bounds (x + i) = radical_diophantine_approximation_height_bounds (y + i)) → (y : ℝ) ≤ K ^ 2

def factorial_plus_one_square_bound (ε K : ℝ) : Prop :=
  ∀ n m : ℕ, Nat.factorial n + 1 = m ^ 2 → (m : ℝ) ≤ 2 * K * (4 : ℝ) ^ ((n : ℝ) * (1 + ε))

def power_plus_factorial_bound (ε K : ℝ) : Prop :=
  ∀ (z r c : ℤ) (d n : ℕ), 1 ≤ d → z ≠ 0 → r ≠ 0 → c ≠ 0 → z ^ d + r = c * (Nat.factorial n : ℤ) →
    |(z : ℝ)| ^ d ≤ K * (|(z : ℝ)| * |(r : ℝ)| * |(c : ℝ)| * (4 : ℝ) ^ n) ^ (1 + ε)

def digit_sum_bound (ε K : ℝ) : Prop :=
  ∀ a n : ℕ, 2 ≤ a → 1 ≤ n →
    (((a ^ n - 1) / squarefree_kernel (a ^ n - 1) : ℕ) : ℝ) ≤ (K * (a : ℝ) ^ 2) ^ 2 * (a : ℝ) ^ (2 * ε * n)

def primitive_divisor_linear_growth (a : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    c * N ≤ ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ ¬ p ^ 2 ∣ a ^ n - 1 ∧
      orderOf (a : ZMod p) = n}.ncard : ℝ)

def consecutive_triple_bound (K : ℝ) : Prop :=
  ∀ n : ℕ, def_squarefree n → def_squarefree (n + 1) → def_squarefree (n + 2) → ((n + 1 : ℕ) : ℝ) ≤ K ^ 4

def power_plus_b_bound (ε K : ℝ) : Prop :=
  ∀ (a : ℕ) (b : ℤ) (n : ℕ), 2 ≤ a → b ≠ 0 → (a : ℤ) ^ n + b ≠ 0 →
    (a : ℝ) ^ n ≤ K * |(b : ℝ)| * ((a : ℝ) * |(b : ℝ)| * def_abs_int_to_nat ((a : ℤ) ^ n + b)) ^ (1 + ε)

def factorial_plus_b_bound (ε K : ℝ) : Prop :=
  ∀ (b : ℤ) (n : ℕ), b ≠ 0 → (Nat.factorial n : ℤ) + b ≠ 0 →
    (Nat.factorial n : ℝ) ≤
      K * |(b : ℝ)| * ((4 : ℝ) ^ n * |(b : ℝ)| * def_abs_int_to_nat ((Nat.factorial n : ℤ) + b)) ^ (1 + ε)

def fibonacci_square_bound (ε K : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (Nat.fib n : ℝ) ^ 2 ≤ 4 * K * (30 * (Nat.fib n : ℝ) * radical_diophantine_approximation_height_bounds (Nat.fib n)) ^ (1 + ε)

def geometric_series_power_bound_valuation_height_bounds_5_2 (K : ℝ) : Prop :=
  ∀ x y n q : ℕ, 2 ≤ x → 2 ≤ y → 3 ≤ n → 2 ≤ q → ∑ i ∈ Finset.range n, x ^ i = y ^ q →
    (x : ℝ) ^ n ≤ (4 * K) ^ 17

def mahler_measure_bound_statement (ε K : ℝ) : Prop :=
  ∀ (a b k : ℕ) (q : ℤ), 2 ≤ b → b < a → a.Coprime b → 1 ≤ k →
    (a : ℝ) ^ (-((k : ℝ) * ε)) / (K * (2 * (a : ℝ) * b) ^ (1 + ε)) ≤
      |((a : ℝ) / b) ^ k - q| ^ (1 + ε)

def equal_radical_sum_bound (ε K : ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → radical_diophantine_approximation_height_bounds a = radical_diophantine_approximation_height_bounds (a + b) → ((a + b : ℕ) : ℝ) ≤ K * (b : ℝ) ^ (2 + ε)

def smooth_sum_bound (ε K : ℝ) : Prop :=
  ∀ a b y : ℕ, 0 < a → 0 < b → a.Coprime b → (∀ p : ℕ, p.Prime → p ∣ a * b * (a + b) → p ≤ y) →
    ((a + b : ℕ) : ℝ) ≤ K * (4 : ℝ) ^ ((y : ℝ) * (1 + ε))

def coprime_power_divisor_bound (ε K : ℝ) : Prop :=
  ∀ v w t p : ℕ, 0 < v → 0 < w → v.Coprime w → p.Prime → p ^ t ∣ w →
    ((v + w : ℕ) : ℝ) ≤ K * ((radical_diophantine_approximation_height_bounds (v * (v + w)) : ℝ) * p * ((w : ℝ) / (p : ℝ) ^ t)) ^ (1 + ε)

def implication_to_valuation_height_bounds_5_2 : Prop :=
  radical_submultiplicative_properties → ∀ ε K : ℝ, 0 < ε → abc_inequality ε K → abc_conjecture_for_triples ε K

def implication_to_valuation_height_bounds_5_3 : Prop :=
  radical_submultiplicative_properties → ∀ ε K : ℝ, 0 < ε → abc_conjecture_for_triples ε K → generalized_abc_powers ε K

def implication_to_valuation_height_bounds_5_4 : Prop :=
  radical_submultiplicative_properties → perfect_power_bound → ∀ ε K : ℝ, 0 < ε → abc_conjecture_for_triples ε K → generalized_abc_linear ε K

def prop_half_epsilon_implies_conclusion_a : Prop := radical_submultiplicative_properties → ∀ K : ℝ, abc_inequality (1 / 2) K → radical_coincidence_bound K

def prop_positive_epsilon_implies_conclusion_b : Prop :=
  radical_submultiplicative_properties → radical_bound_by_prime_power_valuation_height_bounds_5_2 → ∀ ε K : ℝ, 0 < ε → abc_inequality ε K → factorial_plus_one_square_bound ε K

def prop_positive_epsilon_implies_conclusion_c : Prop :=
  radical_submultiplicative_properties → radical_bound_by_prime_power_valuation_height_bounds_5_2 → ∀ ε K : ℝ, 0 < ε → abc_conjecture_for_triples ε K →
    power_plus_factorial_bound ε K

def prop_unit_bound_epsilon_implies_conclusion_d : Prop :=
  radical_submultiplicative_properties → perfect_power_bound → ∀ ε K : ℝ, 0 < ε → 1 ≤ K → abc_inequality ε K → digit_sum_bound ε K

def prop_one_sixth_epsilon_implies_conclusion_e : Prop :=
  radical_submultiplicative_properties → perfect_power_bound → ∀ K : ℝ, abc_inequality (1 / 6) K → consecutive_triple_bound K

def prop_positive_epsilon_implies_conclusion_f : Prop :=
  radical_submultiplicative_properties → ∀ ε K : ℝ, 0 < ε → abc_conjecture_for_triples ε K → power_plus_b_bound ε K

def prop_positive_epsilon_implies_conclusion_g : Prop :=
  radical_submultiplicative_properties → radical_bound_by_prime_power_valuation_height_bounds_5_2 → ∀ ε K : ℝ, 0 < ε → abc_conjecture_for_triples ε K → factorial_plus_b_bound ε K

def prop_positive_epsilon_implies_conclusion_h : Prop :=
  radical_submultiplicative_properties → fibonacci_lucas_identity_valuation_height_bounds_5_2 → ∀ ε K : ℝ, 0 < ε → abc_conjecture_for_triples ε K → fibonacci_square_bound ε K

def prop_one_seventeenth_epsilon_implies_conclusion_i : Prop :=
  radical_submultiplicative_properties → ∀ K : ℝ, abc_inequality (1 / 17) K → geometric_series_power_bound_valuation_height_bounds_5_2 K

def mahler_measure_bound_implication : Prop :=
  radical_submultiplicative_properties → ∀ ε K : ℝ, 0 < ε → 1 ≤ K → abc_conjecture_for_triples ε K → mahler_measure_bound_statement ε K

def prop_positive_epsilon_implies_conclusion_k : Prop :=
  radical_submultiplicative_properties → ∀ ε K : ℝ, 0 < ε → abc_inequality ε K → equal_radical_sum_bound ε K

def prop_positive_epsilon_implies_conclusion_l : Prop :=
  radical_bound_by_prime_power_valuation_height_bounds_5_2 → ∀ ε K : ℝ, 0 < ε → abc_inequality ε K → smooth_sum_bound ε K

def prop_positive_epsilon_implies_conclusion_m : Prop :=
  radical_submultiplicative_properties → ∀ ε K : ℝ, 0 < ε → abc_inequality ε K → coprime_power_divisor_bound ε K

def radical_uniqueness_implies_equivalence : Prop := radical_equals → abc_conjecture_equivalence_form

def prop_uniform_existence_implies_conclusion_o : Prop := (∀ ε : ℝ, 0 < ε → ∃ K, generalized_abc_powers ε K) → def_baker_type_inequality

def prop_existence_at_one_eleventh_implies_conclusion_p : Prop := (∃ K, generalized_abc_powers (1 / 11) K) → finite_solutions_generalized_ramanujan_nagell

def epsilon_bound_implies_gaps : Prop := (∀ ε : ℝ, 0 < ε → ∃ K, generalized_abc_powers ε K) → lower_bound_gaps_between_special_values

def linear_abc_and_fermat_finiteness : Prop := egyptian_fraction_bound_valuation_height_bounds_5_2 → (∃ K, generalized_abc_linear (1 / 83) K) → finite_solutions_generalized_fermat_cubic

def fermat_cubic_implies_fermat_ge3 : Prop := finite_solutions_generalized_fermat_cubic → finite_coprime_fermat_triples_exponent_ge_3

def abc_at_one_sixth_implies_eventual_unit : Prop := (∃ K, generalized_abc_linear (1 / 6) K) → eventually_unit_product_fermat_solutions

def radical_coincidence_implies_distinguishing_power : Prop := (∃ K, radical_coincidence_bound K) → radical_eventually_distinguishing_power

def epsilon_K_bound_implies_brook_mairville_finiteness : Prop := (∃ ε K : ℝ, factorial_plus_one_square_bound ε K) → finite_brook_mairville_solutions

def polynomial_shift_bound_implies_finite_polynomial_factorial_solutions : Prop :=
  polynomial_shift_decomposition → factorial_perfect_power_bound → (∀ ε : ℝ, 0 < ε → ∃ K, power_plus_factorial_bound ε K) →
    finite_polynomial_factorial_solutions

def epsilon_K_bound_implies_digit_sum_bound : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ K, digit_sum_bound ε K) → ∀ a : ℕ, 2 ≤ a → primitive_divisor_linear_growth a

def primitive_divisor_growth_implies_wieferowitz_primes : Prop :=
  wireless_conjecture_like → (∀ a : ℕ, 2 ≤ a → primitive_divisor_linear_growth a) → infinitely_many_non_wieferowitz_primes

def consecutive_triple_bound_implies_finiteness : Prop := (∃ K, consecutive_triple_bound K) → finite_consecutive_squarefree_triples

def epsilon_K_bound_implies_largest_prime_factor_lower_bound : Prop := (∀ ε : ℝ, 0 < ε → ∃ K, power_plus_b_bound ε K) → lower_bound_largest_prime_factor_exponential

def perfect_power_bound_and_prime_factor_implies_finiteness : Prop := perfect_power_bound → lower_bound_largest_prime_factor_exponential → finite_squarefree_exponential_plus_constant

def quarter_bound_implies_factorial_result : Prop :=
  perfect_power_bound → (∃ K, factorial_plus_b_bound (1 / 4) K) → finite_squarefree_factorial_plus_constant

def epsilon_bound_implies_fibonacci_result : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ K, fibonacci_square_bound ε K) → lower_bound_opaque_function_on_fibonacci

def hypothesis_and_fibonacci_conclusion_implies_target : Prop := perfect_power_bound → lower_bound_opaque_function_on_fibonacci → finite_squarefree_fibonacci_indices

def hypothesis_and_fibonacci_conclusion_implies_alternative : Prop := perfect_power_bound → lower_bound_opaque_function_on_fibonacci → infinite_fibonacci_primes_not_square_divisors

def geometric_series_bound_implies_goormahoney : Prop := (∃ K, geometric_series_power_bound_valuation_height_bounds_5_2 K) → goormahoney_finiteness_conjecture

def positive_K_irrational_approx_implies_three_halves_bound : Prop := (∃ K, 0 < K ∧ mahler_measure_bound_statement (1 / 4) K) → three_halves_k_diophantine_approximation

def three_halves_bound_implies_three_pow_mod_bound : Prop := three_halves_k_diophantine_approximation → three_pow_mod_two_pow_bound

def equal_radical_bound_implies_period_lower_bound : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ K, equal_radical_sum_bound ε K) → radical_period_lower_bound

def smooth_sum_bound_implies_exponential_bound : Prop := (∃ ε K : ℝ, 0 < ε ∧ smooth_sum_bound ε K) → smooth_triple_exponential_bound

def divisor_count_and_zsygmondt_implication : Prop := divisor_count_polynomial_bound_valuation_height_bounds_5_2 → lower_bound_largest_prime_factor_exponential → zsygmondt_type_prime_divisor

end valuation_height_bounds_4
