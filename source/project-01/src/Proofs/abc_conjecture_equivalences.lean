module
public import Proofs.abc_bounded_height_conjecture

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds

def def_abs_int_to_nat (n : ℤ) : ℕ := radical_diophantine_approximation_height_bounds n.natAbs

def def_squarefree (n : ℕ) : Prop := 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n

def dense_subring (k n : ℕ) : Prop := 0 < n ∧ ∀ l : ℕ, l.Prime → l ∣ n → l ^ k ∣ n

def def_is_perfect_power (n : ℕ) : Prop := ∃ x m : ℕ, 2 ≤ m ∧ n = x ^ m

def abc_conjecture_equivalence_form : Prop := full_assumptions_bundle_extended ↔ entropy_decomposition_determinant.abc_conjecture_epsilon_form

def def_baker_type_inequality : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 →
    c * |(x : ℝ)| ^ ((1 : ℝ) / 2 - δ) ≤ |((x ^ 3 - y ^ 2 : ℤ) : ℝ)|

def finite_solutions_generalized_ramanujan_nagell : Prop :=
  ∀ A B k : ℤ, A ≠ 0 → B ≠ 0 → k ≠ 0 →
    {s : ℕ × ℕ × ℕ × ℕ | 2 ≤ s.1 ∧ 2 ≤ s.2.1 ∧ 2 ≤ s.2.2.1 ∧ 2 ≤ s.2.2.2 ∧
      (s.2.2.1, s.2.2.2) ≠ (2, 2) ∧ A * (s.1 : ℤ) ^ s.2.2.1 - B * (s.2.1 : ℤ) ^ s.2.2.2 = k}.Finite

def lower_bound_gaps_between_special_values : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ u v : ℕ, 0 < u → u < v → def_is_perfect_power u → def_is_perfect_power v →
    c * (v : ℝ) ^ ((1 : ℝ) / 6 - δ) ≤ (v : ℝ) - u

def finite_solutions_generalized_fermat_cubic : Prop :=
  ∀ A B C : ℤ, A ≠ 0 → B ≠ 0 → C ≠ 0 →
    {t : ℤ × ℤ × ℤ | ∃ (x y z : ℤ) (p q r : ℕ), 0 < p ∧ 0 < q ∧ 0 < r ∧
      (1 : ℚ) / p + 1 / q + 1 / r < 1 ∧ x * y * z ≠ 0 ∧ Int.gcd (Int.gcd x y) z = 1 ∧
      A * x ^ p + B * y ^ q = C * z ^ r ∧ t = (x ^ p, y ^ q, z ^ r)}.Finite

def finite_coprime_fermat_triples_exponent_ge_3 : Prop :=
  {t : ℕ × ℕ × ℕ | ∃ x y z p q r : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧
    Nat.gcd (Nat.gcd x y) z = 1 ∧ x ^ p + y ^ q = z ^ r ∧ t = (x ^ p, y ^ q, z ^ r)}.Finite

def eventually_unit_product_fermat_solutions : Prop :=
  ∀ A B C : ℤ, A ≠ 0 → B ≠ 0 → C ≠ 0 → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x y z : ℤ,
    x * y * z ≠ 0 → Int.gcd (Int.gcd x y) z = 1 → A * x ^ n + B * y ^ n = C * z ^ n →
      |x * y * z| = 1

def radical_eventually_distinguishing_power : Prop :=
  ∃ k : ℕ, ∀ x y : ℕ, 0 < x → 0 < y → (∀ i ≤ k, radical_diophantine_approximation_height_bounds (x + i) = radical_diophantine_approximation_height_bounds (y + i)) → x = y

def finite_polynomial_factorial_solutions : Prop :=
  ∀ P : Polynomial ℤ, 2 ≤ P.natDegree →
    {s : ℤ × ℕ | P.eval s.1 = (Nat.factorial s.2 : ℤ)}.Finite

def finite_brook_mairville_solutions : Prop := {s : ℕ × ℕ | Nat.factorial s.1 + 1 = s.2 ^ 2}.Finite

def infinitely_many_non_wieferowitz_primes : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    c * Real.log X ≤ (((Finset.range (X + 1)).filter
      (fun p => p.Prime ∧ ¬ p ∣ a ∧ a ^ (p - 1) % p ^ 2 ≠ 1)).card : ℝ)

def finite_consecutive_squarefree_triples : Prop := {n : ℕ | def_squarefree n ∧ def_squarefree (n + 1) ∧ def_squarefree (n + 2)}.Finite

def lower_bound_largest_prime_factor_exponential : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, b ≠ 0 → ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
    (a : ℤ) ^ n + b ≠ 0 → c * (a : ℝ) ^ ((n : ℝ) * (1 - δ)) ≤ def_abs_int_to_nat ((a : ℤ) ^ n + b)

def finite_squarefree_exponential_plus_constant : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, b ≠ 0 → {n : ℕ | def_squarefree ((a : ℤ) ^ n + b).natAbs}.Finite

def finite_squarefree_factorial_plus_constant : Prop :=
  ∀ b : ℤ, b ≠ 0 → {n : ℕ | def_squarefree ((Nat.factorial n : ℤ) + b).natAbs}.Finite

def lower_bound_opaque_function_on_fibonacci : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * (Nat.fib n : ℝ) ^ (1 - δ) ≤ radical_diophantine_approximation_height_bounds (Nat.fib n)

def finite_squarefree_fibonacci_indices : Prop := {n : ℕ | def_squarefree (Nat.fib n)}.Finite

def infinite_fibonacci_primes_not_square_divisors : Prop :=
  {p : ℕ | p.Prime ∧ ∃ n : ℕ, p ∣ Nat.fib n ∧ ¬ p ^ 2 ∣ Nat.fib n}.Infinite

def goormahoney_finiteness_conjecture : Prop :=
  {s : ℕ × ℕ × ℕ × ℕ | 2 ≤ s.1 ∧ 2 ≤ s.2.1 ∧ 3 ≤ s.2.2.1 ∧ 2 ≤ s.2.2.2 ∧
    ∑ i ∈ Finset.range s.2.2.1, s.1 ^ i = s.2.1 ^ s.2.2.2}.Finite

def three_halves_k_diophantine_approximation : Prop :=
  ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ q : ℤ, ((3 : ℝ) / 4) ^ k < |((3 : ℝ) / 2) ^ k - q|

def three_pow_mod_two_pow_bound : Prop :=
  ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k < 2 ^ k

def radical_period_lower_bound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ κ : ℝ, 0 < κ ∧ ∀ a b : ℕ, 0 < a → 0 < b → radical_diophantine_approximation_height_bounds a = radical_diophantine_approximation_height_bounds (a + b) →
    κ * ((a + b : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - δ) ≤ b

def smooth_triple_exponential_bound : Prop :=
  ∃ C : ℝ, ∀ a b y : ℕ, 0 < a → 0 < b → a.Coprime b →
    (∀ p : ℕ, p.Prime → p ∣ a * b * (a + b) → p ≤ y) → ((a + b : ℕ) : ℝ) ≤ Real.exp (C * y)

def zsygmondt_type_prime_divisor : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ (n : ℝ) ^ (2 - δ) ≤ p

def abc_implies_baker_type_inequality : Prop := full_assumptions_bundle_extended → def_baker_type_inequality

def abc_implies_finite_generalized_ramanujan_nagell : Prop := full_assumptions_bundle_extended → finite_solutions_generalized_ramanujan_nagell

def abc_implies_lower_bound_gaps_special_values : Prop := full_assumptions_bundle_extended → lower_bound_gaps_between_special_values

def abc_implies_finite_generalized_fermat_cubic : Prop := full_assumptions_bundle_extended → finite_solutions_generalized_fermat_cubic

def abc_implies_finite_coprime_fermat_triples_exponent_ge_3 : Prop := full_assumptions_bundle_extended → finite_coprime_fermat_triples_exponent_ge_3

def abc_implies_eventually_unit_product_fermat_solutions : Prop := full_assumptions_bundle_extended → eventually_unit_product_fermat_solutions

def abc_implies_eventually_distinguishing_power : Prop := full_assumptions_bundle_extended → radical_eventually_distinguishing_power

def abc_implies_finite_polynomial_factorial_solutions : Prop := full_assumptions_bundle_extended → finite_polynomial_factorial_solutions

def abc_implies_finite_brook_mairville_solutions_valuation_height_bounds_5_2 : Prop := full_assumptions_bundle_extended → finite_brook_mairville_solutions

def abc_implies_infinitely_many_non_wieferowitz_primes_valuation_height_bounds_5_2 : Prop := full_assumptions_bundle_extended → infinitely_many_non_wieferowitz_primes

def abc_implies_finite_consecutive_triple_squarefree : Prop := full_assumptions_bundle_extended → finite_consecutive_squarefree_triples

def abc_implies_lower_bound_largest_prime_factor : Prop := full_assumptions_bundle_extended → lower_bound_largest_prime_factor_exponential

def abc_implies_finite_special_property_exponential_plus_constant_valuation_height_bounds_5_2 : Prop := full_assumptions_bundle_extended → finite_squarefree_exponential_plus_constant

def abc_implies_finite_special_property_factorial_plus_constant_valuation_height_bounds_5_2 : Prop := full_assumptions_bundle_extended → finite_squarefree_factorial_plus_constant

def abc_implies_lower_bound_radical_of_fibonacci : Prop := full_assumptions_bundle_extended → lower_bound_opaque_function_on_fibonacci

def abc_implies_finite_squarefree_fibonacci : Prop := full_assumptions_bundle_extended → finite_squarefree_fibonacci_indices

def abc_implies_infinite_fibonacci_primes_not_square_divisors_valuation_height_bounds_5_2 : Prop := full_assumptions_bundle_extended → infinite_fibonacci_primes_not_square_divisors

def abc_implies_goormahoney_finiteness : Prop := full_assumptions_bundle_extended → goormahoney_finiteness_conjecture

def abc_implies_three_halves_k_approximation : Prop := full_assumptions_bundle_extended → three_halves_k_diophantine_approximation

def abc_implies_three_pow_mod_two_pow_bound_valuation_height_bounds_5_2 : Prop := full_assumptions_bundle_extended → three_pow_mod_two_pow_bound

def abc_implies_opaque_function_period_lower_bound_valuation_height_bounds_5_2 : Prop := full_assumptions_bundle_extended → radical_period_lower_bound

def abc_implies_smooth_triple_exponential_bound_valuation_height_bounds_5_2 : Prop := full_assumptions_bundle_extended → smooth_triple_exponential_bound

def abc_implies_zsygmondt_prime_divisor : Prop := full_assumptions_bundle_extended → zsygmondt_type_prime_divisor

end valuation_height_bounds_3
