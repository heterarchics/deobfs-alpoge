module
public import Proofs.binary_form_height_bound

@[expose] public section

namespace computable_height_bounds_2

open diophantine_approximation_height_bounds valuation_height_bounds_4 Polynomial

def diophantine_approximation_bound_computable_height_bounds_2 (A : ℕ → ℕ → ℕ) : Prop := ∀ d n : ℕ, extended_graph_type d (1 / ((n : ℝ) + 1)) (A d n)

def elliptic_curve_height_bound_computable_height_bounds_2 (c : ℝ) : Prop :=
  ∀ A B x y : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    ∀ H : ℝ, |(A : ℝ)| ≤ H → |(B : ℝ)| ≤ H →
      Real.log (max |(x : ℝ)| 1) ≤ c * Real.log (max H 2)

def hyperelliptic_height_bound (n : ℕ) (c : ℝ) : Prop :=
  ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ root_count_with_degree_correction ℂ n f →
    ∀ (H : ℝ) (m x y : ℤ), (∀ i, |(f.coeff i : ℝ)| ≤ H) → m ≠ 0 → eval_two_var_poly n f x y = m →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤ c * Real.log (max (max H |(m : ℝ)|) 2)

def hyperelliptic_height_bound_with_prime_factors (n : ℕ) (c : ℝ) : Prop :=
  ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ root_count_with_degree_correction ℂ n f →
    ∀ (H : ℝ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ m u x y : ℤ, (∀ i, |(f.coeff i : ℝ)| ≤ H) →
      m ≠ 0 → u ≠ 0 → (∀ p ∈ u.natAbs.primeFactors, p ∈ S) → IsCoprime x y →
      eval_two_var_poly n f x y = m * u →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
        c * (Real.log (max (max H |(m : ℝ)|) 2) + ∑ p ∈ S, Real.log p)

def polynomial_power_bound_computable_height_bounds_2 (k H c : ℕ) : Prop :=
  ∀ f : ℤ[X], f.natDegree ≤ k → (∀ i, |f.coeff i| ≤ (H : ℤ)) → 2 ≤ (f.rootSet ℂ).ncard →
    ∀ (x y : ℤ) (m : ℕ), 2 ≤ |y| → f.eval x = y ^ m → m ≤ c

def uniform_bound_predicate (C : ℕ → ℕ) : Prop := ∀ d, bezout_height_bound d (C d)

def uniform_bound_predicate_alt (C : ℕ → ℕ) : Prop := ∀ d, height_bound_triple_square d (C d)

def uniform_bound_property_a_def (C : ℕ → ℕ) : Prop := ∀ d, height_bound_cubic_root d (C d)

def uniform_bound_property_b_def (C : ℕ → ℕ) : Prop := ∀ d, height_bound_two_mth_power_diff d (C d)

def uniform_bound_property_c_def (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d k, 3 ≤ k → power_integral_point_height_bound d k {2} (C d k)

def uniform_bound_property_d_def (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d k, 2 ≤ k → power_integral_point_height_bound d k {m | 3 ≤ m} (C d k)

def asymptotic_bound_property_def (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ d n N : ℕ, ∀ ε : ℝ, 3 ≤ n → 1 / ((N : ℝ) + 1) ≤ ε → rat_approximation_height_bound_valuation_height_bounds_5 d n ε (C d n N)

def uniform_bound_property_e_def (C : ℕ → ℕ) : Prop := ∀ d, height_bound_three_term_superelliptic d (C d)

def elliptic_curve_height_bound_property (c : ℕ) : Prop := elliptic_curve_height_bound_computable_height_bounds_2 c

def uniform_hyperelliptic_height_bound_function (C : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → hyperelliptic_height_bound n (C n)

def uniform_hyperelliptic_height_bound_with_prime_factors_function (C : ℕ → ℕ) : Prop := ∀ n, 3 ≤ n → hyperelliptic_height_bound_with_prime_factors n (C n)

def uniform_polynomial_power_bound_function (C : ℕ → ℕ → ℕ) : Prop := ∀ k H, polynomial_power_bound_computable_height_bounds_2 k H (C k H)

end computable_height_bounds_2
