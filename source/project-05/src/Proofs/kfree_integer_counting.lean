module
public import Proofs.height_lower_bound_framework
public import Proofs.vojta_inequality_conjecture

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial

def k_free_integer (k : ℕ) (n : ℤ) : Prop := n ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ k ∣ n

open scoped Classical in
def count_kfree_evals (f : ℤ[X]) (k X : ℕ) : ℕ := {m ∈ Finset.Icc 1 X | k_free_integer k (f.eval ((m : ℕ) : ℤ))}.card

def count_roots_mod_n (f : ℤ[X]) (n : ℕ) : ℕ := {x ∈ Finset.range n | (n : ℤ) ∣ f.eval ((x : ℕ) : ℤ)}.card

def count_divisibility_in_range (f : ℤ[X]) (n X : ℕ) : ℕ := {m ∈ Finset.Icc 1 X | (n : ℤ) ∣ f.eval ((m : ℕ) : ℤ)}.card

def dirichlet_series_root_count (f : ℤ[X]) (k : ℕ) : ℝ :=
  ∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) * count_roots_mod_n f (d ^ k) / (d : ℝ) ^ k

def small_prime_square_divisor (f : ℤ[X]) (m : ℕ) : Prop :=
  f.eval ((m : ℕ) : ℤ) ≠ 0 ∧ ∃ p : ℕ, p.Prime ∧ m < p ^ 2 ∧ (p : ℤ) ^ 2 ∣ f.eval ((m : ℕ) : ℤ)

open scoped Classical in
def count_small_prime_square_divisors (f : ℤ[X]) (X : ℕ) : ℕ := {m ∈ Finset.Icc 1 X | small_prime_square_divisor f m}.card

def prod_nu_pow (f : ℤ[X]) (S : Finset ℤ) : ℤ[X] := ∏ s ∈ S, f.comp (X + C s)

def separable_poly_log_height_bound (n : ℕ) (δ A : ℝ) : Prop :=
  ∀ g : ℤ[X], g.natDegree = n → (g.map (Int.castRingHom ℚ)).Separable → ∀ B : ℝ,
    (∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ B) → ∀ a b : ℤ, IsCoprime a b → b * valuation_height_bounds_4.homogenized_polynomial_value g a b ≠ 0 →
      A * (1 + B) ≤ Real.log (max |(a : ℝ)| |(b : ℝ)|) →
        ((n : ℝ) - 1 - δ) * Real.log (max |(a : ℝ)| |(b : ℝ)|) ≤
          Real.log (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (b * valuation_height_bounds_4.homogenized_polynomial_value g a b).natAbs)

end bounded_height_framework.squarefree_value_density_3
