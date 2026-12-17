module
public import Proofs.kfree_integer_counting

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial

def approximation_error_bound_squarefree_value_density_3 : Prop :=
  ∀ (f : ℤ[X]) (n X : ℕ), 1 ≤ n →
    |(count_divisibility_in_range f n X : ℝ) - X * count_roots_mod_n f n / n| ≤ count_roots_mod_n f n

def eval_mod_divisibility : Prop :=
  ∀ (f : ℤ[X]) (a b : ℕ), a.Coprime b → count_roots_mod_n f (a * b) = count_roots_mod_n f a * count_roots_mod_n f b

def bezout_derivative_condition : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    ∃ (u w : ℤ[X]) (D : ℤ), D ≠ 0 ∧ u * f + w * derivative f = C D

def zmod_poly_reduction : Prop :=
  ∀ (f : ℤ[X]) (p : ℕ), p.Prime → ¬ (p : ℤ) ∣ f.leadingCoeff → count_roots_mod_n f p ≤ f.natDegree

def hensel_lemma_mod_arith : Prop :=
  ∀ (f u w : ℤ[X]) (D : ℤ), u * f + w * derivative f = C D → ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ D →
    ∀ j : ℕ, 1 ≤ j → count_roots_mod_n f (p ^ j) ≤ count_roots_mod_n f p

def squarefree_power_growth_bound : Prop :=
  ∀ (f : ℤ[X]) (k : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 1 ≤ k →
    ∃ C : ℕ, ∀ d : ℕ, Squarefree d → count_roots_mod_n f (d ^ k) ≤ C * f.natDegree ^ d.primeFactors.card

def real_power_inequality : Prop :=
  ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (r : ℝ) ^ n.primeFactors.card ≤ C * (n : ℝ) ^ ε

open scoped Classical in
def kth_power_radical : Prop :=
  ∀ (k : ℕ) (n : ℤ) (B : ℕ), 1 ≤ k → n ≠ 0 → n.natAbs ≤ B →
    ∑ d ∈ Finset.Icc 1 B with ((d : ℕ) : ℤ) ^ k ∣ n, ArithmeticFunction.moebius d = if k_free_integer k n then 1 else 0

open scoped Classical in
def squarefree_kth_power_divisor_count : Prop :=
  ∀ (k : ℕ) (n : ℤ) (B : ℕ), 1 ≤ k → n ≠ 0 →
    {d ∈ Finset.Icc 1 B | Squarefree d ∧ ((d : ℕ) : ℤ) ^ k ∣ n}.card ≤ 2 ^ n.natAbs.primeFactors.card

def smooth_divisor_existence : Prop :=
  ∀ d Y Z : ℕ, 1 ≤ Y → Y < d → (∀ p ∈ d.primeFactors, p ≤ Z) → ∃ e, e ∣ d ∧ Y < e ∧ e ≤ Y * Z

def tail_sum_bound_squarefree_value_density_3 : Prop :=
  ∀ s : ℝ, 1 < s → ∃ C : ℝ, ∀ Y Z : ℕ, 1 ≤ Y → ∑ d ∈ Finset.Ioc Y Z, (d : ℝ) ^ (-s) ≤ C * (Y : ℝ) ^ (1 - s)

def partial_sum_convergence_rate : Prop :=
  ∀ (f : ℤ[X]) (k : ℕ) (C ε : ℝ), 2 ≤ k → 0 < ε → ε < 1 →
    (∀ d : ℕ, Squarefree d → (count_roots_mod_n f (d ^ k) : ℝ) ≤ C * (d : ℝ) ^ ε) →
      ∃ C' : ℝ, ∀ Y : ℕ, 1 ≤ Y →
        |dirichlet_series_root_count f k - ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * count_roots_mod_n f (d ^ k) / (d : ℝ) ^ k| ≤
          C' * (Y : ℝ) ^ (1 + ε - k)

open scoped Classical in
def moebius_sum_bounds : Prop :=
  ∀ (f : ℤ[X]) (k Y X : ℕ), 1 ≤ k → f ≠ 0 →
    |(count_kfree_evals f k X : ℝ) - ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * count_divisibility_in_range f (d ^ k) X| ≤
      Y * f.natDegree + ∑ m ∈ Finset.Icc 1 X with
        (f.eval ((m : ℕ) : ℤ) ≠ 0 ∧ ∃ d : ℕ, Y < d ∧ Squarefree d ∧ (d : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ)),
        (2 : ℝ) ^ (f.eval ((m : ℕ) : ℤ)).natAbs.primeFactors.card

open scoped Classical in
def kth_power_divisor_count_bound : Prop :=
  ∀ (f : ℤ[X]) (k Y X : ℕ), 2 ≤ k → 1 ≤ Y →
    {m ∈ Finset.Icc 1 X | f.eval ((m : ℕ) : ℤ) ≠ 0 ∧
        ∃ d : ℕ, Y < d ∧ Squarefree d ∧ (d : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ)}.card ≤
      count_small_prime_square_divisors f X + ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X) with Squarefree e, count_divisibility_in_range f (e ^ 2) X

def moebius_function_bounds : Prop :=
  ∀ (f : ℤ[X]) (k Y X : ℕ), 1 ≤ k →
    |∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * count_divisibility_in_range f (d ^ k) X -
        X * ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * count_roots_mod_n f (d ^ k) / (d : ℝ) ^ k| ≤
      ∑ d ∈ Finset.Icc 1 Y with Squarefree d, (count_roots_mod_n f (d ^ k) : ℝ)

def counting_asymptotic : Prop :=
  ∀ (f : ℤ[X]) (k : ℕ) (η : ℝ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 2 ≤ k → 0 < η → η ≤ 1 / 8 →
    (∃ C : ℝ, ∀ X : ℕ, (count_small_prime_square_divisors f X : ℝ) ≤ C * (X : ℝ) ^ (1 - η)) →
      ∃ C : ℝ, ∀ X : ℕ, |(count_kfree_evals f k X : ℝ) - dirichlet_series_root_count f k * X| ≤ C * (X : ℝ) ^ (1 - η / 2)

open scoped Classical in
def sub_3 : Prop :=
  ∀ (P : ℕ → Prop) (η : ℝ) (l₀ M : ℕ), 0 < η → η ≤ 1 / 2 →
    (∀ m s t : ℕ, M ≤ m → l₀ < s → s + l₀ < t → (t : ℝ) ≤ (m : ℝ) ^ η → ¬ (P m ∧ P (m + s) ∧ P (m + t))) →
      ∃ C : ℝ, ∀ X : ℕ, ({m ∈ Finset.Icc 1 X | P m}.card : ℝ) ≤ C * (X : ℝ) ^ (1 - η)

end bounded_height_framework.squarefree_value_density_3
