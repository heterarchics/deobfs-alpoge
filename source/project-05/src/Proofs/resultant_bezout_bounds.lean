module
public import Proofs.factorial_tower_bounds
public import Proofs.squarefree_value_density_3
public import Proofs.height_approximation_conditions

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
open Polynomial

def resultant_bezout_property : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree →
    f.resultant (derivative f) f.natDegree (f.natDegree - 1) ≠ 0 ∧
      ∃ u w : ℤ[X], u * f + w * derivative f = C (f.resultant (derivative f) f.natDegree (f.natDegree - 1))

def sylvester_coefficient_bound : Prop :=
  ∀ (f g : ℤ[X]) (m n B : ℕ), f.natDegree ≤ m → g.natDegree ≤ n → (∀ i, |f.coeff i| ≤ (B : ℤ)) →
    (∀ i, |g.coeff i| ≤ (B : ℤ)) → |f.resultant g m n| ≤ (((m + n).factorial * B ^ (m + n) : ℕ) : ℤ)

def bounded_discriminant_bezout : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∃ (u w : ℤ[X]) (D : ℤ), D ≠ 0 ∧ |D| ≤ (factorial_power_bound_computable_height_bound_parameters f.natDegree H : ℤ) ∧ u * f + w * derivative f = C D

def prime_factor_power_product_bound : Prop :=
  ∀ (f : ℤ[X]) (H k : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    1 ≤ k → ∀ d : ℕ, Squarefree d →
      count_roots_mod_n f (d ^ k) ≤ factorial_power_bound_to_k f.natDegree H k * f.natDegree ^ d.primeFactors.card

def real_power_inequality_2 : Prop :=
  ∀ r M n : ℕ, 1 ≤ M → 1 ≤ n →
    (r : ℝ) ^ n.primeFactors.card ≤ (tower_bound_computable_height_bound_parameters r M : ℝ) * (n : ℝ) ^ (1 / (M : ℝ))

def tail_sum_bound_computable_height_bound_parameters : Prop :=
  ∀ (M : ℕ) (s : ℝ), 1 ≤ M → 1 + 1 / (M : ℝ) ≤ s → ∀ Y Z : ℕ, 1 ≤ Y →
    ∑ d ∈ Finset.Ioc Y Z, (d : ℝ) ^ (-s) ≤ (M : ℝ) * (Y : ℝ) ^ (1 - s)

def euler_product_approximation : Prop :=
  ∀ (f : ℤ[X]) (k K M : ℕ), 2 ≤ k → 2 ≤ M →
    (∀ d : ℕ, Squarefree d → (count_roots_mod_n f (d ^ k) : ℝ) ≤ (K : ℝ) * (d : ℝ) ^ (1 / (M : ℝ))) →
      ∀ Y : ℕ, 1 ≤ Y →
        |dirichlet_series_root_count f k - ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * count_roots_mod_n f (d ^ k) / (d : ℝ) ^ k| ≤
          2 * (K : ℝ) * (Y : ℝ) ^ (1 + 1 / (M : ℝ) - k)

def separable_poly_squarefree_bound : Prop :=
  ∀ (f : ℤ[X]) (H k : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    1 ≤ k → ∀ d : ℕ, Squarefree d →
      (count_roots_mod_n f (d ^ k) : ℝ) ≤ ((factorial_power_bound_to_k f.natDegree H k * tower_bound_computable_height_bound_parameters f.natDegree 100 : ℕ) : ℝ) *
        (d : ℝ) ^ (1 / (100 : ℝ))

def evaluation_power_bounds_2 : Prop :=
  ∀ (f : ℤ[X]) (H N : ℕ), 1 ≤ f.natDegree → 1 ≤ N → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ m X : ℕ, 1 ≤ m → m ≤ X → f.eval ((m : ℕ) : ℤ) ≠ 0 →
      (2 : ℝ) ^ (f.eval ((m : ℕ) : ℤ)).natAbs.primeFactors.card ≤
        (tower_times_linear f.natDegree H N : ℝ) * (X : ℝ) ^ (1 / (4 * (N : ℝ)))

def composite_approximation_error_bound_computable_height_bound_parameters : Prop := approximation_error_bound_condition composite_bound_computable_height_bound_parameters

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
