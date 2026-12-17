module
public import Proofs.bounded_digits_prime_factor
public import Mathlib.Computability.Partrec

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

def smooth_bound_property (κ C : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k N : ℕ, 0 < N → N.Coprime g → nonzero_digit_count g N ≤ k →
    (N : ℝ) ≤ C g k * (radical_diophantine_approximation_height_bounds N : ℝ) ^ (κ g k)

def perfect_power_exponent_bound (Q : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k N y q : ℕ, N.Coprime g → nonzero_digit_count g N ≤ k → 2 ≤ y →
    N = y ^ q → q ≤ Q g k

def prime_factor_log_bound (L : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ k N : ℕ, 2 ≤ N → N.Coprime g → nonzero_digit_count g N ≤ k →
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ Real.log N ≤ L g k * p

def cumulative_kappa_sum (κ : ℕ → ℕ) (k : ℕ) : ℕ := ∑ n ∈ Finset.range (k + 2), κ n

def smooth_bound_coefficient (C κ : ℕ → ℕ) (g k : ℕ) : ℕ :=
  g * (∑ n ∈ Finset.range (k + 2), C n) * g.factorial ^ cumulative_kappa_sum κ k + g

def exponent_bound_for_power (C κ : ℕ → ℕ) (g k : ℕ) : ℕ :=
  max (cumulative_kappa_sum κ k) 1 + Nat.log 2 (max (smooth_bound_coefficient C κ g k) 1) + 1

def prime_factor_bound_coefficient (C κ : ℕ → ℕ) (g k : ℕ) : ℕ :=
  Nat.log 2 (max (smooth_bound_coefficient C κ g k) 1) + 1 + 2 * max (cumulative_kappa_sum κ k) 1

def smooth_bound_from_pointwise : Prop :=
  ∀ κ C : ℕ → ℕ, (∀ n : ℕ, 3 ≤ n → bounded_coefficient_property_valuation_height_bounds_5 n (κ n) (C n)) →
    smooth_bound_property (fun _ k ↦ cumulative_kappa_sum κ k) (smooth_bound_coefficient C κ)

def power_bound_from_pointwise : Prop :=
  ∀ κ C : ℕ → ℕ, (∀ n : ℕ, 3 ≤ n → bounded_coefficient_property_valuation_height_bounds_5 n (κ n) (C n)) →
    perfect_power_exponent_bound (exponent_bound_for_power C κ)

def prime_factor_bound_from_pointwise : Prop :=
  ∀ κ C : ℕ → ℕ, (∀ n : ℕ, 3 ≤ n → bounded_coefficient_property_valuation_height_bounds_5 n (κ n) (C n)) →
    prime_factor_log_bound (prime_factor_bound_coefficient C κ)

def computability_of_bounds_valuation_height_bounds_5_2 : Prop :=
  ∀ κ C : ℕ → ℕ, Computable κ → Computable C →
    Computable₂ (smooth_bound_coefficient C κ) ∧ Computable₂ (exponent_bound_for_power C κ) ∧
      Computable₂ (prime_factor_bound_coefficient C κ)

def smooth_bound_with_extra_hypothesis_valuation_height_bounds_5_2 : Prop :=
  ∀ κ C : ℕ → ℕ, (∀ n : ℕ, 3 ≤ n → bounded_coefficient_property_valuation_height_bounds_5 n (κ n) (C n)) → base_g_digit_representation →
    smooth_bound_property (fun _ k ↦ cumulative_kappa_sum κ k) (smooth_bound_coefficient C κ)

def power_bound_from_smooth_bound_valuation_height_bounds_5_3 : Prop :=
  ∀ κ C : ℕ → ℕ → ℕ, smooth_bound_property κ C →
    perfect_power_exponent_bound (fun g k ↦ max (κ g k) 1 + Nat.log 2 (max (C g k) 1) + 1)

def hillemann_pennycot_bound : Prop :=
  ∀ κ C : ℕ → ℕ → ℕ, smooth_bound_property κ C →
    prime_factor_log_bound (fun g k ↦ Nat.log 2 (max (C g k) 1) + 1 + 2 * max (κ g k) 1)

end valuation_height_bounds_4
