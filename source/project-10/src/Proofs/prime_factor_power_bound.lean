module
public import Proofs.abc_quality_growth_bound

public section

namespace valuation_height_bounds_4.abc_discriminant_gcd

private def prime_factor_weight (n p : ℕ) : ℝ := if p < 2 ^ (n + 1) then 2 else 1

private theorem prime_factor_weight_lower_bound (n : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    (2 : ℝ) ≤ prime_factor_weight n p * (p : ℝ) ^ (1 / ((n : ℝ) + 1)) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  unfold prime_factor_weight
  split_ifs with h
  · exact le_mul_of_one_le_right zero_le_two (Real.one_le_rpow hp' (by positivity))
  · rw [one_mul]
    have h2 : ((2 : ℝ) ^ (n + 1)) ^ (((n + 1 : ℕ) : ℝ)⁻¹) = 2 :=
      Real.pow_rpow_inv_natCast zero_le_two n.succ_ne_zero
    rw [← h2, one_div, ← Nat.cast_succ]
    gcongr
    exact_mod_cast not_lt.mp h

private theorem prime_factor_weight_product_bound (n m : ℕ) :
    ∏ p ∈ m.primeFactors, prime_factor_weight n p ≤ (2 : ℝ) ^ 2 ^ (n + 1) := by
  unfold prime_factor_weight
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  refine pow_le_pow_right₀ one_le_two ?_
  calc _ ≤ (Finset.range (2 ^ (n + 1))).card :=
        Finset.card_le_card fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    _ = 2 ^ (n + 1) := Finset.card_range _

private theorem prime_factor_power_product_le_m_power (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∏ p ∈ m.primeFactors, (p : ℝ) ^ (1 / ((n : ℝ) + 1)) ≤ (m : ℝ) ^ (1 / ((n : ℝ) + 1)) := by
  rw [Real.finsetProd_rpow _ _ (fun _ _ ↦ Nat.cast_nonneg _), ← Nat.cast_prod]
  gcongr
  exact Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

theorem prime_power_of_two_subexponential_abc_discriminant_gcd_2 : prime_power_of_two_subexponential_abc_discriminant_gcd_3 := by
  intro n m hm
  calc (2 : ℝ) ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, (2 : ℝ) :=
        (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ m.primeFactors, prime_factor_weight n p * (p : ℝ) ^ (1 / ((n : ℝ) + 1)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_two) fun p hp ↦
          prime_factor_weight_lower_bound n (Nat.prime_of_mem_primeFactors hp).one_le
    _ = (∏ p ∈ m.primeFactors, prime_factor_weight n p) *
          ∏ p ∈ m.primeFactors, (p : ℝ) ^ (1 / ((n : ℝ) + 1)) := Finset.prod_mul_distrib
    _ ≤ tower_2_pow n * (m : ℝ) ^ (1 / ((n : ℝ) + 1)) := by
        rw [tower_2_pow, Nat.cast_pow, Nat.cast_ofNat]
        exact mul_le_mul (prime_factor_weight_product_bound n m) (prime_factor_power_product_le_m_power n hm)
          (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)

end valuation_height_bounds_4.abc_discriminant_gcd
