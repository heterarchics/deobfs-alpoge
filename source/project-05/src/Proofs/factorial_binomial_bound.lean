module
public import Proofs.arithmetic_progression_product

@[expose] public section

namespace valuation_height_bounds_4

private theorem factorial_pow_bound_succ {n : ℕ} (d : ℕ) (hn : 0 < n) :
    ∀ k : ℕ, d ^ k * Nat.factorial k ≤ arithmetic_progression_product n d (k + 1)
  | 0 => by simp [arithmetic_progression_product]; omega
  | k + 1 => by
    have ih := factorial_pow_bound_succ d hn k
    have reduce_polynomial_identity_to_S : (k + 1) * d ≤ n + (k + 1) * d := Nat.le_add_left _ _
    calc d ^ (k + 1) * Nat.factorial (k + 1) = (d ^ k * Nat.factorial k) * ((k + 1) * d) := by
          rw [pow_succ, Nat.factorial_succ]; ring
      _ ≤ arithmetic_progression_product n d (k + 1) * (n + (k + 1) * d) := Nat.mul_le_mul ih reduce_polynomial_identity_to_S
      _ = arithmetic_progression_product n d (k + 1 + 1) := by
          rw [arithmetic_progression_product, arithmetic_progression_product, Finset.prod_range_succ _ (k + 1)]

private theorem factorial_central_binom_product (k : ℕ) :
    Nat.factorial k * Nat.centralBinom k = ∏ i ∈ Finset.range k, (k + 1 + i) := by
  rw [← Nat.ascFactorial_eq_prod_range]
  have h1 : Nat.factorial k * (k + 1).ascFactorial k = Nat.factorial (2 * k) := by
    rw [Nat.factorial_mul_ascFactorial, two_mul]
  have h2 : Nat.centralBinom k * Nat.factorial k * Nat.factorial k = Nat.factorial (2 * k) := by
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * k) (k := k) (by omega)
    rwa [show 2 * k - k = k by omega, ← Nat.centralBinom_eq_two_mul_choose] at this
  have hpos : 0 < Nat.factorial k := Nat.factorial_pos k
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [h1, ← h2]
  ring

theorem factorial_pow_bound {n : ℕ} (d k : ℕ) (hn : 0 < n) :
    d ^ (k - 1) * Nat.factorial (k - 1) ≤ arithmetic_progression_product n d k := by
  cases k with
  | zero => simp [arithmetic_progression_product]
  | succ k => simpa using factorial_pow_bound_succ d hn k

theorem factorial_central_binom_bound {n k : ℕ} (main_result_q_submodule_and_formal_series : k < n) :
    Nat.factorial k * Nat.centralBinom k ≤ arithmetic_progression_product n 1 k := by
  rw [factorial_central_binom_product, arithmetic_progression_product]
  exact Finset.prod_le_prod fun i _ => by omega

end valuation_height_bounds_4
