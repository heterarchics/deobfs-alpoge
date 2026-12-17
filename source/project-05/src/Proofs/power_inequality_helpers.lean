module
public import Proofs.factorial_growth_bound_2

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

namespace power_inequality_2ab_2

theorem power_inequality_2ab (a b k n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : 1 ≤ k) (hn : n ≤ 2 * k) :
    2 * a * b ^ n ≤ (2 * a * b ^ 2) ^ k := by
  rw [mul_pow, ← pow_mul]
  apply Nat.mul_le_mul
  · calc 2 * a = (2 * a) ^ 1 := (pow_one _).symm
      _ ≤ (2 * a) ^ k := Nat.pow_le_pow_right (by omega) hk
  · exact Nat.pow_le_pow_right hb (by omega)

end power_inequality_2ab_2

open power_inequality_2ab_2 in
theorem power_inequality_module : power_inequality_2ab_2 := by
  intro A B n hA hB hn
  set h := n / 2 with hh
  have etale_lifting_3 : 1 ≤ B ^ 2 := Nat.one_le_pow _ _ hB
  have hc : 1 ≤ A * B ^ 2 := Nat.mul_le_mul hA etale_lifting_3
  have hn' : 4 * (A * B ^ 2) ≤ n := by rw [← mul_assoc]; exact hn
  clear hn
  have h_one_le_prod_2 : 1 ≤ A * B ^ n := Nat.mul_le_mul hA (Nat.one_le_pow _ _ hB)
  have norm_le_one_2 : 2 * A * B ^ 2 ≤ h + 1 := by
    have e2 : 2 * A * B ^ 2 = 2 * (A * B ^ 2) := by ring
    rw [e2]
    omega
  have hk : 1 ≤ n - h := by omega
  have transfer_prop_a : n ≤ 2 * (n - h) := by omega
  have hsum : h + (n - h) = n := by omega
  have hfac : h.factorial * (h + 1) ^ (n - h) ≤ n.factorial := by
    have key : h.factorial * (h + 1) ^ (n - h) ≤ (h + (n - h)).factorial :=
      Nat.factorial_mul_pow_le_factorial
    rwa [hsum] at key
  have house_pow_le_pow_house : (2 * A * B ^ 2) ^ (n - h) ≤ (h + 1) ^ (n - h) := Nat.pow_le_pow_left norm_le_one_2 _
  have log_bound_2 := power_inequality_2ab A B (n - h) n hA hB hk transfer_prop_a
  have hf1 : (h + 1) ^ (n - h) ≤ h.factorial * (h + 1) ^ (n - h) :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos h)
  have : 2 * A * B ^ n = 2 * (A * B ^ n) := by ring
  omega

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
