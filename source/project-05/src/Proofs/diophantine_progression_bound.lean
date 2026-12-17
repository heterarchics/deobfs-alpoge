module
public import Proofs.binomial_p_adic_valuation

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Polynomial

theorem diophantine_progression_k_bounded_by_64 {n d k y l : ℕ} (h : ap_product_is_perfect_power n d k y l) (hl : 3 ≤ l)
    (hH : arithmetic_progression_last_term n d k * arithmetic_progression_last_term n d k < k ^ 3) : k < 64 := by
  by_contra hk
  push Not at hk
  obtain ⟨hn, moller_character_formula, -, -, hy⟩ := h
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (k / 2) (by omega)
  have hpk : p ≤ k := by omega
  have hkp : k < 2 * p := by omega
  set H := arithmetic_progression_last_term n d k with h_height_def
  have factorial_smul_divided_power : d < p := by
    by_contra hd
    push Not at hd
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h_log_height_bound_10 : m * p ≤ H := by
      simp only [h_height_def, arithmetic_progression_last_term, Nat.add_sub_cancel]
      exact (Nat.mul_le_mul_left m hd).trans (Nat.le_add_left _ _)
    have h1 : m * (m + 2) ≤ 2 * (m * p) := by
      rw [← mul_assoc, mul_comm 2 m, mul_assoc]
      exact Nat.mul_le_mul_left m (by omega)
    have h2 : (m * (m + 2)) * (m * (m + 2)) < 4 * (m + 1) ^ 3 := by
      have := Nat.mul_le_mul h1 h1
      have := Nat.mul_le_mul h_log_height_bound_10 h_log_height_bound_10
      nlinarith
    have hm : 63 ≤ m := by omega
    nlinarith [Nat.mul_le_mul hm hm]
  have hpd : p.Coprime d := Nat.coprime_of_lt_prime moller_character_formula.ne' factorial_smul_divided_power hp
  have hHp : H < p ^ 2 := by
    have h4 : H * H < p ^ 2 * p ^ 2 := by
      have tk_plus_one_le : 16 * k ^ 3 ≤ k ^ 4 := by
        rw [pow_succ k 3, mul_comm (k ^ 3) k]
        exact Nat.mul_le_mul_right _ (by omega)
      have : k ^ 4 ≤ (2 * p) ^ 4 := Nat.pow_le_pow_left hkp.le 4
      nlinarith
    exact Nat.mul_self_lt_mul_self_iff.mp h4
  have h_factorization_7 := binomial_coeff_p_adic_exact_small (d := d) k hn hp hHp
  have hlo := card_arith_progression_divisibility_lower (d := d) n k hp.pos hpd
  have hhi := card_arith_progression_divisibility_upper (d := d) n k hp.pos hpd
  have k_div_p_eq : k / p = 1 := by
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hy, Nat.factorization_pow] at h_factorization_7
  simp only [Finsupp.smul_apply, smul_eq_mul] at h_factorization_7
  rw [k_div_p_eq] at hlo hhi
  rcases Nat.eq_zero_or_pos (y.factorization p) with h0 | h0
  · rw [h0, mul_zero] at h_factorization_7
    omega
  · have : 3 ≤ l * y.factorization p := le_trans hl (Nat.le_mul_of_pos_right l h0)
    omega

end valuation_height_bounds_4
