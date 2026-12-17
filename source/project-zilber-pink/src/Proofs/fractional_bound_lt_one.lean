module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace additive_combinatorics_sieve.Field.field_galois_approximation.fractional_and_quadratic_lower_bounds

theorem fractional_bound_lt_one {T G e Λ R' N S K d c : ℝ} (hT : 100 ≤ T) (h_ideal_gen_prop : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T)
    (hΛ : (G / e) ^ 20 ≤ Λ) (hR' : 0 ≤ R') (h_r_le_four_n : R' ≤ 10 * T ^ 2 / e) (valuation_bound_submodule_2 : 0 ≤ N) (hN : N ≤ T)
    (hc0 : 0 ≤ c) (hc : c ≤ T) (moller_character_formula : 0 ≤ d) (hd : d ≤ T) (hS : S = G + R' + 2) (hK : K = e ^ 2 / (8 * S)) :
    1 / 10 + d * (G + c * (N + 1) + c * S * (2 * S / e)) / (K * Λ) < 1 := by
  have valuation_subring_integral : 0 < T := by linarith
  have h_min_spec : 0 < G := by linarith
  have h_ramification_tower : e * T ≤ 1 := by rwa [le_div_iff₀ valuation_subring_integral] at he1
  set Q := G / e with q_zero_eq
  have canonical_in_open : G ≤ Q := by rw [q_zero_eq, le_div_iff₀ he]; nlinarith
  have a_mem_q : T * T ≤ Q := by
    rw [q_zero_eq, le_div_iff₀ he]; nlinarith
  have q_ge_four : 10 ^ 4 ≤ Q := by nlinarith
  have h_q_plus_one_bound : 1 ≤ Q := by linarith
  have h_log_height_nonneg_2 : 0 < Q := by linarith
  have h_circuit_bound : T ≤ Q := by nlinarith
  have h_deriv_eq_sum : 1 ≤ e * Q := by rw [q_zero_eq, mul_div_cancel₀ _ he.ne']; linarith
  have h_r_le_ten_q_sq : R' ≤ 10 * Q ^ 2 := by
    have h1 : 10 * T ^ 2 / e ≤ 10 * Q ^ 2 := by
      rw [div_le_iff₀ he]
      have : T ^ 2 ≤ Q * G := by nlinarith
      nlinarith
    linarith
  have hS0 : 0 < S := by rw [hS]; linarith
  have subharmonic_implication : S ≤ 13 * Q ^ 2 := by rw [hS]; nlinarith
  have h3 : 1 / e ≤ Q := by rw [div_le_iff₀ he]; linarith
  have hS2 : S ^ 2 ≤ 169 * Q ^ 4 := by nlinarith
  have main_implication_13 : S * (2 * S / e) ≤ 338 * Q ^ 5 := by
    have h2 : S * (2 * S / e) = 2 * S ^ 2 * (1 / e) := by field_simp
    rw [h2]
    have : 0 ≤ 1 / e := by positivity
    have h4 : 2 * S ^ 2 * (1 / e) ≤ 2 * (169 * Q ^ 4) * Q := by gcongr
    nlinarith
  have h_nonneg_27 : 0 ≤ S * (2 * S / e) := by positivity
  have h_pow_ineq_2 : Q ≤ Q ^ 5 := by
    calc Q = Q ^ 1 := (pow_one Q).symm
      _ ≤ Q ^ 5 := pow_le_pow_right₀ h_q_plus_one_bound (by norm_num)
  have h_q_pow_le_pow : Q ^ 2 ≤ Q ^ 5 := pow_le_pow_right₀ h_q_plus_one_bound (by norm_num)
  have hinner : G + c * (N + 1) + c * S * (2 * S / e) ≤ 400 * Q ^ 6 := by
    have pow_le_house_pow : c * (N + 1) ≤ Q * (Q + 1) := by
      apply mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have imag_lower_bound : c * S * (2 * S / e) ≤ Q * (338 * Q ^ 5) := by
      rw [mul_assoc]; exact mul_le_mul (by linarith) main_implication_13 h_nonneg_27 (by linarith)
    have reduction_coordinate_height_dichotomy : Q * (338 * Q ^ 5) = 338 * Q ^ 6 := by ring
    have a6_ne_zero : Q * (Q + 1) = Q ^ 2 + Q := by ring
    have pow_sq_le_pow_six : Q ^ 2 ≤ Q ^ 6 := pow_le_pow_right₀ h_q_plus_one_bound (by norm_num)
    have h_pow_le_19 : Q ≤ Q ^ 6 := by
      calc Q = Q ^ 1 := (pow_one Q).symm
        _ ≤ Q ^ 6 := pow_le_pow_right₀ h_q_plus_one_bound (by norm_num)
    linarith
  have h_sum_nonneg_11 : 0 ≤ G + c * (N + 1) + c * S * (2 * S / e) := by positivity
  have hnum : d * (G + c * (N + 1) + c * S * (2 * S / e)) ≤ 400 * Q ^ 7 := by
    have := mul_le_mul (show d ≤ Q by linarith) hinner h_sum_nonneg_11 h_log_height_nonneg_2.le
    have h7 : Q * (400 * Q ^ 6) = 400 * Q ^ 7 := by ring
    linarith
  have hK0 : 0 < K := by rw [hK]; positivity
  have hden : Q ^ 16 / 104 ≤ K * Λ := by
    have h_lambda_nonneg_3 : Q ^ 20 ≤ Λ := hΛ
    have h_spectral_bound : 1 / (104 * Q ^ 4) ≤ K := by
      rw [hK, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 1 ≤ e ^ 2 * Q ^ 2 := by
        calc (1 : ℝ) ≤ (e * Q) ^ 2 := one_le_pow₀ h_deriv_eq_sum
          _ = e ^ 2 * Q ^ 2 := by ring
      linarith only [mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 104 * Q ^ 2 by positivity), subharmonic_implication]
    calc Q ^ 16 / 104 = 1 / (104 * Q ^ 4) * Q ^ 20 := by field_simp
      _ ≤ K * Λ := mul_le_mul h_spectral_bound h_lambda_nonneg_3 (by positivity) hK0.le
  have w_den_pos : 0 < Q ^ 16 / 104 := by positivity
  have h_ratio_in_oval : d * (G + c * (N + 1) + c * S * (2 * S / e)) / (K * Λ) ≤ 400 * Q ^ 7 / (Q ^ 16 / 104) :=
    div_le_div₀ (by positivity) hnum w_den_pos hden
  have hfin : 400 * Q ^ 7 / (Q ^ 16 / 104) ≤ 1 / 2 := by
    rw [div_le_iff₀ w_den_pos]
    have h_sub_ne_zero : (10 : ℝ) ^ 36 ≤ Q ^ 9 := by
      calc (10 : ℝ) ^ 36 = (10 ^ 4) ^ 9 := by norm_num
        _ ≤ Q ^ 9 := pow_le_pow_left₀ (by norm_num) q_ge_four 9
    have pow_k_eq_16 : Q ^ 16 = Q ^ 7 * Q ^ 9 := by ring
    rw [pow_k_eq_16]
    have h7 : 0 < Q ^ 7 := by positivity
    have hB : (83200 : ℝ) ≤ Q ^ 9 := le_trans (by norm_num) h_sub_ne_zero
    have hm := mul_le_mul_of_nonneg_left hB h7.le
    linarith
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation.fractional_and_quadratic_lower_bounds
