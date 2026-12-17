module
public import Mathlib

@[expose] public section

namespace additive_combinatorics_sieve

theorem entropy_fraction_lt_one {T G e Λ R' B' S K : ℝ} (hT : 100 ≤ T) (h_ideal_gen_prop : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T)
    (hΛ : (G / e) ^ 20 ≤ Λ) (hR' : 0 ≤ R') (h_r_le_four_n : R' ≤ 10 * T ^ 2 / e) (hB' : 0 ≤ B')
    (bound_le_m : B' ≤ 2000 * (T + 1)) (hS : S = G + R' + 2) (hK : K = e ^ 2 / (8 * S)) :
    1 / 10 + (G + B' + 2000 * S * (2 * S / e)) / (K * Λ) < 1 := by
  have valuation_subring_integral : 0 < T := by linarith
  have h_min_spec : 0 < G := by linarith
  have h_ramification_tower : e * T ≤ 1 := by rwa [le_div_iff₀ valuation_subring_integral] at he1
  have one_lt_e : e ≤ 1 := by nlinarith
  set Q := G / e with q_zero_eq
  have h_reindex_eq : T ≤ 1 / e := by rw [le_div_iff₀ he]; linarith
  have canonical_in_open : G ≤ Q := by rw [q_zero_eq, le_div_iff₀ he]; nlinarith
  have a_mem_q : T * T ≤ Q := by
    rw [q_zero_eq, le_div_iff₀ he]; nlinarith
  have q_ge_four : 10 ^ 4 ≤ Q := by nlinarith
  have h_q_plus_one_bound : 1 ≤ Q := by linarith
  have h_log_height_nonneg_2 : 0 < Q := by linarith
  have h_deriv_eq_sum : 1 ≤ e * Q := by rw [q_zero_eq, mul_div_cancel₀ _ he.ne']; linarith
  have h_r_le_ten_q_sq : R' ≤ 10 * Q ^ 2 := by
    have h1 : 10 * T ^ 2 / e ≤ 10 * Q ^ 2 := by
      rw [div_le_iff₀ he]
      have : T ^ 2 ≤ Q * G := by nlinarith
      nlinarith
    linarith
  have hS0 : 0 < S := by rw [hS]; linarith
  have subharmonic_implication : S ≤ 13 * Q ^ 2 := by rw [hS]; nlinarith
  have hnum : G + B' + 2000 * S * (2 * S / e) ≤ 10 ^ 6 * Q ^ 5 := by
    have h2 : 2000 * S * (2 * S / e) = 4000 * S ^ 2 * (1 / e) := by field_simp; ring
    have h3 : 1 / e ≤ Q := by rw [div_le_iff₀ he]; linarith
    have hS2 : S ^ 2 ≤ 169 * Q ^ 4 := by nlinarith
    have h4 : 4000 * S ^ 2 * (1 / e) ≤ 4000 * (169 * Q ^ 4) * Q := by
      have : 0 ≤ 1 / e := by positivity
      gcongr
    have h_pow_ineq_2 : Q ≤ Q ^ 5 := by
      calc Q = Q ^ 1 := (pow_one Q).symm
        _ ≤ Q ^ 5 := pow_le_pow_right₀ h_q_plus_one_bound (by norm_num)
    nlinarith
  have hK0 : 0 < K := by rw [hK]; positivity
  have hden : Q ^ 16 / 104 ≤ K * Λ := by
    have h_lambda_nonneg_3 : Q ^ 20 ≤ Λ := hΛ
    have h_spectral_bound : 1 / (104 * Q ^ 4) ≤ K := by
      rw [hK, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 1 ≤ e ^ 2 * Q ^ 2 := by nlinarith
      nlinarith
    calc Q ^ 16 / 104 = 1 / (104 * Q ^ 4) * Q ^ 20 := by field_simp
      _ ≤ K * Λ := mul_le_mul h_spectral_bound h_lambda_nonneg_3 (by positivity) hK0.le
  have w_den_pos : 0 < Q ^ 16 / 104 := by positivity
  have h_ratio_in_oval : (G + B' + 2000 * S * (2 * S / e)) / (K * Λ) ≤ 10 ^ 6 * Q ^ 5 / (Q ^ 16 / 104) :=
    div_le_div₀ (by positivity) hnum w_den_pos hden
  have hfin : 10 ^ 6 * Q ^ 5 / (Q ^ 16 / 104) ≤ 1 / 2 := by
    rw [div_le_iff₀ w_den_pos]
    have hd_one_one : (10 : ℝ) ^ 44 ≤ Q ^ 11 := by
      calc (10 : ℝ) ^ 44 = (10 ^ 4) ^ 11 := by norm_num
        _ ≤ Q ^ 11 := pow_le_pow_left₀ (by norm_num) q_ge_four 11
    have pow_k_eq_16 : Q ^ 16 = Q ^ 5 * Q ^ 11 := by ring
    rw [pow_k_eq_16]
    have h5 : 0 < Q ^ 5 := by positivity
    have hB : (208000000 : ℝ) ≤ Q ^ 11 := le_trans (by norm_num) hd_one_one
    have hm := mul_le_mul_of_nonneg_left hB h5.le
    linarith
  linarith

theorem binary_entropy_sqrt_bound {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.binEntropy x ≤ 3 * √x := by
  rcases h0.eq_or_lt with rfl | hx
  · simp
  have hs : 0 < √x := Real.sqrt_pos.mpr hx
  have hsx : √x * √x = x := Real.mul_self_sqrt h0
  have h_log_nonneg_14 : Real.log x⁻¹ ≤ 2 * (√x)⁻¹ := by
    have hx' : x⁻¹ = ((√x)⁻¹) ^ 2 := by rw [inv_pow, Real.sq_sqrt h0]
    rw [hx', Real.log_pow]
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
    push_cast
    linarith
  have h_log_two_nonneg : Real.log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith))
  have hs1 : √x ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hxs : x ≤ √x := by nlinarith
  have hb : Real.binEntropy x = x * Real.log x⁻¹ + (1 - x) * Real.log (1 - x)⁻¹ := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def, Real.log_inv, Real.log_inv]
    ring
  have main_hypothesis_bundle_instance : x * Real.log x⁻¹ ≤ 2 * √x := by
    have := mul_le_mul_of_nonneg_left h_log_nonneg_14 h0
    have he : x * (2 * (√x)⁻¹) = 2 * √x := by field_simp; nlinarith
    linarith
  have height_of_pair_u_one : (1 - x) * Real.log (1 - x)⁻¹ ≤ x := by
    have := mul_le_mul_of_nonneg_left h_log_two_nonneg (by linarith : (0 : ℝ) ≤ 1 - x)
    have kernel_nonzero : (1 - x) ≠ 0 := by linarith
    have he : (1 - x) * ((1 - x)⁻¹ - 1) = x := by rw [mul_sub, mul_inv_cancel₀ kernel_nonzero]; ring
    linarith
  linarith

end additive_combinatorics_sieve
