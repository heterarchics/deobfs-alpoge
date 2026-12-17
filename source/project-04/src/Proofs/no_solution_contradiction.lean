module
public import Proofs.sigma_four_lattice_decomp

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.sigma_four_decomposition

open diophantine_approximation_height_bounds Real

theorem no_solution_contradiction_proof : no_solution_contradiction := by
  intro p d M h G W W' I N Y hh hp hM hG hW hI hN trace_zero_2 h_jacobian_bound ideal_restriction_norm_bound term_qebrrd h_w_prime_times_w bound_monotone_exponent
  set l := loc_scale d h p with hl
  have h_log_nonneg_17 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hdl : 10 ^ 4 * (d * (Real.log p + 1)) ≤ l - 10 ^ 8 := by
    rw [hl]; unfold loc_scale
    have : (0 : ℝ) ≤ 10 ^ 4 * d * h := by positivity
    nlinarith
  have moller_character_formula : (0 : ℝ) ≤ d * (Real.log p + 1) := by positivity
  have h_ten_pow_le : (10 : ℝ) ^ 8 ≤ l := by linarith
  have h_last_bound_2 : (0 : ℝ) < l := by linarith
  have hMr : ((M : ℝ)) ^ 4 ≤ p := by exact_mod_cast hM
  have hp0 : (0 : ℝ) < p := lt_of_le_of_lt (by positivity) hp
  have hI0 : 0 < I := by
    rcases hI.lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at h_jacobian_bound; simp at h_jacobian_bound; linarith
  have log_height_nonneg_5 : 0 ≤ Y := by
    by_contra hc
    push Not at hc
    have : Y * N < 0 := mul_neg_of_neg_of_pos hc (by linarith)
    have : (0 : ℝ) ≤ p * I := by positivity
    linarith
  have p_minus_y_bound : (p : ℝ) ≤ 5 * l * (M : ℝ) ^ 2 * Y := by
    have h1 : (p : ℝ) * I ≤ 5 * l * (M : ℝ) ^ 2 * Y * I := by
      rw [← trace_zero_2]
      have := mul_le_mul_of_nonneg_left h_jacobian_bound log_height_nonneg_5
      nlinarith
    exact le_of_mul_le_mul_right h1 hI0
  have p_upper_bound : (p : ℝ) ≤ 25 * l ^ 2 * Y ^ 2 := by
    have h1 : (p : ℝ) * p ≤ (5 * l * (M : ℝ) ^ 2 * Y) ^ 2 := by
      rw [sq]; exact mul_le_mul p_minus_y_bound p_minus_y_bound hp0.le (le_trans hp0.le p_minus_y_bound)
    have h2 : (5 * l * (M : ℝ) ^ 2 * Y) ^ 2 = 25 * l ^ 2 * Y ^ 2 * (M : ℝ) ^ 4 := by ring
    have h3 : 25 * l ^ 2 * Y ^ 2 * (M : ℝ) ^ 4 ≤ 25 * l ^ 2 * Y ^ 2 * p :=
      mul_le_mul_of_nonneg_left hMr (by positivity)
    have h4 : (p : ℝ) * p ≤ 25 * l ^ 2 * Y ^ 2 * p := by linarith
    nlinarith
  have exp_le_height_bound : (2500 : ℝ) * l ^ 4 ≤ l ^ 30 := by
    have h1 : (2500 : ℝ) ≤ l ^ 26 :=
      le_trans (by norm_num) (le_trans h_ten_pow_le (le_self_pow₀ (by linarith) (by norm_num)))
    calc (2500 : ℝ) * l ^ 4 ≤ l ^ 26 * l ^ 4 := by
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = l ^ 30 := by ring
  have ten_l_le_y : 10 * l ≤ Y := by
    have h1 : (10 * l) ^ 2 < Y ^ 2 := by nlinarith
    exact (lt_of_pow_lt_pow_left₀ 2 log_height_nonneg_5 h1).le
  have h_r_bound_le_qy : 1 ≤ Y := by linarith
  have h_monotone_exponent := bound_monotone_exponent h_r_bound_le_qy
  have h_w'_pos : 0 < W' := by
    by_contra hc
    push Not at hc
    have : (p : ℝ) * W' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0.le hc
    linarith
  have h_log_bound_6 : -Real.log W ≤ l / 100 := by
    have := Real.log_le_log (inv_pos.mpr hW) term_qebrrd
    rwa [Real.log_inv, Real.log_exp] at this
  have log_inequality : Real.log W ≤ Real.log p + Real.log W' := by
    rw [← Real.log_mul hp0.ne' h_w'_pos.ne']
    exact Real.log_le_log hW h_w_prime_times_w
  have h_log_nonneg_13 : Real.log G ≤ 4 * Real.log 10 - 4 * Real.log W' - π * Y := by
    have h1 := Real.log_le_log hG h_monotone_exponent
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_div (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have h_log_four : 4 * Real.log (10 : ℝ) ≤ 10 ^ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)
    linarith
  have h_log7_bound : Real.log (7 : ℝ) ≤ 6 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 by norm_num)
    linarith
  have h_bounded_dep_13 : (d : ℝ) * Real.log (7 * p) ≤ 6 * (d * (Real.log p + 1)) := by
    rw [Real.log_mul (by norm_num) hp0.ne']
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  have h_log_le_self : Real.log l ≤ l := by
    have := Real.log_le_sub_one_of_pos h_last_bound_2
    linarith
  have h_log_y_eq : Real.log Y ≤ 99 + Y / 100 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < Y / 100 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 by norm_num)
    linarith
  have h_23 : Real.log (25 : ℝ) ≤ 24 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 25 by norm_num)
    linarith
  have h_log_le_pj : Real.log p ≤ 24 + 2 * l + 2 * (99 + Y / 100) := by
    have h1 := Real.log_le_log hp0 p_upper_bound
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have h_three_y_le_pi_y : 3 * Y ≤ π * Y := mul_le_mul_of_nonneg_right Real.pi_gt_three.le log_height_nonneg_5
  linarith

end valuation_height_bounds_4.main_result_and_hypothesis_chain.sigma_four_decomposition
