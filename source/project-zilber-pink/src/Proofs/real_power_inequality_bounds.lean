module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.real_power_inequalities_2

theorem sc_T_lower_bound {r_val : ℝ} (hT : 100 ≤ r_val) : 100 ≤ r_val ^ 30 :=
  hT.trans (le_self_pow₀ (by linarith) (by norm_num))

theorem real_pow_le_div_hundred {r_val : ℝ} (hT : 100 ≤ r_val) {a b : ℤ} (hab : a + 1 ≤ b) : r_val ^ a ≤ r_val ^ b / 100 := by
  have h0 : 0 < r_val := by linarith
  have h1 : r_val ^ a = r_val ^ b * r_val ^ (a - b) := by rw [← zpow_add₀ h0.ne']; ring_nf
  have h2 : r_val ^ (a - b) ≤ r_val ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by linarith) (by omega)
  have h3 : r_val ^ (-1 : ℤ) ≤ 1 / 100 := by
    rw [zpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) hT
  have h4 : 0 ≤ r_val ^ b := zpow_nonneg h0.le _
  rw [h1]; nlinarith

theorem pow_thirty_mul_pow_rule (r_val : ℝ) (n : ℤ) : (r_val ^ 30) ^ n = r_val ^ (30 * n) := by
  rw [← zpow_natCast, ← zpow_mul]; norm_num

theorem bound_x_plus_one_times_pow {r_val x : ℝ} (hT : 100 ≤ r_val) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ r_val ^ 6) :
    (x + 1) * (r_val ^ 30) ^ (-8 : ℤ) ≤ r_val ^ (-200 : ℤ) := by
  have h0 : 0 < r_val := by linarith
  have hx3 : x ≤ r_val ^ 3 := by
    by_contra h
    push_neg at h
    have : (r_val ^ 3) ^ 2 < x ^ 2 := by
      exact pow_lt_pow_left₀ h (by positivity) (by norm_num)
    nlinarith
  have h4 : x + 1 ≤ r_val ^ (4 : ℤ) := by
    have e : r_val ^ 4 = r_val ^ 3 * r_val := pow_succ r_val 3
    have two_pow_le_ack_three : 1 ≤ r_val ^ 3 := one_le_pow₀ (by linarith)
    have : r_val ^ 3 + 1 ≤ r_val ^ 4 := by rw [e]; nlinarith
    exact_mod_cast (show x + 1 ≤ r_val ^ (4 : ℕ) by linarith)
  rw [pow_thirty_mul_pow_rule]
  have h5 : r_val ^ (4 : ℤ) * r_val ^ (30 * -8 : ℤ) = r_val ^ (-236 : ℤ) := by
    rw [← zpow_add₀ h0.ne']; norm_num
  have reduction_coordinate_height_dichotomy := real_pow_le_div_hundred hT (a := -236) (b := -200) (by norm_num)
  have h7 : 0 ≤ r_val ^ (30 * -8 : ℤ) := zpow_nonneg h0.le _
  have z_sub_x_ne_zero : 0 ≤ r_val ^ (-200 : ℤ) := zpow_nonneg h0.le _
  nlinarith

theorem bound_20beta_times_pow {r_val β : ℝ} (hT : 100 ≤ r_val) (hβ : 0 ≤ β) :
    20 * β * (r_val ^ 30) ^ (-20 : ℤ) ≤ β * r_val ^ (-140 : ℤ) := by
  have h0 : 0 < r_val := by linarith
  rw [pow_thirty_mul_pow_rule, show (30 : ℤ) * -20 = -600 by norm_num]
  have h1 := real_pow_le_div_hundred hT (a := -600) (b := -140) (by norm_num)
  have h2 : 0 ≤ r_val ^ (-140 : ℤ) := zpow_nonneg h0.le _
  have h3 := mul_le_mul_of_nonneg_left h1 hβ
  have h4 := mul_nonneg hβ h2
  nlinarith

theorem bound_t_x_plus_one_times_pow {r_val β t x : ℝ} (hT : 100 ≤ r_val) (height_of_finite_family_nonneg : 0 ≤ t) (ht : t ≤ β) (hx0 : 0 ≤ x)
    (hx : x ^ 2 ≤ r_val ^ 6) : t * (x + 1) * (r_val ^ 30) ^ (-8 : ℤ) ≤ β * r_val ^ (-140 : ℤ) := by
  have h0 : 0 < r_val := by linarith
  have h1 := bound_x_plus_one_times_pow hT hx0 hx
  have h2 := real_pow_le_div_hundred hT (a := -200) (b := -140) (by norm_num)
  have h3 : 0 ≤ r_val ^ (-140 : ℤ) := zpow_nonneg h0.le _
  have h4 : 0 ≤ (x + 1) * (r_val ^ 30) ^ (-8 : ℤ) := by positivity
  calc t * (x + 1) * (r_val ^ 30) ^ (-8 : ℤ) = t * ((x + 1) * (r_val ^ 30) ^ (-8 : ℤ)) := by ring
    _ ≤ β * r_val ^ (-140 : ℤ) := by nlinarith

theorem bound_pow_neg40_times_y_le_beta {r_val β shifted_family : ℝ} (hT : 100 ≤ r_val) (hβ : 0 ≤ β) (h_shifted_nonneg : 0 ≤ shifted_family)
    (effective_transfer_hyp : shifted_family ≤ β * r_val ^ 2) : r_val ^ (-40 : ℤ) * shifted_family ≤ β := by
  have h0 : 0 < r_val := by linarith
  have h1 : r_val ^ (-40 : ℤ) * r_val ^ (2 : ℤ) = r_val ^ (-38 : ℤ) := by rw [← zpow_add₀ h0.ne']; norm_num
  have h2 : r_val ^ (-38 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
  have h3 : 0 ≤ r_val ^ (-40 : ℤ) := zpow_nonneg h0.le _
  have h4 : (r_val ^ (2 : ℤ)) = r_val ^ 2 := by norm_cast
  calc r_val ^ (-40 : ℤ) * shifted_family ≤ r_val ^ (-40 : ℤ) * (β * r_val ^ 2) := mul_le_mul_of_nonneg_left effective_transfer_hyp h3
    _ = β * (r_val ^ (-40 : ℤ) * r_val ^ (2 : ℤ)) := by rw [h4]; ring
    _ ≤ β := by rw [h1]; nlinarith

theorem log_one_plus_h_le_T_sq_real_power_inequalities {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) : Real.log (1 + h) ≤ T ^ 2 := by
  have valuation_subring_integral : 0 < T := by linarith
  have h1 : 1 + h ≤ T ^ 63 := by
    have : T ^ 62 * 1 ≤ T ^ 62 * (T - 1) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have : 1 ≤ T ^ 62 := one_le_pow₀ (by linarith)
    nlinarith [pow_succ T 62]
  have h2 : Real.log (1 + h) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h2
  have h3 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos valuation_subring_integral
  push_cast at h2
  nlinarith

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.real_power_inequalities_2
