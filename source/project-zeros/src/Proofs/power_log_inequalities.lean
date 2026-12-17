module

public import Proofs.log_power_asymptotics_2

@[expose] public section

noncomputable section

open Filter Real spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.large_parameter_existence.asymptotic_log_power_lemmas

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.large_parameter_existence.power_bound_inequalities

theorem power_bound_via_log (A c₀ x : ℝ) (hA : 0 ≤ A) (hc : 8 * A + 40 ≤ c₀) (hx : 2 ^ 11 ≤ x) :
    (2 : ℝ) ^ (⌈(2 * A + 7) * logb 2 x⌉₊ + 10) ≤ (x ^ c₀) ^ ((1 : ℝ) / 4) := by
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hg := pow_two_ceil_logb2_add_ten_le_x_pow_P (2 * A + 7) x (by linarith) hx1
  rw [← rpow_mul hx0.le]
  have e : x ^ (2 * A + 7 + 3) ≤ x ^ (c₀ * (1 / 4)) := rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have e2 : x ^ (2 * A + 7 + 3) = x ^ (2 * A + 7) * x ^ 3 := by rw [rpow_add hx0, rpow_three_eq_pow_three]
  have eval_rename_sum_inr_eq_aeval_map : x ≤ x ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ x - 1) hx0.le)
      (by linarith : (0 : ℝ) ≤ x + 1)]
  have hp : 0 ≤ x ^ (2 * A + 7) := rpow_nonneg hx0.le _
  have bounded_rational_projection_from_linear_map : (2 : ℝ) ^ 11 * x ^ (2 * A + 7) ≤ x ^ 3 * x ^ (2 * A + 7) :=
    mul_le_mul_of_nonneg_right (le_trans hx eval_rename_sum_inr_eq_aeval_map) hp
  calc _ ≤ (2 : ℝ) ^ 11 * x ^ (2 * A + 7) := hg
    _ ≤ x ^ 3 * x ^ (2 * A + 7) := bounded_rational_projection_from_linear_map
    _ = x ^ (2 * A + 7 + 3) := by rw [e2, mul_comm]
    _ ≤ _ := e

theorem pow_ceil_logb_lower_bound (A x : ℝ) (hA : 0 ≤ A) (hx : 2 ^ 11 ≤ x) :
    (2 : ℝ) ^ (⌈(2 * A + 7) * logb 2 x⌉₊ + 10) ≤ x ^ (2 * A + 8) := by
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hg := pow_two_ceil_logb2_add_ten_le_x_pow_P (2 * A + 7) x (by linarith) hx1
  have hp : 0 ≤ x ^ (2 * A + 7) := rpow_nonneg hx0.le _
  have e : x ^ (2 * A + 8) = x ^ (2 * A + 7) * x := by
    rw [show 2 * A + 8 = (2 * A + 7) + 1 by ring, rpow_add hx0, rpow_one]
  rw [e]
  calc _ ≤ (2 : ℝ) ^ 11 * x ^ (2 * A + 7) := hg
    _ ≤ x * x ^ (2 * A + 7) := mul_le_mul_of_nonneg_right hx hp
    _ = _ := mul_comm _ _

theorem neg_pow_ceil_logb_upper_bound (A x : ℝ) (hA : 0 ≤ A) (hx : 2 ^ 11 ≤ x) :
    x ^ (-(2 * A + 8)) ≤ 1 / (2 : ℝ) ^ (⌈(2 * A + 7) * logb 2 x⌉₊ + 10) := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx
  rw [rpow_neg hx0.le, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by positivity) (pow_ceil_logb_lower_bound A x hA hx)

theorem neg_pow_le_fiftieth (A x : ℝ) (hA : 0 ≤ A) (hx : 2 ^ 11 ≤ x) : x ^ (-(2 * A + 8)) ≤ 1 / 50 := by
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
  have hx0 : (0 : ℝ) < x := by linarith
  rw [rpow_neg hx0.le, inv_eq_one_div]
  have h : x ^ (1 : ℝ) ≤ x ^ (2 * A + 8) := rpow_le_rpow_of_exponent_le hx1 (by linarith)
  rw [rpow_one] at h
  exact one_div_le_one_div_of_le (by norm_num) (le_trans (le_trans (by norm_num) hx) h)

theorem pow_abs_bound_via_c0 (aQ c₀ x : ℝ) (hc : |aQ| + 40 ≤ c₀) (hx : 1 ≤ x) : x ^ aQ ≤ (x ^ c₀) ^ 7 := by
  have hx0 : (0 : ℝ) < x := by linarith
  have h7 : (x ^ c₀) ^ 7 = x ^ (c₀ * 7) := by
    rw [← rpow_mul_natCast hx0.le]; norm_num
  rw [h7]
  exact rpow_le_rpow_of_exponent_le hx (by linarith [le_abs_self aQ, abs_nonneg aQ])

theorem sqrt_pow_bound_via_c0 (aQ c₀ x : ℝ) (hc : |aQ| + 40 ≤ c₀) (hx : 1 ≤ x) :
    Real.sqrt (x ^ aQ) ≤ x ^ (100 * c₀) := by
  have hx0 : (0 : ℝ) < x := by linarith
  rw [sqrt_eq_rpow, ← rpow_mul hx0.le]
  exact rpow_le_rpow_of_exponent_le hx (by linarith [le_abs_self aQ, abs_nonneg aQ])

theorem mul_pow_le_pow_shift (c₀ x D : ℝ) (hx : 1 ≤ x) (hD : D ≤ x ^ (c₀ - 3)) : D * x ^ 3 ≤ x ^ c₀ := by
  have hx0 : (0 : ℝ) < x := by linarith
  have e : x ^ c₀ = x ^ (c₀ - 3) * x ^ 3 := by rw [← rpow_three_eq_pow_three, ← rpow_add hx0, sub_add_cancel]
  rw [e]
  exact mul_le_mul_of_nonneg_right hD (by positivity)

theorem linear_combination_pow_bound (x : ℝ) (hx : 1 ≤ x) (numeric_bound : 51 ≤ x ^ (0.1 : ℝ)) : 50 * x ^ (0.9 : ℝ) + 1 ≤ x := by
  have hx0 : (0 : ℝ) < x := by linarith
  have e : x ^ (0.9 : ℝ) * x ^ (0.1 : ℝ) = x := by rw [← rpow_add hx0]; norm_num
  have h1 : 1 ≤ x ^ (0.9 : ℝ) := one_le_rpow hx (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left numeric_bound (by linarith : (0 : ℝ) ≤ x ^ (0.9 : ℝ))
  linarith

theorem pow_add_one_le_pow_nat (a x : ℝ) (c : ℕ) (hx : 2 ≤ x) (hc : |a| + 3 ≤ (c : ℝ)) : x ^ a + 1 ≤ x ^ c := by
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  rw [← rpow_natCast]
  have h1 : x ^ a ≤ x ^ |a| := rpow_le_rpow_of_exponent_le hx1 (le_abs_self a)
  have h2 : 1 ≤ x ^ |a| := one_le_rpow hx1 (abs_nonneg a)
  have h3 : x ^ (|a| + 1) ≤ x ^ (c : ℝ) := rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have e : x ^ (|a| + 1) = x ^ |a| * x := by rw [rpow_add hx0, rpow_one]
  have h4 : 2 * x ^ |a| ≤ x ^ |a| * x := by nlinarith
  linarith

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.large_parameter_existence.power_bound_inequalities
