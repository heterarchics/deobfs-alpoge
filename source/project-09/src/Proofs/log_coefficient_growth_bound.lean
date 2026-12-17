import Proofs.nonarchimedean_coeff_bounds_2

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.nonarchimedean_coefficient_bounds

private theorem log_tau_upper_bound (r n : ℕ) : Real.log (tau_at_rho r n) ≤ r * ((scaled_power_r_n r n : ℝ) + 1) := by
  have h0 : (0 : ℝ) < (scaled_power_r_n r n : ℝ) + 1 := by positivity
  have h1 := Real.log_le_sub_one_of_pos h0
  unfold tau_at_rho
  push_cast
  rw [Real.log_pow]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg r)

private theorem log_power_lcm_bound (r n : ℕ) (hn : 1 ≤ n) (hr : r + 1 ≤ n) :
    Real.log (((n + 1) ^ r * coeff_magnitude_bound n : ℕ) : ℝ) ≤ 2 * n * (n + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr' : (r : ℝ) + 1 ≤ n := by exact_mod_cast hr
  have ha := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n + 1 by positivity)
  have hb := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by positivity)
  have hl : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  unfold coeff_magnitude_bound
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

theorem log_coefficient_growth_bound_nonarchimedean_coefficient_bounds_3 : log_coefficient_growth_bound_nonarchimedean_coefficient_bounds_2 := by
  intro r n hn hr
  have hR : (1 : ℝ) ≤ tau_at_rho r n := by
    exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hK : (1 : ℝ) ≤ (((n + 1) ^ r * coeff_magnitude_bound n : ℕ) : ℝ) := by
    have : 1 ≤ (n + 1) ^ r * coeff_magnitude_bound n :=
      Nat.one_le_iff_ne_zero.mpr (by unfold coeff_magnitude_bound; positivity)
    exact_mod_cast this
  have l_eq_x := log_tau_upper_bound r n
  have h_main_goal := log_power_lcm_bound r n hn hr
  have h_log_pow_eq : 0 ≤ Real.log (tau_at_rho r n) := Real.log_nonneg hR
  unfold height_bound_expression_nonarchimedean_coefficient_bounds
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  set K : ℝ := (((n + 1) ^ r * coeff_magnitude_bound n : ℕ) : ℝ)
  have h1 : (tau_at_rho r n : ℝ) * Real.log (tau_at_rho r n) ≤ tau_at_rho r n * (r * ((scaled_power_r_n r n : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left l_eq_x (by positivity)
  have h2 : ((r * power_r_n r n * tau_at_rho r n : ℕ) : ℝ) * Real.log K ≤
      ((r * power_r_n r n * tau_at_rho r n : ℕ) : ℝ) * (2 * n * (n + 1)) :=
    mul_le_mul_of_nonneg_left h_main_goal (by positivity)
  push_cast at h1 h2 ⊢
  linarith

end bounded_height_framework.decomposition_data_divisor_weight_renamings.nonarchimedean_coefficient_bounds
