module
public import Proofs.step_count_height_bounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.bounded_index_compression.polynomial_theta_error_bounds

theorem log_lower_bound_for_large_T {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) : 1000 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (by positivity) hT)]
  refine le_trans ?_ hT
  have h3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  calc Real.exp 1000 = Real.exp 1 ^ 1000 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ 3 ^ 1000 := by gcongr
    _ ≤ 10 ^ 1000 := by gcongr; norm_num
    _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)

theorem theta_power_times_const_le_T_inv {T Θ : ℝ} (hΘ : 100 ≤ Θ) (h_scaled_bound_le_threshold : Θ ^ (10 ^ 6 : ℕ) ≤ T ^ (1 / 10 ^ 5 : ℝ)) :
    Θ ^ 1000 * 10 ^ 100 ≤ T ^ (1 / 10 ^ 5 : ℝ) := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have h2 : (10 : ℝ) ^ 100 ≤ Θ ^ 999000 := by
    calc (10 : ℝ) ^ 100 = 100 ^ 50 := by norm_num
      _ ≤ Θ ^ 50 := by gcongr
      _ ≤ Θ ^ 999000 := pow_le_pow_right₀ h1 (by norm_num)
  calc Θ ^ 1000 * 10 ^ 100 ≤ Θ ^ 1000 * Θ ^ 999000 := by gcongr
    _ = Θ ^ (10 ^ 6 : ℕ) := by rw [← pow_add]; norm_num
    _ ≤ _ := h_scaled_bound_le_threshold

theorem T_inv_root_at_least_one {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) : 1 ≤ T ^ (1 / 10 ^ 5 : ℝ) :=
  Real.one_le_rpow (le_trans (one_le_pow₀ (by norm_num)) hT) (by norm_num)

theorem T_power_monotone_exponent {T a : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : 1 / 10 ^ 5 ≤ a) :
    T ^ (1 / 10 ^ 5 : ℝ) ≤ T ^ a :=
  Real.rpow_le_rpow_of_exponent_le (le_trans (one_le_pow₀ (by norm_num)) hT) ha

theorem theta_power_times_const_le_T_inv_1000 {T Θ : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ)
    (h_scaled_bound_le_threshold : Θ ^ (10 ^ 6 : ℕ) ≤ T ^ (1 / 10 ^ 5 : ℝ)) : Θ ^ 2000 * 10 ^ 200 ≤ T ^ (1 / 1000 : ℝ) := by
  have h0 : (0 : ℝ) ≤ T := le_trans (by positivity) hT
  have hp := theta_power_times_const_le_T_inv hΘ h_scaled_bound_le_threshold
  have h1 := T_inv_root_at_least_one hT
  have he : T ^ (1 / 1000 : ℝ) = (T ^ (1 / 10 ^ 5 : ℝ)) ^ (100 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
  rw [he]
  calc Θ ^ 2000 * 10 ^ 200 = (Θ ^ 1000 * 10 ^ 100) ^ 2 := by ring
    _ ≤ (T ^ (1 / 10 ^ 5 : ℝ)) ^ 2 := by gcongr
    _ ≤ (T ^ (1 / 10 ^ 5 : ℝ)) ^ (100 : ℕ) := pow_le_pow_right₀ h1 (by norm_num)

theorem T_neg_a_mul_T_a_eq_one {T a : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) : T ^ (-a) * T ^ a = 1 := by
  have h0 : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT
  rw [← Real.rpow_add h0]; simp

theorem scaled_theta_const_times_T_neg_b_le_T_neg_a {T Θ a b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ)
    (h_scaled_bound_le_threshold : Θ ^ (10 ^ 6 : ℕ) ≤ T ^ (1 / 10 ^ 5 : ℝ)) (hab : a + 1 / 10 ^ 5 ≤ b) :
    Θ ^ 1000 * 10 ^ 100 * T ^ (-b) ≤ T ^ (-a) := by
  have h0 : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT
  have hp := theta_power_times_const_le_T_inv hΘ h_scaled_bound_le_threshold
  have hs : T ^ (1 / 10 ^ 5 : ℝ) ≤ T ^ (b - a) := T_power_monotone_exponent hT (by linarith)
  have hb : T ^ (-a) = T ^ (b - a) * T ^ (-b) := by rw [← Real.rpow_add h0]; ring_nf
  rw [hb]
  have : 0 ≤ T ^ (-b) := Real.rpow_nonneg h0.le _
  nlinarith

theorem ceiling_step_count_linear_at_one_twentieth (n : ℕ) : (ceiling_step_count (1 / 20) n : ℝ) = 1200 * n := by
  unfold ceiling_step_count
  rw [show (60 : ℝ) * (n : ℝ) / (1 / 20) = ((1200 * n : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]
  push_cast; ring

theorem total_step_count_linear_at_one_twentieth (n : ℕ) : (total_step_count (1 / 20) n : ℝ) = 1202 * n := by
  unfold total_step_count; push_cast; rw [ceiling_step_count_linear_at_one_twentieth]; ring

theorem log_square_lower_bound {T h : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hh : T ^ (10 ^ 6 : ℕ) ≤ h) :
    T ^ 8 * Real.log (h * T ^ 2) * 10 ^ 12 ≤ h * T ^ 2 := by
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (by positivity) hT
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hy0 : 0 < h * T ^ 2 := by positivity
  have nonvanishing_log_representation : Real.log (h * T ^ 2) ≤ 2 * Real.sqrt (h * T ^ 2) := by
    have := Real.log_le_rpow_div hy0.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.sqrt_eq_rpow]; linarith
  have h_det_norm_lower_bound : 2 * 10 ^ 12 * T ^ 8 ≤ Real.sqrt (h * T ^ 2) := by
    rw [Real.le_sqrt (by positivity) hy0.le]
    have h_pow_le_6 : T ^ 15 ≤ h := le_trans (pow_le_pow_right₀ analytic_approx (by norm_num)) hh
    have hc : (4 * 10 ^ 24 : ℝ) ≤ T :=
      le_trans (by norm_num : (4 * 10 ^ 24 : ℝ) ≤ 10 ^ 25) ((pow_le_pow_right₀ (by norm_num) (by norm_num)).trans hT)
    calc (2 * 10 ^ 12 * T ^ 8) ^ 2 = 4 * 10 ^ 24 * T ^ 14 * T ^ 2 := by ring
      _ ≤ T * T ^ 14 * T ^ 2 := by gcongr
      _ = T ^ 15 * T ^ 2 := by ring
      _ ≤ h * T ^ 2 := by gcongr
  have hs := Real.mul_self_sqrt hy0.le
  have h_sqrt_pos := Real.sqrt_nonneg (h * T ^ 2)
  have cast_expansion_eq : 0 ≤ T ^ 8 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left nonvanishing_log_representation cast_expansion_eq, mul_le_mul_of_nonneg_right h_det_norm_lower_bound h_sqrt_pos]

theorem le_of_mul_le_of_one_le_x {c l n : ℝ} (hl : 1 ≤ l) (hc : 0 ≤ c) (h : c * l ≤ n) : c ≤ n := by nlinarith

theorem each_part_bounded_by_scaled_sum {K a b : ℝ} (hK : 10 ^ 12 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : K * (a + b) ≤ 1) :
    a * 10 ^ 12 ≤ 1 ∧ b * 10 ^ 12 ≤ 1 := by
  constructor <;> nlinarith

theorem T_neg_cube_root_times_theta_const_le_one {T Θ : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ)
    (h_scaled_bound_le_threshold : Θ ^ (10 ^ 6 : ℕ) ≤ T ^ (1 / 10 ^ 5 : ℝ)) : T ^ (-((1 / 3 : ℝ) ^ 5)) * (Θ * 10 ^ 10) ≤ 1 := by
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (by positivity) hT
  have g := scaled_theta_const_times_T_neg_b_le_T_neg_a hT hΘ h_scaled_bound_le_threshold (a := 0) (b := (1 / 3) ^ 5) (by norm_num)
  rw [neg_zero, Real.rpow_zero] at g
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have : Θ * 10 ^ 10 ≤ Θ ^ 1000 * 10 ^ 100 :=
    mul_le_mul (le_self_pow₀ h1 (by norm_num)) (by norm_num) (by norm_num) (by positivity)
  nlinarith [Real.rpow_nonneg valuation_subring_integral.le (-((1 / 3 : ℝ) ^ 5))]

end spectral_character_approximation.main_sieve_estimate.bounded_index_compression.polynomial_theta_error_bounds
