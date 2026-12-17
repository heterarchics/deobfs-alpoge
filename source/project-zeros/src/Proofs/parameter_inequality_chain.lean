module

public import Mathlib

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.reindexing_and_parameter_bounds

theorem parameter_inequality_chain_reindexing_and_parameter_bounds {T Θ o N₃ N₄ : ℝ} (hT : 100 ≤ T) (hΘ : 100 ≤ Θ) (h_scaled_bound_le_threshold : Θ ^ 602000 ≤ T) (ho : 0 ≤ o)
    (ho' : o ≤ T ^ (-(3 / 5 : ℝ))) (hN₃ : 1 ≤ N₃) (h_param_ineq_3 : N₃ ≤ Θ ^ 301) (h_iterate_bound_7 : 1 ≤ N₄) :
    Θ ^ 3 * o + T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧ N₃ ≤ T ^ (1 / 2000 : ℝ) ∧
      Real.sqrt N₃ * (Θ ^ 3 * o + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧
      Real.sqrt N₄ * (Real.sqrt N₃ * (Θ ^ 3 * o + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ))) +
          T ^ (-(9 / 10 : ℝ)) ≤ Θ ^ 100 * Real.sqrt (N₃ * N₄) * (o + T ^ (-(9 / 10 : ℝ))) := by
  have valuation_subring_integral : 0 < T := by linarith
  have h_defect_lower_bound : 1 ≤ Θ := by linarith
  set u : ℝ := T ^ (-(1 / 10 : ℝ)) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos valuation_subring_integral _
  have hu1 : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have house_pow_le_pow_house : ∀ k : ℕ, T ^ (-((k : ℝ) / 10)) = u ^ k := by
    intro k
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    congr 1
    ring
  have h5 : T ^ (-(1 / 2 : ℝ)) = u ^ 5 := by rw [← house_pow_le_pow_house 5]; norm_num
  have reduction_coordinate_height_dichotomy : T ^ (-(3 / 5 : ℝ)) = u ^ 6 := by rw [← house_pow_le_pow_house 6]; norm_num
  have h_sub_ne_zero : T ^ (-(9 / 10 : ℝ)) = u ^ 9 := by rw [← house_pow_le_pow_house 9]; norm_num
  have eval_sum_result : u ^ 10 * T = 1 := by
    rw [← house_pow_le_pow_house 10]
    have e : (-(((10 : ℕ) : ℝ) / 10)) = -1 := by norm_num
    rw [e, Real.rpow_neg_one, inv_mul_cancel₀ valuation_subring_integral.ne']
  set a : ℝ := Θ ^ 154 * u with a_norm_sq
  have ha0 : 0 ≤ a := by positivity
  have ha : a ≤ 1 / 4 := by
    have hb : Θ ^ 1540 * 4 ^ 10 ≤ T := by
      calc Θ ^ 1540 * 4 ^ 10 ≤ Θ ^ 1540 * Θ ^ 10 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_left₀ (by norm_num) (by linarith) 10
        _ = Θ ^ 1550 := by ring
        _ ≤ Θ ^ 602000 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
        _ ≤ T := h_scaled_bound_le_threshold
    have e : a ^ 10 * T = Θ ^ 1540 * (u ^ 10 * T) := by rw [a_norm_sq]; ring
    rw [eval_sum_result, mul_one] at e
    have h1 : (a ^ 10 * 4 ^ 10) * T ≤ 1 * T := by
      have : (a ^ 10 * 4 ^ 10) * T = (a ^ 10 * T) * 4 ^ 10 := by ring
      rw [this, e]
      linarith
    have h2 : a ^ 10 * 4 ^ 10 ≤ 1 := le_of_mul_le_mul_right h1 valuation_subring_integral
    have h3 : a ^ 10 ≤ (1 / 4) ^ 10 := by
      have : ((1 : ℝ) / 4) ^ 10 = 1 / 4 ^ 10 := by norm_num
      rw [this, le_div_iff₀ (by positivity)]
      exact h2
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h3
  have eta_in_interval : u ^ 4 ≤ u := pow_le_of_le_one hu0.le hu1 (by norm_num)
  have hensel_iteration_witness : u ≤ a := by
    rw [a_norm_sq]
    exact le_mul_of_one_le_left hu0.le (one_le_pow₀ h_defect_lower_bound)
  have theta_cubed_bound : Θ ^ 3 * u ≤ a := by
    rw [a_norm_sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_defect_lower_bound (by norm_num)) hu0.le
  have h_power_bound_14 : Θ ^ 151 * u ^ 4 ≤ a := by
    rw [a_norm_sq]
    exact mul_le_mul (pow_le_pow_right₀ h_defect_lower_bound (by norm_num)) eta_in_interval (by positivity) (by positivity)
  rw [reduction_coordinate_height_dichotomy] at ho'
  rw [h5, h_sub_ne_zero]
  have h_u_le_pow5 : 0 ≤ u ^ 5 := by positivity
  have p1 : Θ ^ 3 * o ≤ Θ ^ 3 * u ^ 6 := mul_le_mul_of_nonneg_left ho' (by positivity)
  have q_bracket_bound : Θ ^ 3 * u ^ 6 ≤ (1 / 4) * u ^ 5 := by
    have : Θ ^ 3 * u ^ 6 = (Θ ^ 3 * u) * u ^ 5 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (theta_cubed_bound.trans ha) h_u_le_pow5
  have pm_identity : u ^ 9 ≤ (1 / 4) * u ^ 5 := by
    have : u ^ 9 = u ^ 4 * u ^ 5 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right ((eta_in_interval.trans hensel_iteration_witness).trans ha) h_u_le_pow5
  have h_unit_valuation : Real.sqrt N₃ ≤ Θ ^ 151 := by
    have h := Real.sqrt_le_sqrt (show N₃ ≤ (Θ ^ 151) ^ 2 by
      calc N₃ ≤ Θ ^ 301 := h_param_ineq_3
        _ ≤ Θ ^ 302 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
        _ = (Θ ^ 151) ^ 2 := by ring)
    rwa [Real.sqrt_sq (by positivity)] at h
  have h_o_nonneg : 0 ≤ Θ ^ 3 * o + u ^ 9 := by positivity
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ Θ ^ 602000) h_scaled_bound_le_threshold (by norm_num : (0 : ℝ) ≤ 1 / 2000)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      show ((602000 : ℕ) : ℝ) * (1 / 2000) = ((301 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    linarith
  · have r1 : Real.sqrt N₃ * (Θ ^ 3 * o + u ^ 9) ≤ Θ ^ 151 * (Θ ^ 3 * u ^ 6 + u ^ 9) :=
      mul_le_mul h_unit_valuation (by linarith) h_o_nonneg (by positivity)
    have r2 : Θ ^ 151 * (Θ ^ 3 * u ^ 6 + u ^ 9) = (Θ ^ 154 * u) * u ^ 5 + (Θ ^ 151 * u ^ 4) * u ^ 5 := by ring
    have real_inequality_convexity : (Θ ^ 154 * u) * u ^ 5 ≤ (1 / 4) * u ^ 5 := mul_le_mul_of_nonneg_right ha h_u_le_pow5
    have zmod4_eval_ring_hom : (Θ ^ 151 * u ^ 4) * u ^ 5 ≤ (1 / 4) * u ^ 5 := mul_le_mul_of_nonneg_right (h_power_bound_14.trans ha) h_u_le_pow5
    linarith
  · set b : ℝ := u ^ 9 with b_def_2
    have hb : 0 ≤ b := by positivity
    have h3 : 1 ≤ Real.sqrt N₃ := Real.one_le_sqrt.mpr hN₃
    have h4 : 1 ≤ Real.sqrt N₄ := Real.one_le_sqrt.mpr h_iterate_bound_7
    rw [Real.sqrt_mul (by linarith : (0 : ℝ) ≤ N₃)]
    set n0_times_c0_cubed_bound := Real.sqrt N₃
    set delta_le_v0_times_two_pow_T := Real.sqrt N₄
    have hP : 1 ≤ n0_times_c0_cubed_bound * delta_le_v0_times_two_pow_T := one_le_mul_of_one_le_of_one_le h3 h4
    have h_x_le_shift : delta_le_v0_times_two_pow_T ≤ n0_times_c0_cubed_bound * delta_le_v0_times_two_pow_T := le_mul_of_one_le_left (by linarith) h3
    have h_theta_ge_100 : Θ ^ 3 ≤ Θ ^ 100 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
    have three_le_theta_pow : (3 : ℝ) ≤ Θ ^ 100 := le_trans (by linarith) (le_self_pow₀ h_defect_lower_bound (by norm_num))
    have s1 : (n0_times_c0_cubed_bound * delta_le_v0_times_two_pow_T) * (Θ ^ 3 * o) ≤ (n0_times_c0_cubed_bound * delta_le_v0_times_two_pow_T) * (Θ ^ 100 * o) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_theta_ge_100 ho) (by positivity)
    have s2 : delta_le_v0_times_two_pow_T * b ≤ (n0_times_c0_cubed_bound * delta_le_v0_times_two_pow_T) * b := mul_le_mul_of_nonneg_right h_x_le_shift hb
    have main_theorem_chain_2_main_implication_chains : b ≤ (n0_times_c0_cubed_bound * delta_le_v0_times_two_pow_T) * b := le_mul_of_one_le_left hb hP
    have main_theorem_chain_3_main_implication_chains : 3 * ((n0_times_c0_cubed_bound * delta_le_v0_times_two_pow_T) * b) ≤ Θ ^ 100 * ((n0_times_c0_cubed_bound * delta_le_v0_times_two_pow_T) * b) := mul_le_mul_of_nonneg_right three_le_theta_pow (by positivity)
    have e1 : delta_le_v0_times_two_pow_T * (n0_times_c0_cubed_bound * (Θ ^ 3 * o + b) + b) + b = (n0_times_c0_cubed_bound * delta_le_v0_times_two_pow_T) * (Θ ^ 3 * o) + (n0_times_c0_cubed_bound * delta_le_v0_times_two_pow_T) * b + delta_le_v0_times_two_pow_T * b + b := by ring
    have e2 : Θ ^ 100 * (n0_times_c0_cubed_bound * delta_le_v0_times_two_pow_T) * (o + b) = (n0_times_c0_cubed_bound * delta_le_v0_times_two_pow_T) * (Θ ^ 100 * o) + Θ ^ 100 * ((n0_times_c0_cubed_bound * delta_le_v0_times_two_pow_T) * b) := by ring
    rw [e1, e2]
    linarith

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.reindexing_and_parameter_bounds
