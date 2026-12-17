module
public import Proofs.base_hypotheses_log_bounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.base_hypotheses.Base

variable {T h Y witt_vector_root_data Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y witt_vector_root_data Θ η s c K n)
include b

theorem ratio_plus_correction_bounded {R₀ a ρ rr o C₁ : ℝ} (ha : a = 7 / 5 * h) (rho_cont_diff : 1 ≤ ρ) (hρ : ρ ≤ 3 * Θ)
    (hR₀ : R₀ ≤ a * ρ * (12 * K * Θ ^ 4) + 3) (h_threshold_count_nonneg : 0 ≤ rr) (h_r_le_r_prime : rr ≤ witt_vector_root_data) (h_o_nonneg : 0 ≤ o) (h_eq_image : o ≤ 1)
    (hC₁ : |C₁| ≤ K) : R₀ / (a * ρ) + C₁ * (Real.sqrt (rr + 1) * o + T⁻¹ + 1) ≤ Θ ^ 6 := by
  subst ha
  have hT := b.sc_T_lower_bound
  have valuation_subring_integral := b.base_T_strictly_positive
  have iterated_tower_bounds_2 : T ^ 2 ≤ T ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have lam_ge_hundred : 100 * T ≤ h := by linarith [b.t_pow_le_h, mul_le_mul_of_nonneg_right hT valuation_subring_integral.le]
  have h_mul_le_rho : h * 1 ≤ h * ρ := mul_le_mul_of_nonneg_left rho_cont_diff (by linarith)
  have hpos : 0 < 7 / 5 * h * ρ := by nlinarith
  have hinv : 1 / (7 / 5 * h * ρ) ≤ 1 / (2 * T) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h_inv_half_eq : 1 / (2 * T) = T⁻¹ / 2 := by ring
  have hΘ := b.hundred_le_Theta
  have two_k_sq_le_theta : 2 * K ^ 2 ≤ Θ := by linarith [b.c_ge_1000, b.c_le_bound, b.w_le_theta, sq_nonneg K]
  have hr1 : 0 ≤ rr + 1 := by linarith
  have height_of_finite_family_nonneg := Real.sqrt_nonneg (rr + 1)
  have height_of_pair_u_one := Real.sq_sqrt hr1
  have hK0 : 0 ≤ K := by linarith [b.k_lower_bound_2]
  have h_bound_product : K * Real.sqrt (rr + 1) ≤ Θ := by
    by_contra hc
    push_neg at hc
    have hm := mul_lt_mul'' hc hc (by linarith) (by linarith)
    have e : K * Real.sqrt (rr + 1) * (K * Real.sqrt (rr + 1)) = K ^ 2 * Real.sqrt (rr + 1) ^ 2 := by ring
    rw [height_of_pair_u_one] at e
    have hA : K ^ 2 * (rr + 1) ≤ K ^ 2 * (2 * Θ) :=
      mul_le_mul_of_nonneg_left (by linarith [b.w_le_theta]) (sq_nonneg K)
    have hB : 2 * K ^ 2 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right two_k_sq_le_theta (by linarith)
    nlinarith
  have step_mean_zero_16 : 0 ≤ T⁻¹ := inv_nonneg.mpr valuation_subring_integral.le
  have h_log_height_nonneg_4 : 0 ≤ Real.sqrt (rr + 1) * o + T⁻¹ := by positivity
  have hC : C₁ * (Real.sqrt (rr + 1) * o + T⁻¹ + 1) ≤ K * (Real.sqrt (rr + 1) * o + T⁻¹ + 1) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by linarith)).trans
      (mul_le_mul_of_nonneg_right hC₁ (by linarith))
  have h_inv_t_le_one_2 : T⁻¹ ≤ 1 := by
    nlinarith [mul_inv_cancel₀ (ne_of_gt valuation_subring_integral), mul_nonneg (by linarith : (0 : ℝ) ≤ T - 1) step_mean_zero_16]
  have h_sqrt_bound_11 : K * Real.sqrt (rr + 1) * o ≤ Θ * o := mul_le_mul_of_nonneg_right h_bound_product h_o_nonneg
  have opaque_proposition_trivial_proof : K * T⁻¹ ≤ K * 1 := mul_le_mul_of_nonneg_left h_inv_t_le_one_2 hK0
  have h3 : 3 ≤ 7 / 5 * h * ρ := by nlinarith
  have hR : R₀ / (7 / 5 * h * ρ) ≤ 12 * K * Θ ^ 4 + 1 := by
    rw [div_le_iff₀ hpos]; nlinarith
  have k_pow4_bound : K * Θ ^ 4 ≤ Θ * Θ ^ 4 := mul_le_mul_of_nonneg_right b.K_leq_Theta (by positivity)
  have theta_pow_le_sc : Θ ≤ Θ ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have pow_k_eq_16 : 16 * Θ ^ 5 ≤ Θ * Θ ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have bounded_height_and_index_main_implication : Θ * Θ ^ 4 = Θ ^ 5 := by ring
  have nonzero_weight_existence_main_implication_chains_2 : Θ * Θ ^ 5 = Θ ^ 6 := by ring
  nlinarith [b.K_leq_Theta]

theorem coefficient_times_correction_bound {a ρ rr o C₁ : ℝ} (ha : a = 7 / 5 * h) (rho_cont_diff : 1 ≤ ρ) (h_threshold_count_nonneg : 0 ≤ rr) (h_r_le_r_prime : rr ≤ witt_vector_root_data)
    (h_o_nonneg : 0 ≤ o) (hC₁ : |C₁| ≤ K) :
    C₁ * (Real.sqrt (rr + 1) * o + T⁻¹ + 1 / (a * ρ)) ≤ Θ * o + T ^ (-(9 / 10 : ℝ)) := by
  subst ha
  have hT := b.sc_T_lower_bound
  have valuation_subring_integral := b.base_T_strictly_positive
  have iterated_tower_bounds_2 : T ^ 2 ≤ T ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have lam_ge_hundred : 100 * T ≤ h := by linarith [b.t_pow_le_h, mul_le_mul_of_nonneg_right hT valuation_subring_integral.le]
  have h_mul_le_rho : h * 1 ≤ h * ρ := mul_le_mul_of_nonneg_left rho_cont_diff (by linarith)
  have hpos : 0 < 7 / 5 * h * ρ := by nlinarith
  have hinv : 1 / (7 / 5 * h * ρ) ≤ 1 / (2 * T) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h_inv_half_eq : 1 / (2 * T) = T⁻¹ / 2 := by ring
  have hΘ := b.hundred_le_Theta
  have two_k_sq_le_theta : 2 * K ^ 2 ≤ Θ := by linarith [b.c_ge_1000, b.c_le_bound, b.w_le_theta, sq_nonneg K]
  have hr1 : 0 ≤ rr + 1 := by linarith
  have height_of_finite_family_nonneg := Real.sqrt_nonneg (rr + 1)
  have height_of_pair_u_one := Real.sq_sqrt hr1
  have hK0 : 0 ≤ K := by linarith [b.k_lower_bound_2]
  have h_bound_product : K * Real.sqrt (rr + 1) ≤ Θ := by
    by_contra hc
    push_neg at hc
    have hm := mul_lt_mul'' hc hc (by linarith) (by linarith)
    have e : K * Real.sqrt (rr + 1) * (K * Real.sqrt (rr + 1)) = K ^ 2 * Real.sqrt (rr + 1) ^ 2 := by ring
    rw [height_of_pair_u_one] at e
    have hA : K ^ 2 * (rr + 1) ≤ K ^ 2 * (2 * Θ) :=
      mul_le_mul_of_nonneg_left (by linarith [b.w_le_theta]) (sq_nonneg K)
    have hB : 2 * K ^ 2 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right two_k_sq_le_theta (by linarith)
    nlinarith
  have step_mean_zero_16 : 0 ≤ T⁻¹ := inv_nonneg.mpr valuation_subring_integral.le
  have h_log_height_nonneg_4 : 0 ≤ Real.sqrt (rr + 1) * o + T⁻¹ := by positivity
  have hC : C₁ * (Real.sqrt (rr + 1) * o + T⁻¹ + 1 / (7 / 5 * h * ρ)) ≤
      K * (Real.sqrt (rr + 1) * o + T⁻¹ + 1 / (7 / 5 * h * ρ)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hC₁ (by positivity))
  have h_sqrt_bound_11 : K * Real.sqrt (rr + 1) * o ≤ Θ * o := mul_le_mul_of_nonneg_right h_bound_product h_o_nonneg
  have h_pow_le_35 : K * (1 / (7 / 5 * h * ρ)) ≤ K * (T⁻¹ / 2) := mul_le_mul_of_nonneg_left (hinv.trans h_inv_half_eq.le) hK0
  have hs : Θ ≤ s := by simpa using b.Theta_pow_le_s (k := 1) (by norm_num)
  have pfaffian_as_determinant_of_submatrix : s ≤ s ^ 10000 := b.s_le_s_pow_k (by norm_num)
  have h_unit_valuation : s ^ 10000 = T ^ (1 / 10 : ℝ) := by rw [b.s_pow_eq_T_pow]; norm_num
  have h_two_k_le_theta : 2 * K ≤ Θ := by nlinarith [b.c_ge_1000, b.c_le_bound, b.w_le_theta, b.k_lower_bound_2]
  have h_bound_ineq_2 : 2 * K * T⁻¹ ≤ T ^ (1 / 10 : ℝ) * T⁻¹ :=
    mul_le_mul_of_nonneg_right (by linarith) step_mean_zero_16
  have house_pow_le_pow_house : T ^ (-(9 / 10 : ℝ)) = T ^ (1 / 10 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add valuation_subring_integral]; norm_num
  have eK : K * (Real.sqrt (rr + 1) * o + T⁻¹ + 1 / (7 / 5 * h * ρ)) =
      K * Real.sqrt (rr + 1) * o + K * T⁻¹ + K * (1 / (7 / 5 * h * ρ)) := by ring
  have extract_a_component_from_tuple : K * (T⁻¹ / 2) = K * T⁻¹ / 2 := by ring
  have h_kt_inv_nonneg : 0 ≤ K * T⁻¹ := mul_nonneg hK0 step_mean_zero_16
  rw [house_pow_le_pow_house]
  linarith

theorem two_over_a_rho_le_t_inverse {a ρ : ℝ} (ha : a = 7 / 5 * h) (rho_cont_diff : 1 ≤ ρ) : 2 / (a * ρ) ≤ T⁻¹ := by
  subst ha
  have hT := b.sc_T_lower_bound
  have valuation_subring_integral := b.base_T_strictly_positive
  have iterated_tower_bounds_2 : T ^ 2 ≤ T ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have lam_ge_hundred : 100 * T ≤ h := by linarith [b.t_pow_le_h, mul_le_mul_of_nonneg_right hT valuation_subring_integral.le]
  have h_mul_le_rho : h * 1 ≤ h * ρ := mul_le_mul_of_nonneg_left rho_cont_diff (by linarith)
  have hpos : 0 < 7 / 5 * h * ρ := by nlinarith
  have hinv : 1 / (7 / 5 * h * ρ) ≤ 1 / (2 * T) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h_inv_half_eq : 1 / (2 * T) = T⁻¹ / 2 := by ring
  calc 2 / (7 / 5 * h * ρ) = 2 * (1 / (7 / 5 * h * ρ)) := by ring
    _ ≤ 2 * (T⁻¹ / 2) := by linarith
    _ = T⁻¹ := by ring

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.base_hypotheses.Base
