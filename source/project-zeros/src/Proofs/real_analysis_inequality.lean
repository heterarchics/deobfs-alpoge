module

public import Proofs.base_hypotheses_log_bounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.base_hypotheses.Base

variable {T h Y witt_vector_root_data Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y witt_vector_root_data Θ η s c K n)
include b

theorem rat_integral_def {a ρ rr ν o r_real M M' R₀ C₁ C₃ : ℝ} (ha : a = 7 / 5 * h) (rho_cont_diff : 1 ≤ ρ) (hρ : ρ ≤ 3 * Θ)
    (hM' : M' = M * (rr + 1)) (hM1 : 1 ≤ M) (h_nonneg_12 : 0 ≤ ν) (h_sigma_nu_image : ν ^ 2 ≤ M * r_real) (h_o_nonneg : 0 ≤ o) (h_eq_image : o ≤ 1)
    (h_threshold_count_nonneg : 0 ≤ rr) (h_r_le_r_prime : rr ≤ witt_vector_root_data) (pow_nonneg_7 : R₀ = 0 ∨ 1 ≤ R₀) (hR₀ : R₀ ≤ a * ρ * (12 * K * Θ ^ 4) + 3)
    (h_main_result_11 : R₀ ≤ h * T) (hC₁ : |C₁| ≤ K) :
    C₁ * a * ρ * (rr + 1) * (ν + o + 1) ^ 2 + C₁ * R₀ * Real.log (2 * R₀) / (a * ρ) +
        C₁ * (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2) ≤
      (9 * |C₁| + |C₃| + 2) * h * M' * ρ * (r_real + 1) := by
  have hT := b.sc_T_lower_bound
  have norm_le_one_2 := b.h_at_least_one
  have hΘ := b.hundred_le_Theta
  have h_k_leq_theta := b.K_leq_Theta
  have hK1 := b.k_lower_bound_2
  have hK0 : 0 ≤ K := by linarith
  have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
  have valuation_subring_integral : 0 ≤ T := by linarith
  have h_c1_nonneg : 0 ≤ |C₁| := abs_nonneg _
  have nu_map_le_sub : 0 ≤ r_real := by
    by_contra hneg
    push_neg at hneg
    nlinarith [sq_nonneg ν]
  have cubic_lower_bound_3 : 1 ≤ M' := by rw [hM']; nlinarith
  have hP1 : 1 ≤ M' * ρ * (r_real + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le cubic_lower_bound_3 rho_cont_diff) (by linarith)
  have h_ceil_bound_8 : h ≤ h * M' * ρ * (r_real + 1) := by
    have e : h * M' * ρ * (r_real + 1) = h * (M' * ρ * (r_real + 1)) := by ring
    rw [e]
    exact le_mul_of_one_le_right (by linarith) hP1
  have h_log_height_nonneg_4 : 0 ≤ h * M' * ρ * (r_real + 1) := by linarith
  have hsq : (ν + o + 1) ^ 2 ≤ 3 * (ν ^ 2 + o ^ 2 + 1) := by
    nlinarith [sq_nonneg (ν - o), sq_nonneg (ν - 1), sq_nonneg (o - 1)]
  have surj_witness_3 : o ^ 2 ≤ 1 := by nlinarith
  have h_nonneg_prod : 0 ≤ M * r_real := mul_nonneg (by linarith) nu_map_le_sub
  have hS : (ν + o + 1) ^ 2 ≤ 6 * M * (r_real + 1) := by nlinarith
  have h_nonneg_product_43 : 0 ≤ 7 / 5 * h * ρ * (rr + 1) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hQ : 7 / 5 * h * ρ * (rr + 1) * (ν + o + 1) ^ 2 ≤ 42 / 5 * (h * M' * ρ * (r_real + 1)) := by
    rw [hM']
    calc 7 / 5 * h * ρ * (rr + 1) * (ν + o + 1) ^ 2 ≤ 7 / 5 * h * ρ * (rr + 1) * (6 * M * (r_real + 1)) :=
          mul_le_mul_of_nonneg_left hS h_nonneg_product_43
      _ = 42 / 5 * (h * (M * (rr + 1)) * ρ * (r_real + 1)) := by ring
  have height_eq_one_when_in_ring : C₁ * a * ρ * (rr + 1) * (ν + o + 1) ^ 2 ≤ 42 / 5 * (|C₁| * (h * M' * ρ * (r_real + 1))) := by
    have h_log_height_nonneg_2 : 0 ≤ a * ρ * (rr + 1) * (ν + o + 1) ^ 2 := by
      rw [ha]
      exact mul_nonneg h_nonneg_product_43 (sq_nonneg _)
    calc C₁ * a * ρ * (rr + 1) * (ν + o + 1) ^ 2 = C₁ * (a * ρ * (rr + 1) * (ν + o + 1) ^ 2) := by ring
      _ ≤ |C₁| * (a * ρ * (rr + 1) * (ν + o + 1) ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self _) h_log_height_nonneg_2
      _ ≤ |C₁| * (42 / 5 * (h * M' * ρ * (r_real + 1))) := mul_le_mul_of_nonneg_left (by rw [ha]; exact hQ) h_c1_nonneg
      _ = 42 / 5 * (|C₁| * (h * M' * ρ * (r_real + 1))) := by ring
  have hb2 : K * (12 * K * Θ ^ 4 + 1) * (2 * Θ) ≤ Θ ^ 8 := by
    have theta_pow_four_pos : 0 ≤ Θ ^ 4 := pow_nonneg h_cast_nonneg_4 4
    have hpos : 0 ≤ 12 * K * Θ ^ 4 + 1 := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) theta_pow_four_pos) zero_le_one
    have s0 : 12 * K * Θ ^ 4 + 1 ≤ 12 * Θ * Θ ^ 4 + 1 := by nlinarith [mul_le_mul_of_nonneg_right h_k_leq_theta theta_pow_four_pos]
    have s1 : K * (12 * K * Θ ^ 4 + 1) ≤ Θ * (12 * Θ * Θ ^ 4 + 1) := mul_le_mul h_k_leq_theta s0 hpos h_cast_nonneg_4
    have main_theorem_chain_2_main_implication_chains : Θ ^ 2 ≤ Θ ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have main_theorem_chain_3_main_implication_chains : 100 * Θ ^ 7 ≤ Θ ^ 8 := by
      have e : Θ ^ 8 = Θ * Θ ^ 7 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hΘ (pow_nonneg h_cast_nonneg_4 7)
    have hypotheses_implication_chain : 0 ≤ Θ ^ 7 := pow_nonneg h_cast_nonneg_4 7
    calc K * (12 * K * Θ ^ 4 + 1) * (2 * Θ) ≤ Θ * (12 * Θ * Θ ^ 4 + 1) * (2 * Θ) :=
          mul_le_mul_of_nonneg_right s1 (by linarith)
      _ = 24 * Θ ^ 7 + 2 * Θ ^ 2 := by ring
      _ ≤ Θ ^ 8 := by linarith
  have h_theta_pow_le_5 : Θ ^ 8 ≤ h := ((b.Theta_pow_le_s (by norm_num)).trans b.s_leq_T).trans b.base_T_leq_h
  have height_of_pair_u_one : C₁ * R₀ * Real.log (2 * R₀) / (a * ρ) ≤ h * M' * ρ * (r_real + 1) := by
    rcases pow_nonneg_7 with h0 | h1
    · rw [h0]
      simp only [mul_zero, zero_mul, zero_div]
      exact h_log_height_nonneg_4
    have hD : 140 ≤ a * ρ := by
      rw [ha]
      have := mul_le_mul_of_nonneg_left rho_cont_diff (by linarith : (0 : ℝ) ≤ 7 / 5 * h)
      linarith [b.base_T_leq_h]
    have l_pos : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
    have hL : Real.log (2 * R₀) ≤ 2 * Θ := by
      have l1 : Real.log (2 * R₀) ≤ Real.log (2 * (h * T)) := Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) b.base_hT_positive.ne'] at l1
      have choice_q_H_pi_bound : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith [b.log_hT_le_bound, b.w_le_theta, b.h_lower_bound_31]
    have h_nm : R₀ / (a * ρ) ≤ 12 * K * Θ ^ 4 + 1 := by
      rw [div_le_iff₀ (by linarith)]
      have e : (12 * K * Θ ^ 4 + 1) * (a * ρ) = a * ρ * (12 * K * Θ ^ 4) + a * ρ := by ring
      rw [e]
      linarith
    have h_r4_rank_nonneg : 0 ≤ R₀ / (a * ρ) := div_nonneg (by linarith) (by linarith)
    have log_height_nonneg : 0 ≤ R₀ / (a * ρ) * Real.log (2 * R₀) := mul_nonneg h_r4_rank_nonneg l_pos
    have hY : R₀ / (a * ρ) * Real.log (2 * R₀) ≤ (12 * K * Θ ^ 4 + 1) * (2 * Θ) :=
      mul_le_mul h_nm hL l_pos (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) (pow_nonneg h_cast_nonneg_4 4)) zero_le_one)
    calc C₁ * R₀ * Real.log (2 * R₀) / (a * ρ) = C₁ * (R₀ / (a * ρ) * Real.log (2 * R₀)) := by ring
      _ ≤ |C₁| * (R₀ / (a * ρ) * Real.log (2 * R₀)) := mul_le_mul_of_nonneg_right (le_abs_self _) log_height_nonneg
      _ ≤ K * ((12 * K * Θ ^ 4 + 1) * (2 * Θ)) := mul_le_mul hC₁ hY log_height_nonneg hK0
      _ = K * (12 * K * Θ ^ 4 + 1) * (2 * Θ) := by ring
      _ ≤ h * M' * ρ * (r_real + 1) := (hb2.trans h_theta_pow_le_5).trans h_ceil_bound_8
  have log_nonneg_14 : 0 ≤ Real.log (h * T ^ 2) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le norm_le_one_2 (one_le_pow₀ (by linarith)))
  have h_le_smul_symm : Real.log (h * T ^ 2) ≤ 2 * Θ := by
    have e : h * T ^ 2 = (h * T) * T := by ring
    rw [e, Real.log_mul b.base_hT_positive.ne' (by linarith)]
    linarith [b.log_hT_le_bound, b.log_T_le_bound, b.w_le_theta]
  have hr1 : 0 ≤ rr + 1 := by linarith
  have norm_inv_two_real_le_one : (rr + 1) ^ 2 ≤ (2 * Θ) ^ 2 := pow_le_pow_left₀ hr1 (by linarith [b.w_le_theta, b.h_lower_bound_31]) 2
  have valuation_power_ratio_2 : 0 ≤ T ^ 6 := pow_nonneg valuation_subring_integral 6
  have h_z_nonneg : 0 ≤ (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2) := mul_nonneg (mul_nonneg (sq_nonneg _) valuation_power_ratio_2) log_nonneg_14
  have one_point_weighted_sum_probabilistic_independence_bounds : (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2) ≤ (2 * Θ) ^ 2 * T ^ 6 * (2 * Θ) :=
    mul_le_mul (mul_le_mul_of_nonneg_right norm_inv_two_real_le_one valuation_power_ratio_2) h_le_smul_symm log_nonneg_14 (mul_nonneg (sq_nonneg _) valuation_power_ratio_2)
  have h_growth_bound_13 : K * ((2 * Θ) ^ 2 * T ^ 6 * (2 * Θ)) ≤ T ^ 7 := by
    have e : K * ((2 * Θ) ^ 2 * T ^ 6 * (2 * Θ)) = 8 * K * Θ ^ 3 * T ^ 6 := by ring
    have theta_cubed_bound : 0 ≤ Θ ^ 3 := pow_nonneg h_cast_nonneg_4 3
    have a1 : 8 * K * Θ ^ 3 ≤ 8 * Θ * Θ ^ 3 := by
      have := mul_le_mul_of_nonneg_right h_k_leq_theta theta_cubed_bound
      calc 8 * K * Θ ^ 3 = 8 * (K * Θ ^ 3) := by ring
        _ ≤ 8 * (Θ * Θ ^ 3) := by linarith
        _ = 8 * Θ * Θ ^ 3 := by ring
    have a2 : 8 * Θ * Θ ^ 3 ≤ Θ ^ 5 := by
      have bounded_height_and_index_main_implication : Θ ^ 5 = Θ * (Θ * Θ ^ 3) := by ring
      rw [bounded_height_and_index_main_implication]
      have := mul_le_mul_of_nonneg_right (by linarith : (8 : ℝ) ≤ Θ) (mul_nonneg h_cast_nonneg_4 theta_cubed_bound)
      calc 8 * Θ * Θ ^ 3 = 8 * (Θ * Θ ^ 3) := by ring
        _ ≤ Θ * (Θ * Θ ^ 3) := this
    have a3 : Θ ^ 5 ≤ s := b.Theta_pow_le_s (by norm_num)
    have z_sub_x_ne_zero : 8 * K * Θ ^ 3 ≤ T := by linarith [b.s_leq_T]
    rw [e]
    calc 8 * K * Θ ^ 3 * T ^ 6 ≤ T * T ^ 6 := mul_le_mul_of_nonneg_right z_sub_x_ne_zero valuation_power_ratio_2
      _ = T ^ 7 := by ring
  have aw_sq_bound : T ^ 7 ≤ h := (pow_le_pow_right₀ (by linarith) (by norm_num : 7 ≤ 100)).trans b.t_pow_le_h
  have max_coefficient_norm : C₁ * (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2) ≤ h * M' * ρ * (r_real + 1) := by
    calc C₁ * (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2)
        = C₁ * ((rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2)) := by ring
      _ ≤ |C₁| * ((rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2)) := mul_le_mul_of_nonneg_right (le_abs_self _) h_z_nonneg
      _ ≤ K * ((2 * Θ) ^ 2 * T ^ 6 * (2 * Θ)) := mul_le_mul hC₁ one_point_weighted_sum_probabilistic_independence_bounds h_z_nonneg hK0
      _ ≤ h * M' * ρ * (r_real + 1) := (h_growth_bound_13.trans aw_sq_bound).trans h_ceil_bound_8
  have inverse_complexity_factor : (9 * |C₁| + |C₃| + 2) * h * M' * ρ * (r_real + 1) =
      9 * (|C₁| * (h * M' * ρ * (r_real + 1))) + |C₃| * (h * M' * ρ * (r_real + 1)) + 2 * (h * M' * ρ * (r_real + 1)) := by
    ring
  rw [inverse_complexity_factor]
  have p1 := mul_nonneg h_c1_nonneg h_log_height_nonneg_4
  have p2 := mul_nonneg (abs_nonneg C₃) h_log_height_nonneg_4
  linarith

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.base_hypotheses.Base
