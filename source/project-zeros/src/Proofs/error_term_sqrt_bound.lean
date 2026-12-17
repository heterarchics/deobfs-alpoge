module
public import Proofs.base_hypotheses_log_bounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.base_hypotheses.Base

variable {T h Y witt_vector_root_data Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y witt_vector_root_data Θ η s c K n)
include b

theorem error_term_bound_by_sqrt_eta {C₄ bilinear_vanishing_main_implication opaque_ten_hypothesis_implication_chain r rr o : ℝ} (h_transfer_bound : |C₄| ≤ K) (h_sub_ne_zero : Θ ^ 100 * bilinear_vanishing_main_implication ≤ η) (h_exp_nonneg_2 : opaque_ten_hypothesis_implication_chain ≤ bilinear_vanishing_main_implication) (chain_nonneg : 0 ≤ opaque_ten_hypothesis_implication_chain)
    (hr0 : 0 ≤ r) (hr : r ≤ n) (h_threshold_count_nonneg : 0 ≤ rr) (h_r_le_r_prime : rr ≤ witt_vector_root_data) (h_o_nonneg : 0 ≤ o) (h_bound_127 : o ≤ T ^ (-(1 / 2 : ℝ))) :
    C₄ * opaque_ten_hypothesis_implication_chain + C₄ * η * Real.sqrt (r * witt_vector_root_data) + C₄ * Real.sqrt (rr + 1) * o + C₄ * T⁻¹ +
        C₄ * (rr + 1) * (T ^ (-(1 / 2 : ℝ)) + T ^ (1 / 100 : ℝ) *
          Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ))) ≤ Real.sqrt η := by
  have hT := b.base_T_strictly_positive
  have analytic_approx : (1 : ℝ) ≤ T := by linarith [b.sc_T_lower_bound]
  have hK := b.k_lower_bound_2
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hΘ := b.hundred_le_Theta
  have h_diff_in_ideal_2 := b.h_lower_bound_31
  have b_field := b.w_le_theta
  have hCK : C₄ ≤ K := (le_abs_self C₄).trans h_transfer_bound
  have h_sqrt_nonneg_5 : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have h_poly_coeff_nonneg : 0 ≤ T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hT.le _
  have t1 : C₄ * opaque_ten_hypothesis_implication_chain ≤ Real.sqrt η / 100 :=
    (mul_le_mul_of_nonneg_right hCK chain_nonneg).trans (b.K_e_le_sqrt_eta_div_100 h_sub_ne_zero h_exp_nonneg_2 chain_nonneg)
  have hsr : Real.sqrt (r * witt_vector_root_data) ≤ witt_vector_root_data := by
    rw [Real.sqrt_le_left (by linarith)]
    have r_le_theta : r ≤ witt_vector_root_data := hr.trans b.n_le_two_en
    nlinarith
  have t2 : C₄ * η * Real.sqrt (r * witt_vector_root_data) ≤ Real.sqrt η / 100 := by
    have h1 : C₄ * η ≤ K * η := mul_le_mul_of_nonneg_right hCK b.h_eta_pos_4.le
    have h2 : C₄ * η * Real.sqrt (r * witt_vector_root_data) ≤ K * η * witt_vector_root_data :=
      mul_le_mul h1 hsr (Real.sqrt_nonneg _) (mul_nonneg hK0 b.h_eta_pos_4.le)
    exact h2.trans b.K_eta_w_le_sqrt_eta_div_100
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : C₄ * Real.sqrt (rr + 1) * o ≤ Real.sqrt η / 100 := by
    have hs1 : Real.sqrt (rr + 1) ≤ rr + 1 := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have h1 : C₄ * Real.sqrt (rr + 1) ≤ K * Real.sqrt (rr + 1) :=
      mul_le_mul_of_nonneg_right hCK (Real.sqrt_nonneg _)
    have h2 : C₄ * Real.sqrt (rr + 1) * o ≤ K * Real.sqrt (rr + 1) * T ^ (-(1 / 2 : ℝ)) :=
      mul_le_mul h1 h_bound_127 h_o_nonneg (mul_nonneg hK0 (Real.sqrt_nonneg _))
    have norm_inv_two_real_le_one : rr + 1 ≤ Θ ^ 2 := by nlinarith
    have hx : K * Real.sqrt (rr + 1) ≤ K * Θ ^ 2 := mul_le_mul_of_nonneg_left (hs1.trans norm_inv_two_real_le_one) hK0
    exact h2.trans (b.x_T_neg_half_le_sqrt_eta_div_100 hx)
  have symplectic_action_implies_matrix_en : C₄ * T⁻¹ ≤ Real.sqrt η / 100 := by
    have h1 : C₄ * T⁻¹ ≤ K * T ^ (-(1 / 2 : ℝ)) := mul_le_mul hCK b.T_inv_leq_T_neg_half (inv_nonneg.2 hT.le) hK0
    have hx : K ≤ K * Θ ^ 2 := le_mul_of_one_le_right hK0 (one_le_pow₀ (by linarith))
    exact h1.trans (b.x_T_neg_half_le_sqrt_eta_div_100 hx)
  have h_power_rewrite : (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) = T ^ (-(9 / 4 : ℝ)) := by
    rw [← Real.rpow_mul hT.le]; norm_num
  have idempotent_commutes_with_a : T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ) = T ^ (-(2999 / 1000 : ℝ)) := by
    rw [← Real.rpow_add hT]; norm_num
  have p1 : T ^ (-(9 / 4 : ℝ)) ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have p2 : T ^ (-(2999 / 1000 : ℝ)) ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have e2 : T ^ (-2 : ℝ) = T ^ (-1 : ℝ) * T ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hT]; norm_num
  have hm0 : 0 ≤ T ^ (-1 : ℝ) := Real.rpow_nonneg hT.le _
  have hsq : Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ)) ≤
      2 * T ^ (-1 : ℝ) := by
    rw [h_power_rewrite, idempotent_commutes_with_a]
    calc Real.sqrt (3 * T ^ (-(9 / 4 : ℝ)) + T ^ (-(2999 / 1000 : ℝ)))
        ≤ Real.sqrt ((2 * T ^ (-1 : ℝ)) * (2 * T ^ (-1 : ℝ))) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * T ^ (-1 : ℝ) := Real.sqrt_mul_self (mul_nonneg (by norm_num) hm0)
  have h_power_identity : T ^ (1 / 100 : ℝ) * (2 * T ^ (-1 : ℝ)) = 2 * T ^ (-(99 / 100 : ℝ)) := by
    rw [mul_left_comm, ← Real.rpow_add hT]; norm_num
  have two_pow_le_ack_three : T ^ (-(99 / 100 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hb : T ^ (-(1 / 2 : ℝ)) + T ^ (1 / 100 : ℝ) *
      Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ)) ≤
      3 * T ^ (-(1 / 2 : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hT.le (1 / 100 : ℝ))
    linarith
  have corollary_Q : 0 ≤ T ^ (-(1 / 2 : ℝ)) + T ^ (1 / 100 : ℝ) *
      Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ)) :=
    add_nonneg h_poly_coeff_nonneg (mul_nonneg (Real.rpow_nonneg hT.le _) (Real.sqrt_nonneg _))
  have height_decrease_and_nor_bound_conclusion : C₄ * (rr + 1) * (T ^ (-(1 / 2 : ℝ)) + T ^ (1 / 100 : ℝ) *
      Real.sqrt (3 * (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ))) ≤
      Real.sqrt η / 100 := by
    have h1 : C₄ * (rr + 1) ≤ K * (rr + 1) := mul_le_mul_of_nonneg_right hCK (by linarith)
    have h2 := mul_le_mul h1 hb corollary_Q (mul_nonneg hK0 (by linarith))
    have h3 : (rr + 1) * 3 ≤ Θ ^ 2 := by nlinarith
    have hx : K * (rr + 1) * 3 ≤ K * Θ ^ 2 := by
      calc K * (rr + 1) * 3 = K * ((rr + 1) * 3) := by ring
        _ ≤ K * Θ ^ 2 := mul_le_mul_of_nonneg_left h3 hK0
    calc _ ≤ K * (rr + 1) * (3 * T ^ (-(1 / 2 : ℝ))) := h2
      _ = K * (rr + 1) * 3 * T ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ Real.sqrt η / 100 := b.x_T_neg_half_le_sqrt_eta_div_100 hx
  linarith

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.base_hypotheses.Base
