import Mathlib
import Proofs.analytic_chart_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness.K

open Metric Set Module

noncomputable section

namespace strip_domain_existence

open s_unit_equation_bound

theorem im_div_six (z : ℂ) : (z / 6).im = z.im / 6 := by simp

theorem norm_sixth_power (z : ℂ) : ‖abc_analytic_foundation.e_anticommutation z‖ = ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ^ 6 := by
  rw [q_param_norm_formula, q_param_norm_formula, ← Real.exp_nat_mul, im_div_six]
  congr 1
  push_cast
  ring

theorem norm_bound_at_large_im {z : ℂ} (h : 12 ≤ z.im) : ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ≤ 1 / 10 ^ 5 := by
  rw [q_param_norm_formula, Real.exp_neg, inv_eq_one_div, im_div_six]
  apply one_div_le_one_div_of_le (by norm_num)
  have e1 : Real.exp 12 ≤ Real.exp (2 * Real.pi * (z.im / 6)) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
  have e2 : (27 / 10 : ℝ) ^ 12 ≤ Real.exp 1 ^ 12 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 12
  rw [Real.exp_one_pow] at e2
  have phi_preserves_sum_condition : ((12 : ℕ) : ℝ) = 12 := by norm_num
  rw [phi_preserves_sum_condition] at e2
  have bounded_rational_projection_from_linear_map : (10 : ℝ) ^ 5 ≤ (27 / 10) ^ 12 := by norm_num
  linarith

theorem im_norm_product_bound {z : ℂ} (h : 12 ≤ z.im) : z.im * ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ≤ 1 / 72 := by
  have residual_vector : (0 : ℝ) ≤ z.im := by linarith
  have e1 : ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ≤ Real.exp (-z.im) := by
    rw [q_param_norm_formula, im_div_six]
    exact Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
  have e2 := Real.pow_div_factorial_le_exp z.im residual_vector 4
  have f : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [f] at e2
  have phi_preserves_sum_condition : Real.exp (-z.im) * Real.exp z.im = 1 := by rw [← Real.exp_add]; simp
  have p := Real.exp_pos (-z.im)
  have k : z.im ^ 4 * Real.exp (-z.im) ≤ 24 := by
    have a := mul_le_mul_of_nonneg_left e2 p.le
    have b : z.im ^ 4 * Real.exp (-z.im) = 24 * (Real.exp (-z.im) * (z.im ^ 4 / 24)) := by ring
    rw [b]
    nlinarith
  have h_zero_set_cover : (1728 : ℝ) ≤ z.im ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 12) h 3
    norm_num at this
    linarith
  have pair_two_eq_add : z.im * Real.exp (-z.im) ≤ 1 / 72 := by
    have a := mul_le_mul_of_nonneg_left h_zero_set_cover (mul_nonneg residual_vector p.le)
    nlinarith
  have := mul_le_mul_of_nonneg_left e1 residual_vector
  linarith

theorem monoid_inequality_bound (h0 : eisenstein_lambert_series) {z : ℂ} (h : 12 ≤ z.im) :
    ‖eisenstein_e2 z - 1‖ ≤ 120 * ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ^ 6 ∧ ‖modular_e4 z - 1‖ ≤ 1200 * ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ^ 6 ∧
    ‖modular_e6 z - 1‖ ≤ 2520 * ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ^ 6 ∧ 9 / 10 * ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ≤ ‖eta_to_fourth z‖ ∧
    ‖eta_to_fourth z‖ ≤ 11 / 10 * ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ∧ ‖eta_to_fourth z / abc_analytic_foundation.e_anticommutation (z / 6) - 1‖ ≤ 10 * ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ^ 6 := by
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := h0.2 z (by linarith)
  rw [norm_sixth_power] at a1 a2 a3 a_le_t_minus_invR_times_J_with_Q
  have mu_prime_at_base := norm_nonneg (abc_analytic_foundation.e_anticommutation (z / 6))
  have q : 10 * ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ^ 6 ≤ 1 / 10 := by
    have := pow_le_pow_left₀ mu_prime_at_base (norm_bound_at_large_im h) 6
    norm_num at this
    linarith
  have t0 : abc_analytic_foundation.e_anticommutation (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have e_operator_linear_combination : ‖eta_to_fourth z‖ = ‖eta_to_fourth z / abc_analytic_foundation.e_anticommutation (z / 6)‖ * ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ := by
    rw [← norm_mul, div_mul_cancel₀ _ t0]
  have box_power := norm_le_one_add_of_norm_sub_one_le a_le_t_minus_invR_times_J_with_Q
  have box_scalar_multiple := one_minus_le_norm_of_norm_sub_one_le a_le_t_minus_invR_times_J_with_Q
  refine ⟨a1, a2, a3, ?_, ?_, a_le_t_minus_invR_times_J_with_Q⟩
  · rw [e_operator_linear_combination]; exact mul_le_mul_of_nonneg_right (by linarith) mu_prime_at_base
  · rw [e_operator_linear_combination]; exact mul_le_mul_of_nonneg_right (by linarith) mu_prime_at_base

theorem sixth_power_exponential_decay_bound {z : ℂ} (h : 12 ≤ z.im) : ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ^ 6 ≤ 1 / 10 ^ 30 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_bound_at_large_im h) 6
  norm_num at this ⊢
  linarith

def weighted_root_sum (z : ℂ) : ℂ := e4_over_eta4_sq z * abc_analytic_foundation.e_anticommutation (z / 6) ^ 2

theorem weighted_ad_eigenvalue (z : ℂ) : HasDerivAt (fun w => abc_analytic_foundation.e_anticommutation (w / 6)) (abc_analytic_foundation.e_anticommutation (z / 6) * (two_pi_i / 6)) z := by
  have k : HasDerivAt (fun w => abc_analytic_foundation.e_anticommutation (w / 6)) (Complex.exp (two_pi_i * (z / 6)) * (two_pi_i * (1 / 6))) z :=
    (((hasDerivAt_id z).div_const (6 : ℂ)).const_mul two_pi_i).cexp
  exact k.congr_deriv (by rw [show Complex.exp (two_pi_i * (z / 6)) = abc_analytic_foundation.e_anticommutation (z / 6) from rfl]; ring)

theorem product_close_to_one (h0 : eisenstein_lambert_series) {z : ℂ} (h : 12 ≤ z.im) : ‖weighted_root_sum z - 1‖ ≤ 1 / 100 := by
  obtain ⟨-, a2, -, s1, -, a_le_t_minus_invR_times_J_with_Q⟩ := monoid_inequality_bound h0 h
  have q := sixth_power_exponential_decay_bound h
  have t0 : abc_analytic_foundation.e_anticommutation (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have weighted_finsupp_sum_def : 0 < ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ := norm_pos_iff.2 t0
  have s0 : eta_to_fourth z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) s1)
  set s := eta_to_fourth z / abc_analytic_foundation.e_anticommutation (z / 6) with hs
  have sl := one_minus_le_norm_of_norm_sub_one_le a_le_t_minus_invR_times_J_with_Q
  have sh := norm_le_one_add_of_norm_sub_one_le a_le_t_minus_invR_times_J_with_Q
  have h_div_ne_zero : s ≠ 0 := div_ne_zero s0 t0
  have e : weighted_root_sum z - 1 = (modular_e4 z - 1 - (s - 1) * (s + 1)) / s ^ 2 := by
    simp only [weighted_root_sum, e4_over_eta4_sq, hs]
    field_simp
    ring
  rw [e, norm_div, norm_pow]
  have n1 : ‖s + 1‖ ≤ 3 := by
    have := norm_add_le (s - 1) 2
    rw [show s - 1 + 2 = s + 1 by ring] at this
    simp only [Complex.norm_ofNat] at this
    linarith
  have real_combined_power_bound : ‖modular_e4 z - 1 - (s - 1) * (s + 1)‖ ≤ 1230 * ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ^ 6 := by
    have := norm_sub_le (modular_e4 z - 1) ((s - 1) * (s + 1))
    rw [norm_mul] at this
    nlinarith [norm_nonneg (s - 1), norm_nonneg (s + 1)]
  have degree_triple : (81 / 100 : ℝ) ≤ ‖s‖ ^ 2 := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem derivative_of_eta_fourth_product_on_upper_half_plane (h0 : eisenstein_lambert_series) {z : ℂ} (hz : z ∈ abc_analytic_foundation.upper_half_plane_abc_analytic_foundation) :
    HasDerivAt weighted_root_sum (two_pi_i / 3 * abc_analytic_foundation.e_anticommutation (z / 6) ^ 2 * (e4_over_eta4_sq z - eta_to_fourth z * eta2_over_eta3_cubed z)) z := by
  obtain ⟨-, -, -, -, -, d2, -⟩ := h0.1 z hz
  have k := d2.mul ((weighted_ad_eigenvalue z).pow 2)
  refine k.congr_deriv ?_
  simp only [Nat.cast_ofNat, Pi.pow_apply]
  ring

theorem derivative_small_bound (h0 : eisenstein_lambert_series) {z : ℂ} (h : 12 ≤ z.im) :
    ‖two_pi_i / 3 * abc_analytic_foundation.e_anticommutation (z / 6) ^ 2 * (e4_over_eta4_sq z - eta_to_fourth z * eta2_over_eta3_cubed z)‖ ≤ 1 / 10 ^ 20 := by
  obtain ⟨-, a2, a3, s1, -, a_le_t_minus_invR_times_J_with_Q⟩ := monoid_inequality_bound h0 h
  have q := sixth_power_exponential_decay_bound h
  have t0 : abc_analytic_foundation.e_anticommutation (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have weighted_finsupp_sum_def : 0 < ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ := norm_pos_iff.2 t0
  have s0 : eta_to_fourth z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) s1)
  set s := eta_to_fourth z / abc_analytic_foundation.e_anticommutation (z / 6) with hs
  have sl := one_minus_le_norm_of_norm_sub_one_le a_le_t_minus_invR_times_J_with_Q
  have h_div_ne_zero : s ≠ 0 := div_ne_zero s0 t0
  have e : two_pi_i / 3 * abc_analytic_foundation.e_anticommutation (z / 6) ^ 2 * (e4_over_eta4_sq z - eta_to_fourth z * eta2_over_eta3_cubed z) = two_pi_i / 3 * ((modular_e4 z - 1) - (modular_e6 z - 1)) / s ^ 2 := by
    simp only [e4_over_eta4_sq, eta2_over_eta3_cubed, hs]
    field_simp
    ring
  rw [e, norm_div, norm_mul, norm_pow, norm_div]
  simp only [Complex.norm_ofNat]
  have real_combined_power_bound : ‖(modular_e4 z - 1) - (modular_e6 z - 1)‖ ≤ 3720 * ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ^ 6 :=
    (norm_sub_le _ _).trans (by linarith)
  have degree_triple : (81 / 100 : ℝ) ≤ ‖s‖ ^ 2 := by nlinarith
  have t := norm_of_pi_upper_bound
  rw [div_le_iff₀ (by linarith)]
  have := mul_le_mul t real_combined_power_bound (norm_nonneg _) (by linarith [norm_nonneg two_pi_i])
  nlinarith [norm_nonneg ((modular_e4 z - 1) - (modular_e6 z - 1))]

end strip_domain_existence

end

end bounded_height_finiteness.K
