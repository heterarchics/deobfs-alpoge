import Mathlib
import Proofs.modular_function_derivative

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness.K

open Metric Set Module

noncomputable section

namespace strip_domain_existence

open s_unit_equation_bound

theorem renamed_variable_not_in_ideal (e : ℂ) : (-(two_pi_i / 3) * e).im = -(2 * Real.pi / 3) * e.re ∧
    (-(two_pi_i / 3) * e).re = 2 * Real.pi / 3 * e.im ∧ (two_pi_i / 6 * e).im = Real.pi / 3 * e.re := by
  simp only [two_pi_i]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> first | ring1 | (ring_nf; simp)

theorem weight_function_sieve_bilinear_intersection_axioms (h0 : eisenstein_lambert_series) {z : ℂ} (h : 12 ≤ z.im) :
    eta_to_fourth z ≠ 0 ∧ modular_e4 z ≠ 0 ∧ e4_over_eta4_sq z ≠ 0 ∧ e4_over_eta4_sq z * epsilon_M z = 1 ∧ eta_to_fourth z * eta2_over_eta3_cubed z * epsilon_M z = modular_e6 z / modular_e4 z ∧
    9 / 10 * ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ≤ ‖eta_to_fourth z‖ ∧ ‖eta_to_fourth z‖ ≤ 11 / 10 * ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ∧
    4 / 5 * ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ^ 2 ≤ ‖epsilon_M z‖ ∧ ‖epsilon_M z‖ ≤ 13 / 10 * ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ^ 2 ∧
    ‖eisenstein_e2 z - 1‖ ≤ 120 * ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ^ 6 ∧ ‖modular_e6 z / modular_e4 z - 1‖ ≤ 3800 * ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ^ 6 ∧
    ‖eta_to_fourth z * (threshold_count z - eta2_over_eta3_cubed z * epsilon_M z)‖ ≤ 4000 * ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ^ 6 := by
  obtain ⟨a1, a2, a3, s1, s2, -⟩ := monoid_inequality_bound h0 h
  have q := sixth_power_exponential_decay_bound h
  set E := ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ with hE
  have mu_prime_at_base : 0 < E := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have s0 : eta_to_fourth z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) s1)
  have elliptic_curve_axioms : 0 ≤ E ^ 6 := by positivity
  have ql := one_minus_le_norm_of_norm_sub_one_le a2
  have quadratic_limit_function := norm_le_one_add_of_norm_sub_one_le a2
  have norm_lower_bound_4 : 99 / 100 ≤ ‖modular_e4 z‖ := by linarith
  have h_norm_le_frac : ‖modular_e4 z‖ ≤ 101 / 100 := by linarith
  have prime_power_norm : 0 < ‖modular_e4 z‖ := by linarith
  have q0 : modular_e4 z ≠ 0 := norm_pos_iff.1 prime_power_norm
  have g_at_base : e4_over_eta4_sq z ≠ 0 := div_ne_zero q0 (pow_ne_zero 2 s0)
  have hc : e4_over_eta4_sq z * epsilon_M z = 1 := mul_inv_cancel₀ g_at_base
  have int_matrix_to_rat_bilinear_form_shift_operator : epsilon_M z = eta_to_fourth z ^ 2 / modular_e4 z := by simp only [epsilon_M, e4_over_eta4_sq, inv_div]
  have hsg : eta_to_fourth z * eta2_over_eta3_cubed z * epsilon_M z = modular_e6 z / modular_e4 z := by
    rw [int_matrix_to_rat_bilinear_form_shift_operator]
    simp only [eta2_over_eta3_cubed]
    field_simp
  have nz : ‖epsilon_M z‖ = ‖eta_to_fourth z‖ ^ 2 / ‖modular_e4 z‖ := by rw [int_matrix_to_rat_bilinear_form_shift_operator, norm_div, norm_pow]
  have d : ‖modular_e6 z / modular_e4 z - 1‖ ≤ 3800 * E ^ 6 := by
    have e1 : modular_e6 z / modular_e4 z - 1 = ((modular_e6 z - 1) - (modular_e4 z - 1)) / modular_e4 z := by field_simp; ring
    rw [e1, norm_div, div_le_iff₀ prime_power_norm]
    have := norm_sub_le (modular_e6 z - 1) (modular_e4 z - 1)
    have := mul_le_mul_of_nonneg_left norm_lower_bound_4 (by positivity : (0 : ℝ) ≤ 3800 * E ^ 6)
    linarith
  have hP : eta_to_fourth z * (threshold_count z - eta2_over_eta3_cubed z * epsilon_M z) = eisenstein_e2 z - modular_e6 z / modular_e4 z := by
    rw [mul_sub, ← mul_assoc, hsg]
    simp only [threshold_count]
    field_simp
  have sl2 := pow_le_pow_left₀ (by positivity) s1 2
  have product_in_dot_level_set := pow_le_pow_left₀ (by positivity) s2 2
  rw [mul_pow] at sl2 product_in_dot_level_set
  norm_num at sl2 product_in_dot_level_set
  refine ⟨s0, q0, g_at_base, hc, hsg, s1, s2, ?_, ?_, a1, d, ?_⟩
  · rw [nz, le_div_iff₀ prime_power_norm]
    have := mul_le_mul_of_nonneg_left h_norm_le_frac (by positivity : (0 : ℝ) ≤ 4 / 5 * E ^ 2)
    linarith
  · rw [nz, div_le_iff₀ prime_power_norm]
    have := mul_le_mul_of_nonneg_left norm_lower_bound_4 (by positivity : (0 : ℝ) ≤ 13 / 10 * E ^ 2)
    linarith
  · rw [hP]
    have := norm_sub_le (eisenstein_e2 z - 1) (modular_e6 z / modular_e4 z - 1)
    rw [show eisenstein_e2 z - 1 - (modular_e6 z / modular_e4 z - 1) = eisenstein_e2 z - modular_e6 z / modular_e4 z by ring] at this
    linarith

end strip_domain_existence

end

end bounded_height_finiteness.K
