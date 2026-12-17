import Mathlib
import Proofs.zeta_function_approximation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness.K

open Metric Set Module

noncomputable section

namespace strip_domain_existence

open s_unit_equation_bound

theorem zeta_norm_bounds (h0 : eisenstein_lambert_series) {z : ℂ} (h1 : 12 ≤ z.im) :
    0 < ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ∧ ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ≤ 1 / 10 ^ 5 ∧ z.im * ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ≤ 1 / 72 ∧
    16 / 25 * ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ^ 4 ≤ ‖epsilon_M z‖ ^ 2 ∧ ‖epsilon_M z‖ ^ 2 ≤ 169 / 100 * ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ^ 4 ∧
    ‖epsilon_M z‖ ^ 2 ≤ 1 ∧ ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ^ 6 ≤ 1 / 10 ^ 9 * ‖epsilon_M z‖ ^ 2 ∧
    ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ^ 6 ≤ 1 / 10 ^ 5 * ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ^ 5 ∧ ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ^ 2 ≤ 1 / 10 ^ 10 ∧
    ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ^ 4 ≤ 1 / 10 ^ 20 := by
  obtain ⟨-, -, -, -, -, -, -, term_one_x, total_scale, -⟩ := weight_function_sieve_bilinear_intersection_axioms h0 h1
  have true_side_finset := norm_bound_at_large_im h1
  have im_norm_product_bound := im_norm_product_bound h1
  set E := ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ with hE
  have mu_prime_at_base : 0 < E := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have E2 : E ^ 2 ≤ 1 / 10 ^ 10 := by
    have := pow_le_pow_left₀ mu_prime_at_base.le true_side_finset 2
    norm_num at this ⊢
    linarith
  have weight_decomposition_proximity : E ^ 4 ≤ 1 / 10 ^ 20 := by
    have := pow_le_pow_left₀ mu_prime_at_base.le true_side_finset 4
    norm_num at this ⊢
    linarith
  have coordinate_cell : 16 / 25 * E ^ 4 ≤ ‖epsilon_M z‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) term_one_x 2
    rw [mul_pow, ← pow_mul] at this
    norm_num at this ⊢
    linarith
  have lie_subalgebra_construction : ‖epsilon_M z‖ ^ 2 ≤ 169 / 100 * E ^ 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) total_scale 2
    rw [mul_pow, ← pow_mul] at this
    norm_num at this ⊢
    linarith
  have quotient_group_type : E ^ 6 ≤ 1 / 10 ^ 9 * ‖epsilon_M z‖ ^ 2 := by
    have nonzero_weight_existence_main_implication_chains_2 : E ^ 6 = E ^ 2 * E ^ 4 := by ring
    have k := mul_le_mul_of_nonneg_right E2 (by positivity : (0 : ℝ) ≤ E ^ 4)
    have h_nonneg_power : 0 ≤ E ^ 4 := by positivity
    linarith
  have e_pow_bound : E ^ 6 ≤ 1 / 10 ^ 5 * E ^ 5 := by
    have nonzero_weight_existence_main_implication_chains_2 : E ^ 6 = E * E ^ 5 := by ring
    have := mul_le_mul_of_nonneg_right true_side_finset (by positivity : (0 : ℝ) ≤ E ^ 5)
    linarith
  exact ⟨mu_prime_at_base, true_side_finset, im_norm_product_bound, coordinate_cell, lie_subalgebra_construction, by linarith, quotient_group_type, e_pow_bound, E2, weight_decomposition_proximity⟩

theorem complex_norm_bound (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) : ‖z - (a : ℂ)‖ ≤ 1 + z.im := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  rw [abs_of_pos (show 0 < z.im by linarith)]
  linarith

theorem product_norm_bounds_upper_half_plane (h0 : eisenstein_lambert_series) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖(threshold_count z - eta2_over_eta3_cubed z * epsilon_M z) * (e4_over_eta4_sq z * e4_over_eta4_sq z)‖ < 1 ∧ ‖(z - a) * eta_to_fourth z * (epsilon_M z * epsilon_M z)‖ ≤ 1 / 4 := by
  obtain ⟨s0, q0, g_at_base, hc, hsg, s1, s2, term_one_x, total_scale, a1, dl, pb⟩ := weight_function_sieve_bilinear_intersection_axioms h0 h1
  obtain ⟨mu_prime_at_base, true_side_finset, im_norm_product_bound, coordinate_cell, lie_subalgebra_construction, n1, quotient_group_type, e_pow_bound, E2, weight_decomposition_proximity⟩ := zeta_norm_bounds h0 h1
  have integral_root_selector := complex_norm_bound a h1 h2
  set E := ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ with hE
  have n0 : 0 ≤ ‖epsilon_M z‖ ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · have p1 : ‖(threshold_count z - eta2_over_eta3_cubed z * epsilon_M z) * (e4_over_eta4_sq z * e4_over_eta4_sq z)‖ * (‖eta_to_fourth z‖ * ‖epsilon_M z‖ ^ 2) =
        ‖eta_to_fourth z * (threshold_count z - eta2_over_eta3_cubed z * epsilon_M z)‖ := by
      rw [← norm_pow, ← norm_mul, ← norm_mul]
      congr 1
      linear_combination (eta_to_fourth z * (threshold_count z - eta2_over_eta3_cubed z * epsilon_M z) * (e4_over_eta4_sq z * epsilon_M z + 1)) * hc
    have m1 : 576 / 1000 * E ^ 5 ≤ ‖eta_to_fourth z‖ * ‖epsilon_M z‖ ^ 2 := by
      have := mul_le_mul s1 coordinate_cell (by positivity) (norm_nonneg _)
      have bounded_height_and_index_main_implication : 9 / 10 * E * (16 / 25 * E ^ 4) = 576 / 1000 * E ^ 5 := by ring
      linarith
    have valuation_integrality_spectral : 0 < E ^ 5 := by positivity
    by_contra k
    push Not at k
    have := mul_le_mul_of_nonneg_right k (by positivity : (0 : ℝ) ≤ ‖eta_to_fourth z‖ * ‖epsilon_M z‖ ^ 2)
    linarith
  · have p2 : ‖(z - a) * eta_to_fourth z * (epsilon_M z * epsilon_M z)‖ = ‖z - (a : ℂ)‖ * ‖eta_to_fourth z‖ * ‖epsilon_M z‖ ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, sq]
    rw [p2]
    have nat_index_eq : ‖z - (a : ℂ)‖ * ‖eta_to_fourth z‖ ≤ (1 + z.im) * (11 / 10 * E) :=
      mul_le_mul integral_root_selector s2 (norm_nonneg _) (by linarith)
    have pair_two_eq_add : (1 + z.im) * (11 / 10 * E) ≤ 1 := by nlinarith
    have pair_three_eq_mul := mul_le_mul (nat_index_eq.trans pair_two_eq_add) (lie_subalgebra_construction.trans (show 169 / 100 * E ^ 4 ≤ 1 / 4 by linarith)) n0
      (by norm_num)
    linarith

theorem modular_product_norm_decay_bound (h0 : eisenstein_lambert_series) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖eta_to_fourth z * epsilon_M z ^ 2 * (1 + (z - a) * two_pi_i * (eisenstein_e2 z / 6 + 2 / 3 * (modular_e6 z / modular_e4 z)))‖ ≤ ‖epsilon_M z‖ ^ 2 / 10 := by
  obtain ⟨s0, q0, g_at_base, hc, hsg, s1, s2, term_one_x, total_scale, a1, dl, pb⟩ := weight_function_sieve_bilinear_intersection_axioms h0 h1
  obtain ⟨mu_prime_at_base, true_side_finset, im_norm_product_bound, coordinate_cell, lie_subalgebra_construction, n1, quotient_group_type, e_pow_bound, E2, weight_decomposition_proximity⟩ := zeta_norm_bounds h0 h1
  have integral_root_selector := complex_norm_bound a h1 h2
  set E := ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ with hE
  have n0 : 0 ≤ ‖epsilon_M z‖ ^ 2 := by positivity
  have roundtrip := norm_of_pi_upper_bound
  have analytic_transfer_linearity : E ^ 6 ≤ 1 / 10 ^ 9 := by nlinarith
  have m : ‖eisenstein_e2 z / 6 + 2 / 3 * (modular_e6 z / modular_e4 z)‖ ≤ 5 / 6 + 1 / 10 ^ 6 := by
    refine (norm_add_le _ _).trans ?_
    have k : ‖2 / 3 * (modular_e6 z / modular_e4 z)‖ = 2 / 3 * ‖modular_e6 z / modular_e4 z‖ := by
      rw [norm_mul]
      simp only [norm_div, Complex.norm_ofNat]
    rw [k, norm_div]
    simp only [Complex.norm_ofNat]
    have p1 := norm_le_one_add_of_norm_sub_one_le a1
    have p2 := norm_le_one_add_of_norm_sub_one_le dl
    linarith
  have symmetry_condition : ‖1 + (z - a) * two_pi_i * (eisenstein_e2 z / 6 + 2 / 3 * (modular_e6 z / modular_e4 z))‖ ≤ 1 + (1 + z.im) * (584 / 100) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_mul]
    have k := mul_le_mul (mul_le_mul integral_root_selector roundtrip (norm_nonneg _) (by linarith)) m (norm_nonneg _) (by positivity)
    have pair_two_eq_add : (1 + z.im) * 7 * (5 / 6 + 1 / 10 ^ 6) ≤ (1 + z.im) * (584 / 100) := by nlinarith
    linarith
  rw [norm_mul, norm_mul, norm_pow]
  have nat_index_eq := mul_le_mul s2 symmetry_condition (norm_nonneg _) (by positivity)
  have pair_two_eq_add : 11 / 10 * E * (1 + (1 + z.im) * (584 / 100)) ≤ 1 / 10 := by nlinarith
  have pair_three_eq_mul := mul_le_mul_of_nonneg_left (nat_index_eq.trans pair_two_eq_add) n0
  linarith

end strip_domain_existence

end

end bounded_height_finiteness.K
