import Mathlib
import Proofs.modular_norm_decay

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness.K

open Metric Set Module

noncomputable section

namespace strip_domain_existence

open s_unit_equation_bound

theorem complex_norm_inequality_upper_half_plane (h0 : eisenstein_lambert_series) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖eta_to_fourth z * (threshold_count z - eta2_over_eta3_cubed z * epsilon_M z) + (z - a) * two_pi_i * eta_to_fourth z ^ 2 *
      ((threshold_count z - eta2_over_eta3_cubed z * epsilon_M z) ^ 2 / 12 + 720 * epsilon_M z ^ 2)‖ ≤ ‖epsilon_M z‖ ^ 2 / 1000 := by
  obtain ⟨s0, q0, g_at_base, hc, hsg, s1, s2, term_one_x, total_scale, a1, dl, pb⟩ := weight_function_sieve_bilinear_intersection_axioms h0 h1
  obtain ⟨mu_prime_at_base, true_side_finset, im_norm_product_bound, coordinate_cell, lie_subalgebra_construction, n1, quotient_group_type, e_pow_bound, E2, weight_decomposition_proximity⟩ := zeta_norm_bounds h0 h1
  have integral_root_selector := complex_norm_bound a h1 h2
  have e2 : eta_to_fourth z * (threshold_count z - eta2_over_eta3_cubed z * epsilon_M z) + (z - a) * two_pi_i * eta_to_fourth z ^ 2 *
      ((threshold_count z - eta2_over_eta3_cubed z * epsilon_M z) ^ 2 / 12 + 720 * epsilon_M z ^ 2) = eta_to_fourth z * (threshold_count z - eta2_over_eta3_cubed z * epsilon_M z) +
      (z - a) * two_pi_i * ((eta_to_fourth z * (threshold_count z - eta2_over_eta3_cubed z * epsilon_M z)) ^ 2 / 12 + 720 * (eta_to_fourth z * epsilon_M z) ^ 2) := by ring
  rw [e2]
  set P := eta_to_fourth z * (threshold_count z - eta2_over_eta3_cubed z * epsilon_M z) with hP
  set E := ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ with hE
  set n := ‖epsilon_M z‖ ^ 2 with hn
  have n0 : 0 ≤ n := by positivity
  have roundtrip := norm_of_pi_upper_bound
  have valuation_integrality_spectral : 0 ≤ E ^ 5 := by positivity
  have pp : ‖P‖ ≤ E ^ 5 := by linarith
  have pp2 : ‖P‖ ^ 2 ≤ E ^ 10 := by
    have := pow_le_pow_left₀ (norm_nonneg _) pp 2
    rw [← pow_mul] at this
    exact this
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : E ^ 10 ≤ E ^ 2 * n := by
    have nat_index_eq := mul_le_mul_of_nonneg_left weight_decomposition_proximity (by positivity : (0 : ℝ) ≤ E ^ 6)
    have pair_two_eq_add := mul_le_mul_of_nonneg_left coordinate_cell (by positivity : (0 : ℝ) ≤ E ^ 2)
    have x1 : E ^ 10 = E ^ 6 * E ^ 4 := by ring
    have C0prime_lower_bound : E ^ 2 * (16 / 25 * E ^ 4) = 16 / 25 * E ^ 6 := by ring
    have E6 : 0 ≤ E ^ 6 := by positivity
    linarith
  have top_component_in_algebra : ‖eta_to_fourth z‖ ^ 2 * n ≤ 121 / 100 * E ^ 2 * n := by
    have := pow_le_pow_left₀ (norm_nonneg _) s2 2
    have k := mul_le_mul_of_nonneg_right this n0
    rw [mul_pow] at k
    norm_num at k ⊢
    linarith
  have choice_I2_lower_bound : ‖P ^ 2 / 12 + 720 * (eta_to_fourth z * epsilon_M z) ^ 2‖ ≤ 873 * E ^ 2 * n := by
    refine (norm_add_le _ _).trans ?_
    have k : ‖720 * (eta_to_fourth z * epsilon_M z) ^ 2‖ = 720 * (‖eta_to_fourth z‖ ^ 2 * n) := by
      rw [norm_mul, norm_pow, norm_mul, mul_pow, hn]
      simp
    rw [k, norm_div, norm_pow]
    simp only [Complex.norm_ofNat]
    have h_sq_n_nonneg : 0 ≤ E ^ 2 * n := by positivity
    linarith
  have period_matrix_col1 : (1 + z.im) * E ^ 2 ≤ 14 / 10 ^ 8 := by
    have x : (1 + z.im) * E ^ 2 = E * E + (z.im * E) * E := by ring
    have nat_index_eq := mul_le_mul_of_nonneg_right true_side_finset mu_prime_at_base.le
    have pair_two_eq_add := mul_le_mul im_norm_product_bound true_side_finset mu_prime_at_base.le (by norm_num)
    linarith
  have k := mul_le_mul (mul_le_mul integral_root_selector roundtrip (norm_nonneg _) (by linarith)) choice_I2_lower_bound (norm_nonneg _) (by positivity)
  have pair_five_eq_inv : (1 + z.im) * 7 * (873 * E ^ 2 * n) ≤ 6111 * (14 / 10 ^ 8) * n := by
    have x : (1 + z.im) * 7 * (873 * E ^ 2 * n) = 6111 * ((1 + z.im) * E ^ 2) * n := by ring
    rw [x]
    exact mul_le_mul_of_nonneg_right (by linarith) n0
  have bounded_isotropic_set_cardinality : ‖P + (z - a) * two_pi_i * (P ^ 2 / 12 + 720 * (eta_to_fourth z * epsilon_M z) ^ 2)‖ ≤
      ‖P‖ + ‖z - (a : ℂ)‖ * ‖two_pi_i‖ * ‖P ^ 2 / 12 + 720 * (eta_to_fourth z * epsilon_M z) ^ 2‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul ((z - (a : ℂ)) * two_pi_i), norm_mul (z - (a : ℂ)) two_pi_i]
  linarith

theorem imaginary_part_bound_modular_form_estimates (h0 : eisenstein_lambert_series) {z : ℂ} (h1 : 12 ≤ z.im) (e : ℂ) :
    |(two_pi_i * eisenstein_e2 z / 6 * e).im| ≤ 105 / 100 * |e.re| + 140 * ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ^ 6 * ‖e‖ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, a1, -, -⟩ := weight_function_sieve_bilinear_intersection_axioms h0 h1
  have e1 : two_pi_i * eisenstein_e2 z / 6 * e = two_pi_i / 6 * e + two_pi_i * (eisenstein_e2 z - 1) / 6 * e := by ring
  rw [e1, Complex.add_im]
  refine (abs_add_le _ _).trans ?_
  rw [(renamed_variable_not_in_ideal e).2.2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 3)]
  have pair_two_eq_add : |(two_pi_i * (eisenstein_e2 z - 1) / 6 * e).im| ≤ ‖two_pi_i‖ * ‖eisenstein_e2 z - 1‖ / 6 * ‖e‖ := by
    refine (Complex.abs_im_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_div, norm_mul]
    simp
  have pair_three_eq_mul : ‖two_pi_i‖ * ‖eisenstein_e2 z - 1‖ ≤ 7 * (120 * ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ^ 6) :=
    mul_le_mul norm_of_pi_upper_bound a1 (norm_nonneg _) (by norm_num)
  have pair_four_eq_neg := mul_le_mul_of_nonneg_right pair_three_eq_mul (norm_nonneg e)
  have p : Real.pi / 3 ≤ 105 / 100 := by linarith [Real.pi_lt_d2]
  have pair_five_eq_inv := mul_le_mul_of_nonneg_right p (abs_nonneg e.re)
  linarith

theorem real_imaginary_part_lower_bounds (h0 : eisenstein_lambert_series) {z : ℂ} (h1 : 12 ≤ z.im) (e : ℂ) :
    2 * |e.re| ≤ |(two_pi_i * eta_to_fourth z * (-eta2_over_eta3_cubed z / 3) * e * epsilon_M z).im| +
        7 / 3 * (3800 * ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ^ 6) * ‖e‖ ∧
      2 * |e.im| ≤ |(two_pi_i * eta_to_fourth z * (-eta2_over_eta3_cubed z / 3) * e * epsilon_M z).re| +
        7 / 3 * (3800 * ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ^ 6) * ‖e‖ := by
  obtain ⟨-, -, -, -, hsg, -, -, -, -, -, dl, -⟩ := weight_function_sieve_bilinear_intersection_axioms h0 h1
  have hX : two_pi_i * eta_to_fourth z * (-eta2_over_eta3_cubed z / 3) * e * epsilon_M z =
      -(two_pi_i / 3) * e + -(two_pi_i / 3) * ((modular_e6 z / modular_e4 z - 1) * e) := by
    linear_combination (-(two_pi_i / 3) * e) * hsg
  rw [hX]
  set u := -(two_pi_i / 3) * ((modular_e6 z / modular_e4 z - 1) * e) with hu
  have err : ‖u‖ ≤ 7 / 3 * (3800 * ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ ^ 6) * ‖e‖ := by
    rw [hu, norm_mul, norm_mul, norm_neg, norm_div]
    simp only [Complex.norm_ofNat]
    have nat_index_eq := mul_le_mul norm_of_pi_upper_bound dl (norm_nonneg _) (by norm_num)
    have pair_two_eq_add := mul_le_mul_of_nonneg_right nat_index_eq (norm_nonneg e)
    linarith
  have p2 : 2 ≤ 2 * Real.pi / 3 := by linarith [Real.pi_gt_three]
  constructor
  · have k : -(2 * Real.pi / 3) * e.re = (-(two_pi_i / 3) * e + u).im + -u.im := by
      rw [Complex.add_im, (renamed_variable_not_in_ideal e).1]
      ring
    have pair_two_eq_add : |-(2 * Real.pi / 3) * e.re| ≤ |(-(two_pi_i / 3) * e + u).im| + |u.im| := by
      rw [k]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / 3)] at pair_two_eq_add
    have := mul_le_mul_of_nonneg_right p2 (abs_nonneg e.re)
    have := (Complex.abs_im_le_norm u).trans err
    linarith
  · have k : 2 * Real.pi / 3 * e.im = (-(two_pi_i / 3) * e + u).re + -u.re := by
      rw [Complex.add_re, (renamed_variable_not_in_ideal e).2.1]
      ring
    have pair_two_eq_add : |2 * Real.pi / 3 * e.im| ≤ |(-(two_pi_i / 3) * e + u).re| + |u.re| := by
      rw [k]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / 3)] at pair_two_eq_add
    have := mul_le_mul_of_nonneg_right p2 (abs_nonneg e.im)
    have := (Complex.abs_re_le_norm u).trans err
    linarith

theorem computable_cond (h0 : eisenstein_lambert_series) (a : ℝ) {z : ℂ} (h1 : 12 ≤ z.im) (h2 : |z.re - a| ≤ 1) :
    ‖(threshold_count z - eta2_over_eta3_cubed z * epsilon_M z) * (e4_over_eta4_sq z * e4_over_eta4_sq z)‖ < 1 ∧ ‖(z - a) * eta_to_fourth z * (epsilon_M z * epsilon_M z)‖ ≤ 1 / 4 ∧
    ∀ e : ℂ, |(two_pi_i * eisenstein_e2 z / 6 * e).im| +
      4 * (‖deriv (fun w => (w - a) * eta_to_fourth w * (epsilon_M w * epsilon_M w)) z‖ +
        ‖deriv (fun w => (w - a) * eta_to_fourth w * (threshold_count w - eta2_over_eta3_cubed w * epsilon_M w)) z‖) * ‖e‖ ≤
      2 * |(two_pi_i * eta_to_fourth z * (-eta2_over_eta3_cubed z / 3) * e * epsilon_M z).im| +
        2 * ‖epsilon_M z‖ ^ 2 * |(two_pi_i * eta_to_fourth z * (-eta2_over_eta3_cubed z / 3) * e * epsilon_M z).re| := by
  obtain ⟨c1, c2⟩ := product_norm_bounds_upper_half_plane h0 a h1 h2
  refine ⟨c1, c2, fun e => ?_⟩
  obtain ⟨-, -, g_at_base, -⟩ := weight_function_sieve_bilinear_intersection_axioms h0 h1
  obtain ⟨-, -, -, -, -, n1, quotient_group_type, -⟩ := zeta_norm_bounds h0 h1
  have hz : z ∈ abc_analytic_foundation.upper_half_plane_abc_analytic_foundation := show 0 < z.im by linarith
  rw [(moller_column_decomposition h0 (a : ℂ) hz g_at_base).deriv, (modular_difference_expression_derivative h0 (a : ℂ) hz g_at_base).deriv]
  have box_power := modular_product_norm_decay_bound h0 a h1 h2
  have box_scalar_multiple := complex_norm_inequality_upper_half_plane h0 a h1 h2
  have bL := imaginary_part_bound_modular_form_estimates h0 h1 e
  obtain ⟨exists_measurable, neg_twice_imag_part⟩ := real_imaginary_part_lower_bounds h0 h1 e
  set E := ‖abc_analytic_foundation.e_anticommutation (z / 6)‖ with hE
  set n := ‖epsilon_M z‖ ^ 2 with hn
  set ceil_t_pow := 7 / 3 * (3800 * E ^ 6) with degree_le_x
  have theta_nonvanishing_bound : 0 ≤ ‖e‖ := norm_nonneg _
  have hAB : ‖e‖ ≤ |e.re| + |e.im| := Complex.norm_le_abs_re_add_abs_im e
  have n0 : 0 ≤ n := by positivity
  have tensor_det_nonzero_charzero : 0 ≤ ceil_t_pow := by positivity
  have det_invariant_under_unimodular_left_mult : n * ceil_t_pow ≤ ceil_t_pow := mul_le_of_le_one_left tensor_det_nonzero_charzero n1
  have hc : 140 * E ^ 6 + 4 * (n / 10 + n / 1000) + 2 * ceil_t_pow + 2 * (n * ceil_t_pow) ≤ 41 / 100 * n := by
    rw [degree_le_x] at det_invariant_under_unimodular_left_mult ⊢
    linarith
  have pow_le_house_pow := mul_le_mul hc hAB theta_nonvanishing_bound (by positivity)
  have hnA : n * |e.re| ≤ |e.re| := mul_le_of_le_one_left (abs_nonneg _) n1
  have hnB : 0 ≤ n * |e.im| := by positivity
  have hd := mul_le_mul_of_nonneg_right (add_le_add box_power box_scalar_multiple) theta_nonvanishing_bound
  have x1 := mul_le_mul_of_nonneg_left neg_twice_imag_part (by positivity : (0 : ℝ) ≤ 2 * n)
  have e_two_arg_function := abs_nonneg e.re
  linarith

end strip_domain_existence

end

end bounded_height_finiteness.K
