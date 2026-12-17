import Mathlib
import Proofs.complex_norm_estimates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness.K

open Metric Set Module

noncomputable section

namespace strip_domain_existence

open s_unit_equation_bound

theorem exp_shift_identity (z : ℂ) (a : ℝ) :
    e4_over_eta4_sq z * Complex.exp (two_pi_i * a / 3) = weighted_root_sum z * Complex.exp (two_pi_i * (a - z) / 3) := by
  have x1 : abc_analytic_foundation.e_anticommutation (z / 6) ^ 2 = Complex.exp (two_pi_i * z / 3) := by
    show Complex.exp (2 * Real.pi * Complex.I * (z / 6)) ^ 2 = Complex.exp (two_pi_i * z / 3)
    rw [← Complex.exp_nat_mul]
    congr 1
    simp only [two_pi_i]
    push_cast
    ring
  simp only [weighted_root_sum]
  rw [x1, mul_assoc, ← Complex.exp_add]
  congr 2
  ring

theorem exp_argument_real_imag_parts (z : ℂ) (a : ℝ) : (two_pi_i * ((a : ℂ) - z) / 3).re = 2 * Real.pi * z.im / 3 ∧
    (two_pi_i * ((a : ℂ) - z) / 3).im = 2 * Real.pi * (a - z.re) / 3 := by
  simp only [two_pi_i]
  constructor <;> simp

theorem hasFDeriv_re_of_hasDerivAt (h0 : eisenstein_lambert_series) (a : ℝ) {z : ℂ} (h : 12 ≤ z.im) :
    |(e4_over_eta4_sq z * Complex.exp (two_pi_i * a / 3)).re -
        Real.exp (2 * Real.pi * z.im / 3) * Real.cos (2 * Real.pi * (a - z.re) / 3)| ≤
      Real.exp (2 * Real.pi * z.im / 3) / 100 ∧
    ‖e4_over_eta4_sq z * Complex.exp (two_pi_i * a / 3)‖ ≤ 101 / 100 * Real.exp (2 * Real.pi * z.im / 3) := by
  have p := product_close_to_one h0 h
  obtain ⟨period_matrix_col0, period_matrix_col1⟩ := exp_argument_real_imag_parts z a
  rw [exp_shift_identity]
  set w := Complex.exp (two_pi_i * ((a : ℂ) - z) / 3) with hw
  have perturbation_weight : ‖w‖ = Real.exp (2 * Real.pi * z.im / 3) := by rw [hw, Complex.norm_exp, period_matrix_col0]
  have scaled_matrix_entry : w.re = Real.exp (2 * Real.pi * z.im / 3) * Real.cos (2 * Real.pi * (a - z.re) / 3) := by
    rw [hw, Complex.exp_re, period_matrix_col0, period_matrix_col1]
  have e : weighted_root_sum z * w = w + (weighted_root_sum z - 1) * w := by ring
  constructor
  · rw [e, Complex.add_re, scaled_matrix_entry, add_sub_cancel_left]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, perturbation_weight]
    have := mul_le_mul_of_nonneg_right p (Real.exp_pos (2 * Real.pi * z.im / 3)).le
    linarith
  · rw [norm_mul, perturbation_weight]
    have := norm_le_one_add_of_norm_sub_one_le p
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

theorem real_part_lower_bound (h0 : eisenstein_lambert_series) (a : ℝ) {z : ℂ} (hx : |z.re - a| ≤ 1 / 8) (hy : 20 ≤ z.im) :
    0 < (e4_over_eta4_sq z * Complex.exp (two_pi_i * a / 3)).re - 2 * Real.exp (8 * Real.pi) := by
  obtain ⟨k, -⟩ := hasFDeriv_re_of_hasDerivAt h0 a (show 12 ≤ z.im by linarith)
  set R := Real.exp (2 * Real.pi * z.im / 3) with hR
  set θ := 2 * Real.pi * (a - z.re) / 3 with hθ
  have main_composite_result_height_bounds := Real.pi_gt_three
  have primrec2_pair_fst := Real.pi_lt_d2
  have t2 : θ ^ 2 ≤ 1 / 10 := by
    have nat_index_eq : |a - z.re| ≤ 1 / 8 := by rw [abs_sub_comm]; exact hx
    have pair_two_eq_add : θ ^ 2 = (2 * Real.pi / 3) ^ 2 * (a - z.re) ^ 2 := by rw [hθ]; ring
    have pair_three_eq_mul : (a - z.re) ^ 2 ≤ 1 / 64 := by
      have := sq_le_sq' (abs_le.1 nat_index_eq).1 (abs_le.1 nat_index_eq).2
      linarith
    have pair_four_eq_neg : (2 * Real.pi / 3) ^ 2 ≤ 5 := by nlinarith
    rw [pair_two_eq_add]
    nlinarith
  have c : 1 / 2 ≤ Real.cos θ := by
    have := Real.one_sub_sq_div_two_le_cos (x := θ)
    linarith
  have cross_ratio_field : 0 < R := Real.exp_pos _
  have good_pair_condition_algebraic_independence_heights_3 : 17 * Real.exp (8 * Real.pi) ≤ R := by
    have a1 : 8 * Real.pi + 16 ≤ 2 * Real.pi * z.im / 3 := by nlinarith
    have a2 := Real.exp_le_exp.2 a1
    rw [Real.exp_add] at a2
    have a3 : (17 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
    have a_le_t_minus_invR_times_J_with_Q := mul_le_mul_of_nonneg_left a3 (Real.exp_pos (8 * Real.pi)).le
    rw [← hR] at a2
    linarith
  have pair_two_eq_add := (abs_le.1 k).1
  have pair_three_eq_mul := mul_le_mul_of_nonneg_left c cross_ratio_field.le
  have opaque_ten_hypothesis_implication_chain := Real.exp_pos (8 * Real.pi)
  linarith

theorem cos_at_unit_circle (t : ℝ) (ht : |t| = 1) : Real.cos (2 * Real.pi * t / 3) = -1 / 2 := by
  have c : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  rcases abs_eq (zero_le_one) |>.1 ht with h | h
  · rw [h, mul_one]; exact c
  · rw [h, show 2 * Real.pi * -1 / 3 = -(2 * Real.pi / 3) by ring, Real.cos_neg]; exact c

theorem preimage_2 (h0 : eisenstein_lambert_series) (a : ℝ) {z : ℂ} (hx : |z.re - a| ≤ 1) (hy : 12 ≤ z.im)
    (hp : 0 < (e4_over_eta4_sq z * Complex.exp (two_pi_i * a / 3)).re - 2 * Real.exp (8 * Real.pi)) :
    |z.re - a| < 1 ∧ 12 < z.im := by
  obtain ⟨k, mk_pair_from_group_elem⟩ := hasFDeriv_re_of_hasDerivAt h0 a hy
  have opaque_ten_hypothesis_implication_chain := Real.exp_pos (8 * Real.pi)
  have cross_ratio_field := Real.exp_pos (2 * Real.pi * z.im / 3)
  constructor
  · by_contra q
    have field_extension_valuation_closure : |a - z.re| = 1 := by rw [abs_sub_comm]; linarith
    rw [cos_at_unit_circle _ field_extension_valuation_closure] at k
    have := (abs_le.1 k).2
    linarith
  · by_contra q
    have field_extension_valuation_closure : z.im = 12 := by linarith
    have pair_two_eq_add := (Complex.re_le_norm _).trans mk_pair_from_group_elem
    rw [field_extension_valuation_closure, show 2 * Real.pi * 12 / 3 = 8 * Real.pi by ring] at pair_two_eq_add
    linarith

theorem imaginary_part_le_norm_sq (h0 : eisenstein_lambert_series) {z : ℂ} (h : 12 ≤ z.im) :
    z.im ≤ (e4_over_eta4_sq z).re * (e4_over_eta4_sq z).re + (e4_over_eta4_sq z).im * (e4_over_eta4_sq z).im := by
  obtain ⟨-, -, -, hc, -, -, -, -, total_scale, -⟩ := weight_function_sieve_bilinear_intersection_axioms h0 h
  obtain ⟨mu_prime_at_base, true_side_finset, im_norm_product_bound, -⟩ := zeta_norm_bounds h0 h
  have e : (e4_over_eta4_sq z).re * (e4_over_eta4_sq z).re + (e4_over_eta4_sq z).im * (e4_over_eta4_sq z).im = ‖e4_over_eta4_sq z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [e]
  have n1 : ‖e4_over_eta4_sq z‖ * ‖epsilon_M z‖ = 1 := by rw [← norm_mul, hc, norm_one]
  set E := ‖abc_analytic_foundation.e_anticommutation (z / 6)‖
  have power_p_minus_one_in_closure : z.im * ‖epsilon_M z‖ ≤ 1 := by
    have nat_index_eq := mul_le_mul_of_nonneg_left total_scale (show (0 : ℝ) ≤ z.im by linarith)
    have pair_two_eq_add : z.im * (13 / 10 * E ^ 2) = 13 / 10 * (z.im * E) * E := by ring
    have pair_three_eq_mul := mul_le_mul im_norm_product_bound true_side_finset mu_prime_at_base.le (by norm_num)
    nlinarith
  have four_vector_interleave : ‖epsilon_M z‖ ≤ 1 := by
    have : (1 : ℝ) ≤ z.im := by linarith
    nlinarith [norm_nonneg (epsilon_M z)]
  have g1 : 1 ≤ ‖e4_over_eta4_sq z‖ := by nlinarith [norm_nonneg (e4_over_eta4_sq z), norm_nonneg (epsilon_M z)]
  have parameter_y_at_least_one : z.im ≤ ‖e4_over_eta4_sq z‖ := by nlinarith [norm_nonneg (e4_over_eta4_sq z), norm_nonneg (epsilon_M z)]
  nlinarith

end strip_domain_existence

end

end bounded_height_finiteness.K
