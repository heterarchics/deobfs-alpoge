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
    pair_with_shift z * Complex.exp (two_pi_i * a / 3) = real_to_complex z * Complex.exp (two_pi_i * (a - z) / 3) := by
  have x1 : abc_analytic_foundation.exp_decay_factor (z / 6) ^ 2 = Complex.exp (two_pi_i * z / 3) := by
    show Complex.exp (2 * Real.pi * Complex.I * (z / 6)) ^ 2 = Complex.exp (two_pi_i * z / 3)
    rw [← Complex.exp_nat_mul]
    congr 1
    simp only [two_pi_i]
    push_cast
    ring
  simp only [real_to_complex]
  rw [x1, mul_assoc, ← Complex.exp_add]
  congr 2
  ring

theorem exp_argument_real_imag_parts (z : ℂ) (a : ℝ) : (two_pi_i * ((a : ℂ) - z) / 3).re = 2 * Real.pi * z.im / 3 ∧
    (two_pi_i * ((a : ℂ) - z) / 3).im = 2 * Real.pi * (a - z.re) / 3 := by
  simp only [two_pi_i]
  constructor <;> simp

theorem hasFDeriv_re_of_hasDerivAt (h0 : eisenstein_lambert_series) (a : ℝ) {z : ℂ} (h : 12 ≤ z.im) :
    |(pair_with_shift z * Complex.exp (two_pi_i * a / 3)).re -
        Real.exp (2 * Real.pi * z.im / 3) * Real.cos (2 * Real.pi * (a - z.re) / 3)| ≤
      Real.exp (2 * Real.pi * z.im / 3) / 100 ∧
    ‖pair_with_shift z * Complex.exp (two_pi_i * a / 3)‖ ≤ 101 / 100 * Real.exp (2 * Real.pi * z.im / 3) := by
  have p := product_close_to_one h0 h
  obtain ⟨w_of_EE_identity, w_of_WEx_identity⟩ := exp_argument_real_imag_parts z a
  rw [exp_shift_identity]
  set w := Complex.exp (two_pi_i * ((a : ℂ) - z) / 3) with hw
  have perturbation_weight : ‖w‖ = Real.exp (2 * Real.pi * z.im / 3) := by rw [hw, Complex.norm_exp, w_of_EE_identity]
  have scaled_matrix_entry : w.re = Real.exp (2 * Real.pi * z.im / 3) * Real.cos (2 * Real.pi * (a - z.re) / 3) := by
    rw [hw, Complex.exp_re, w_of_EE_identity, w_of_WEx_identity]
  have e : real_to_complex z * w = w + (real_to_complex z - 1) * w := by ring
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
    0 < (pair_with_shift z * Complex.exp (two_pi_i * a / 3)).re - 2 * Real.exp (8 * Real.pi) := by
  obtain ⟨k, -⟩ := hasFDeriv_re_of_hasDerivAt h0 a (show 12 ≤ z.im by linarith)
  set R := Real.exp (2 * Real.pi * z.im / 3) with hR
  set θ := 2 * Real.pi * (a - z.re) / 3 with hθ
  have two_pow_le_ack_three := Real.pi_gt_three
  have pow_four_le_two_pow := Real.pi_lt_d2
  have t2 : θ ^ 2 ≤ 1 / 10 := by
    have matrix_right_inverse : |a - z.re| ≤ 1 / 8 := by rw [abs_sub_comm]; exact hx
    have matrix_left_inverse : θ ^ 2 = (2 * Real.pi / 3) ^ 2 * (a - z.re) ^ 2 := by rw [hθ]; ring
    have unit_shift_lemma : (a - z.re) ^ 2 ≤ 1 / 64 := by
      have := sq_le_sq' (abs_le.1 matrix_right_inverse).1 (abs_le.1 matrix_right_inverse).2
      linarith
    have pair_four_eq_neg_2 : (2 * Real.pi / 3) ^ 2 ≤ 5 := by nlinarith
    rw [matrix_left_inverse]
    nlinarith
  have c : 1 / 2 ≤ Real.cos θ := by
    have := Real.one_sub_sq_div_two_le_cos (x := θ)
    linarith
  have pair_relation_def : 0 < R := Real.exp_pos _
  have bad_reduction_condition : 17 * Real.exp (8 * Real.pi) ≤ R := by
    have a1 : 8 * Real.pi + 16 ≤ 2 * Real.pi * z.im / 3 := by nlinarith
    have a2 := Real.exp_le_exp.2 a1
    rw [Real.exp_add] at a2
    have a3 : (17 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
    have a_le_t_minus_invR_times_J_with_Q := mul_le_mul_of_nonneg_left a3 (Real.exp_pos (8 * Real.pi)).le
    rw [← hR] at a2
    linarith
  have matrix_left_inverse := (abs_le.1 k).1
  have unit_shift_lemma := mul_le_mul_of_nonneg_left c pair_relation_def.le
  have opaque_ten_hypothesis_implication_chain := Real.exp_pos (8 * Real.pi)
  linarith

theorem cos_at_unit_circle (t : ℝ) (ht : |t| = 1) : Real.cos (2 * Real.pi * t / 3) = -1 / 2 := by
  have c : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  rcases abs_eq (zero_le_one) |>.1 ht with h | h
  · rw [h, mul_one]; exact c
  · rw [h, show 2 * Real.pi * -1 / 3 = -(2 * Real.pi / 3) by ring, Real.cos_neg]; exact c

theorem bound_witness (h0 : eisenstein_lambert_series) (a : ℝ) {z : ℂ} (hx : |z.re - a| ≤ 1) (hy : 12 ≤ z.im)
    (hp : 0 < (pair_with_shift z * Complex.exp (two_pi_i * a / 3)).re - 2 * Real.exp (8 * Real.pi)) :
    |z.re - a| < 1 ∧ 12 < z.im := by
  obtain ⟨k, trace_norm_lt_one_implies_x_small⟩ := hasFDeriv_re_of_hasDerivAt h0 a hy
  have opaque_ten_hypothesis_implication_chain := Real.exp_pos (8 * Real.pi)
  have pair_relation_def := Real.exp_pos (2 * Real.pi * z.im / 3)
  constructor
  · by_contra q
    have q_bracket_bound : |a - z.re| = 1 := by rw [abs_sub_comm]; linarith
    rw [cos_at_unit_circle _ q_bracket_bound] at k
    have := (abs_le.1 k).2
    linarith
  · by_contra q
    have q_bracket_bound : z.im = 12 := by linarith
    have matrix_left_inverse := (Complex.re_le_norm _).trans trace_norm_lt_one_implies_x_small
    rw [q_bracket_bound, show 2 * Real.pi * 12 / 3 = 8 * Real.pi by ring] at matrix_left_inverse
    linarith

theorem imaginary_part_le_norm_sq (h0 : eisenstein_lambert_series) {z : ℂ} (h : 12 ≤ z.im) :
    z.im ≤ (pair_with_shift z).re * (pair_with_shift z).re + (pair_with_shift z).im * (pair_with_shift z).im := by
  obtain ⟨-, -, -, hc, -, -, -, -, total_scale, -⟩ := weight_function_sieve_bilinear_intersection_axioms h0 h
  obtain ⟨mu_prime_at_base, true_side_finset, Y_function_D_at_four, -⟩ := zeta_norm_bounds h0 h
  have e : (pair_with_shift z).re * (pair_with_shift z).re + (pair_with_shift z).im * (pair_with_shift z).im = ‖pair_with_shift z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [e]
  have n1 : ‖pair_with_shift z‖ * ‖epsilon_M z‖ = 1 := by rw [← norm_mul, hc, norm_one]
  set E := ‖abc_analytic_foundation.exp_decay_factor (z / 6)‖
  have power_p_minus_one_in_closure : z.im * ‖epsilon_M z‖ ≤ 1 := by
    have matrix_right_inverse := mul_le_mul_of_nonneg_left total_scale (show (0 : ℝ) ≤ z.im by linarith)
    have matrix_left_inverse : z.im * (13 / 10 * E ^ 2) = 13 / 10 * (z.im * E) * E := by ring
    have unit_shift_lemma := mul_le_mul Y_function_D_at_four true_side_finset mu_prime_at_base.le (by norm_num)
    nlinarith
  have four_vector_interleave : ‖epsilon_M z‖ ≤ 1 := by
    have : (1 : ℝ) ≤ z.im := by linarith
    nlinarith [norm_nonneg (epsilon_M z)]
  have g1 : 1 ≤ ‖pair_with_shift z‖ := by nlinarith [norm_nonneg (pair_with_shift z), norm_nonneg (epsilon_M z)]
  have one_le_y_x : z.im ≤ ‖pair_with_shift z‖ := by nlinarith [norm_nonneg (pair_with_shift z), norm_nonneg (epsilon_M z)]
  nlinarith

end strip_domain_existence

end

end bounded_height_finiteness.K
