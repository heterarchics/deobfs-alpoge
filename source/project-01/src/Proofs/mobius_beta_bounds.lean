import Mathlib
import Proofs.monomial_span_vanishing

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.H.mobius_transform_beta_bounds

open Metric

theorem mobius_in_unit_ball {u : ℂ} (hu : 0 < u.im) : abc_analytic_foundation.e_anticommutation u ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, abc_analytic_foundation.q_param_norm_formula]
  have := Real.pi_pos
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp 0 := Real.exp_lt_exp.2 (by nlinarith)
    _ = 1 := Real.exp_zero

theorem beta_real_part_decomposition {n : ℕ} (P : abc_analytic_foundation.analytic_data_structure n) (u : ℂ) (k : Fin n) :
    (P.β u k).re = (P.e k : ℝ) * u.re + (P.φ k (abc_analytic_foundation.e_anticommutation u)).re := by
  simp [abc_analytic_foundation.analytic_data_structure.β]

theorem beta_imaginary_part_lower_bound {n : ℕ} (P : abc_analytic_foundation.analytic_data_structure n) (u : ℂ) (k : Fin n) :
    (P.β u k).im = (P.e k : ℝ) * u.im + (P.φ k (abc_analytic_foundation.e_anticommutation u)).im := by
  simp [abc_analytic_foundation.analytic_data_structure.β]

theorem phi_bounded_by_B {n : ℕ} (P : abc_analytic_foundation.analytic_data_structure n) {u : ℂ} (hu : 0 < u.im) (k : Fin n) :
    ‖P.φ k (abc_analytic_foundation.e_anticommutation u)‖ ≤ |P.B| :=
  (P.bound k _ (mobius_in_unit_ball hu)).trans (le_abs_self _)

theorem beta_bounds_on_region_R {n : ℕ} (P : abc_analytic_foundation.analytic_data_structure n) {u : ℂ} (hu : u ∈ abc_analytic_foundation.R) (k : Fin n) :
    |(P.β u k).re| ≤ (∑ j, (P.e j : ℝ)) + |P.B| ∧
      (P.e k : ℝ) * u.im + P.residual_vector ≤ (P.β u k).im := by
  obtain ⟨h0, h1, h2⟩ := hu
  have hpos : 0 < u.im := by linarith
  have hφ := phi_bounded_by_B P hpos k
  have h_div_le : (P.e k : ℝ) ≤ ∑ j, (P.e j : ℝ) :=
    Finset.single_le_sum (f := fun j => (P.e j : ℝ)) (fun j _ => Nat.cast_nonneg _)
      (Finset.mem_univ k)
  have he0 : (0 : ℝ) ≤ P.e k := Nat.cast_nonneg _
  constructor
  · rw [beta_real_part_decomposition]
    have h3 := Complex.abs_re_le_norm (P.φ k (abc_analytic_foundation.e_anticommutation u))
    have h4 : |(P.e k : ℝ) * u.re| ≤ P.e k := by
      rw [abs_mul, abs_of_nonneg he0, abs_of_nonneg h0]
      nlinarith
    calc |(P.e k : ℝ) * u.re + (P.φ k (abc_analytic_foundation.e_anticommutation u)).re|
        ≤ |(P.e k : ℝ) * u.re| + |(P.φ k (abc_analytic_foundation.e_anticommutation u)).re| := abs_add_le _ _
      _ ≤ (∑ j, (P.e j : ℝ)) + |P.B| := by linarith
  · rw [beta_imaginary_part_lower_bound]
    have := P.h_residual_bound_2 k _ (mobius_in_unit_ball hpos)
    linarith

theorem matrix_action_real_imag_split {g : Matrix (Fin 2) (Fin 2) ℤ} {z w : ℂ} (h : abc_analytic_foundation.mobius_fixed_point g z w) :
    (g 0 0 : ℝ) * z.re + g 0 1 = w.re * ((g 1 0 : ℝ) * z.re + g 1 1) - w.im * ((g 1 0 : ℝ) * z.im) ∧
      (g 0 0 : ℝ) * z.im = w.im * ((g 1 0 : ℝ) * z.re + g 1 1) + w.re * ((g 1 0 : ℝ) * z.im) := by
  have h2 := h.2
  constructor
  · have := congrArg Complex.re h2
    simp [Complex.mul_re, Complex.mul_im] at this
    linarith
  · have := congrArg Complex.im h2
    simp [Complex.mul_re, Complex.mul_im] at this
    linarith

theorem integer_zero_or_abs_ge_one (m : ℤ) : (m : ℝ) = 0 ∨ 1 ≤ |(m : ℝ)| := by
  rcases eq_or_ne m 0 with h | h
  · left; simp [h]
  · right
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs h
    rw [← Int.cast_abs]
    exact_mod_cast this

theorem determinant_identity_from_linear_system (a b c d x1 parameter_y_at_least_one C0prime_lower_bound y2 : ℝ)
    (hasFDeriv_re_of_hasDerivAt : a * x1 + b = C0prime_lower_bound * (c * x1 + d) - y2 * (c * parameter_y_at_least_one))
    (hasFDeriv_im_of_hasDerivAt : a * parameter_y_at_least_one = y2 * (c * x1 + d) + C0prime_lower_bound * (c * parameter_y_at_least_one)) :
    y2 * ((c * x1 + d) ^ 2 + (c * parameter_y_at_least_one) ^ 2) = (a * d - b * c) * parameter_y_at_least_one := by
  linear_combination (-(c * x1 + d)) * hasFDeriv_im_of_hasDerivAt + (c * parameter_y_at_least_one) * hasFDeriv_re_of_hasDerivAt

theorem polynomial_inequalities_for_large_A_X (A X : ℝ) (hA : 1 ≤ A) (hX : 1 ≤ X) :
    A * X + A ^ 2 * X * A ≤ 2 * A ^ 3 * X ^ 2 ∧ A * X * (A * X) + A * (A * X) ≤ 2 * A ^ 2 * X ^ 2 ∧
      A * (A * X) + X + 2 * A ^ 3 * X ^ 2 * A ≤ 4 * A ^ 4 * X ^ 2 ∧
        2 * A ^ 3 * X ^ 2 ≤ 4 * A ^ 4 * X ^ 2 ∧ A ^ 2 * X ≤ 4 * A ^ 4 * X ^ 2 ∧
          X ≤ 4 * A ^ 4 * X ^ 2 ∧ 2 * A * X ≤ 4 * A ^ 4 * X ^ 2 := by
  have h_idempotent_eq : X ≤ X ^ 2 := by nlinarith
  have hA2 : A ≤ A ^ 2 := by nlinarith
  have coeff_map_2 : A ^ 2 ≤ A ^ 3 := by nlinarith
  have h_pow_le_pow_4 : A ^ 3 ≤ A ^ 4 := by nlinarith
  have hX2 : 1 ≤ X ^ 2 := by nlinarith
  have homogeneous_ideal_mem : 1 ≤ A ^ 4 := by nlinarith
  have e1 : A * X ≤ A ^ 3 * X ^ 2 := by nlinarith
  have e2 : A ^ 2 * X * A = A ^ 3 * X := by ring
  have phi_preserves_sum_condition : A ^ 3 * X ≤ A ^ 3 * X ^ 2 := by nlinarith
  have bounded_rational_projection_from_linear_map : A * X * (A * X) = A ^ 2 * X ^ 2 := by ring
  have bounded_height_and_index_main_implication : A * (A * X) ≤ A ^ 2 * X ^ 2 := by nlinarith
  have nonzero_weight_existence_main_implication_chains_2 : A ^ 2 * X ^ 2 ≤ A ^ 4 * X ^ 2 := by nlinarith
  have h_weight_3 : X ≤ A ^ 4 * X ^ 2 := by nlinarith
  have opaque_ten_hypothesis_implication_chain : 2 * A ^ 3 * X ^ 2 * A = 2 * A ^ 4 * X ^ 2 := by ring
  have bilinear_vanishing_main_implication : A ^ 3 * X ^ 2 ≤ A ^ 4 * X ^ 2 := by nlinarith
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : A ^ 2 * X ≤ A ^ 4 * X ^ 2 := by nlinarith
  have h_block_one : A * X ≤ A ^ 4 * X ^ 2 := by nlinarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem matrix_coefficients_bounded_by_A4X2 (a b c d x1 parameter_y_at_least_one C0prime_lower_bound y2 K residual_vector X A : ℝ)
    (ha : a = 0 ∨ 1 ≤ |a|) (hc : c = 0 ∨ 1 ≤ |c|) (hd : d = 0 ∨ 1 ≤ |d|)
    (hx1 : |x1| ≤ K) (hx2 : |C0prime_lower_bound| ≤ K) (hy0 : 0 < residual_vector) (hy1 : residual_vector ≤ parameter_y_at_least_one) (hy2 : residual_vector ≤ y2)
    (hN : 0 < a * d - b * c) (hNX : a * d - b * c ≤ X) (hX : 1 ≤ X)
    (hA1 : 1 ≤ A) (hKA : K ≤ A) (hyA : residual_vector⁻¹ ≤ A)
    (hasFDeriv_re_of_hasDerivAt : a * x1 + b = C0prime_lower_bound * (c * x1 + d) - y2 * (c * parameter_y_at_least_one))
    (hasFDeriv_im_of_hasDerivAt : a * parameter_y_at_least_one = y2 * (c * x1 + d) + C0prime_lower_bound * (c * parameter_y_at_least_one)) :
    |a| ≤ 4 * A ^ 4 * X ^ 2 ∧ |b| ≤ 4 * A ^ 4 * X ^ 2 ∧ |c| ≤ 4 * A ^ 4 * X ^ 2 ∧
      |d| ≤ 4 * A ^ 4 * X ^ 2 := by
  obtain ⟨f1, f2, pair_three_eq_not, pair_four_eq_and, pair_five_eq_ex, pair_six_eq_bind, G_property_7⟩ := polynomial_inequalities_for_large_A_X A X hA1 hX
  have hK0 : 0 ≤ K := (abs_nonneg _).trans hx1
  have h_poly_coeff_nonneg : 0 ≤ A := by linarith
  have is_integral_y : 1 ≤ A * residual_vector := by
    have := mul_le_mul_of_nonneg_right hyA hy0.le
    rwa [inv_mul_cancel₀ hy0.ne'] at this
  have h_log_height_nonneg_4 : 0 ≤ X := by linarith
  have h_nonneg_product_5 : 0 ≤ A * X := mul_nonneg h_poly_coeff_nonneg h_log_height_nonneg_4
  have im_beta_pos : 0 < parameter_y_at_least_one := by linarith
  have beta_im_positive : 0 < y2 := by linarith
  have h_residual_bound : ∀ t M : ℝ, 0 ≤ t → t * residual_vector ≤ M → t ≤ A * M := by
    intro t M ht h
    calc t = t * 1 := by ring
      _ ≤ t * (A * residual_vector) := mul_le_mul_of_nonneg_left is_integral_y ht
      _ = A * (t * residual_vector) := by ring
      _ ≤ A * M := mul_le_mul_of_nonneg_left h h_poly_coeff_nonneg
  have key := determinant_identity_from_linear_system a b c d x1 parameter_y_at_least_one C0prime_lower_bound y2 hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
  rcases hc with hc0 | hc1
  ·
    subst hc0
    have matrix_det_norm_lower_bound : 0 < a * d := by linarith
    have imaginary_part_inequality : 1 ≤ |a| := by
      rcases ha with h | h
      · simp [h] at matrix_det_norm_lower_bound
      · exact h
    have moller_column_decomposition : 1 ≤ |d| := by
      rcases hd with h | h
      · simp [h] at matrix_det_norm_lower_bound
      · exact h
    have diag_product_bound : |a| * |d| ≤ X := by
      rw [← abs_mul, abs_of_pos matrix_det_norm_lower_bound]; linarith
    have coeff_abs_le_x : |a| ≤ X :=
      (le_mul_of_one_le_right (abs_nonneg a) moller_column_decomposition).trans diag_product_bound
    have h_diff_at_zero : |d| ≤ X :=
      (le_mul_of_one_le_left (abs_nonneg d) imaginary_part_inequality).trans diag_product_bound
    have hb : b = C0prime_lower_bound * d - a * x1 := by linarith
    have b_bound : |b| ≤ 2 * A * X := by
      rw [hb]
      calc |C0prime_lower_bound * d - a * x1| ≤ |C0prime_lower_bound * d| + |a * x1| := abs_sub _ _
        _ = |C0prime_lower_bound| * |d| + |a| * |x1| := by rw [abs_mul, abs_mul]
        _ ≤ A * X + X * A := by
            apply add_le_add
            · exact mul_le_mul (hx2.trans hKA) h_diff_at_zero (abs_nonneg _) h_poly_coeff_nonneg
            · exact mul_le_mul coeff_abs_le_x (hx1.trans hKA) (abs_nonneg _) h_log_height_nonneg_4
        _ = 2 * A * X := by ring
    have h_c_sq_bound : |(0 : ℝ)| ≤ 4 * A ^ 4 * X ^ 2 := by
      rw [abs_zero]; linarith
    exact ⟨by linarith, by linarith, h_c_sq_bound, by linarith⟩
  ·
    have norm_inv_two_complex_le_one : 1 ≤ c ^ 2 := by
      have := one_le_pow₀ (n := 2) hc1
      rwa [sq_abs] at this
    have hcc : |c| ≤ c ^ 2 := by
      have : |c| * 1 ≤ |c| * |c| := mul_le_mul_of_nonneg_left hc1 (abs_nonneg c)
      rw [mul_one, abs_mul_abs_self] at this
      rwa [sq]
    generalize hp : c * x1 + d = p at hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt key
    generalize h_det_nonzero : a * d - b * c = N at hN hNX key
    have hq : parameter_y_at_least_one * (c ^ 2 * parameter_y_at_least_one * y2) ≤ parameter_y_at_least_one * N := by
      have : y2 * (c * parameter_y_at_least_one) ^ 2 ≤ y2 * (p ^ 2 + (c * parameter_y_at_least_one) ^ 2) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg p)) beta_im_positive.le
      calc parameter_y_at_least_one * (c ^ 2 * parameter_y_at_least_one * y2) = y2 * (c * parameter_y_at_least_one) ^ 2 := by ring
        _ ≤ y2 * (p ^ 2 + (c * parameter_y_at_least_one) ^ 2) := this
        _ = parameter_y_at_least_one * N := by rw [key]; ring
    have quad_bound_2 : c ^ 2 * parameter_y_at_least_one * y2 ≤ N := le_of_mul_le_mul_left hq im_beta_pos
    have h_c2_y2_le_x : c ^ 2 * parameter_y_at_least_one * y2 ≤ X := quad_bound_2.trans hNX
    have h1 : parameter_y_at_least_one * residual_vector ≤ X := by
      have : 1 * parameter_y_at_least_one * residual_vector ≤ c ^ 2 * parameter_y_at_least_one * y2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right norm_inv_two_complex_le_one im_beta_pos.le) hy2 hy0.le (by positivity)
      linarith
    have h2 : y2 * residual_vector ≤ X := by
      have : 1 * residual_vector * y2 ≤ c ^ 2 * parameter_y_at_least_one * y2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul norm_inv_two_complex_le_one hy1 hy0.le (by positivity)) beta_im_positive.le
      linarith
    have param_y_le_a_x : parameter_y_at_least_one ≤ A * X := h_residual_bound parameter_y_at_least_one X im_beta_pos.le h1
    have y2_le_ax : y2 ≤ A * X := h_residual_bound y2 X beta_im_positive.le h2
    have param_y_bound : |c| * parameter_y_at_least_one ≤ A * X := by
      apply h_residual_bound _ _ (by positivity)
      have h5 : |c| * parameter_y_at_least_one * residual_vector ≤ c ^ 2 * parameter_y_at_least_one * residual_vector :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc im_beta_pos.le) hy0.le
      have reduction_coordinate_height_dichotomy : c ^ 2 * parameter_y_at_least_one * residual_vector ≤ c ^ 2 * parameter_y_at_least_one * y2 :=
        mul_le_mul_of_nonneg_left hy2 (by positivity)
      linarith
    have c_le_x : |c| ≤ A ^ 2 * X := by
      have z_sub_x_ne_zero : residual_vector * residual_vector ≤ parameter_y_at_least_one * y2 := mul_le_mul hy1 hy2 hy0.le im_beta_pos.le
      have h7 : c ^ 2 * residual_vector ≤ A * X := by
        apply h_residual_bound _ _ (by positivity)
        have : c ^ 2 * (residual_vector * residual_vector) ≤ c ^ 2 * (parameter_y_at_least_one * y2) := mul_le_mul_of_nonneg_left z_sub_x_ne_zero (sq_nonneg c)
        calc c ^ 2 * residual_vector * residual_vector = c ^ 2 * (residual_vector * residual_vector) := by ring
          _ ≤ c ^ 2 * (parameter_y_at_least_one * y2) := this
          _ = c ^ 2 * parameter_y_at_least_one * y2 := by ring
          _ ≤ X := h_c2_y2_le_x
      have h_sub_ne_zero : c ^ 2 ≤ A * (A * X) := h_residual_bound _ _ (sq_nonneg c) h7
      calc |c| ≤ c ^ 2 := hcc
        _ ≤ A * (A * X) := h_sub_ne_zero
        _ = A ^ 2 * X := by ring
    have hp2 : p ^ 2 * residual_vector ≤ A * X * X := by
      have eval_sum_result : y2 * p ^ 2 ≤ N * parameter_y_at_least_one := by
        rw [← key]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) beta_im_positive.le
      have hd_one_one : N * parameter_y_at_least_one ≤ X * (A * X) := mul_le_mul hNX param_y_le_a_x im_beta_pos.le h_log_height_nonneg_4
      have h12 : residual_vector * p ^ 2 ≤ y2 * p ^ 2 := mul_le_mul_of_nonneg_right hy2 (sq_nonneg p)
      calc p ^ 2 * residual_vector = residual_vector * p ^ 2 := by ring
        _ ≤ X * (A * X) := by linarith
        _ = A * X * X := by ring
    have hpX : |p| ≤ A * X := by
      have h13 : p ^ 2 ≤ A * (A * X * X) := h_residual_bound _ _ (sq_nonneg p) hp2
      have one_minus_s_sq : p ^ 2 ≤ (A * X) ^ 2 := by
        calc p ^ 2 ≤ A * (A * X * X) := h13
          _ = (A * X) ^ 2 := by ring
      exact abs_le_of_sq_le_sq one_minus_s_sq h_nonneg_product_5
    have h_diff_at_zero : |d| ≤ 2 * A ^ 3 * X ^ 2 := by
      have hd' : d = p - c * x1 := by rw [← hp]; ring
      rw [hd']
      calc |p - c * x1| ≤ |p| + |c * x1| := abs_sub _ _
        _ = |p| + |c| * |x1| := by rw [abs_mul]
        _ ≤ A * X + A ^ 2 * X * A := by
            apply add_le_add hpX
            exact mul_le_mul c_le_x (hx1.trans hKA) (abs_nonneg _) (by positivity)
        _ ≤ 2 * A ^ 3 * X ^ 2 := f1
    have coeff_abs_le_x : |a| ≤ 2 * A ^ 3 * X ^ 2 := by
      have h_pow_le_3 : |a| * parameter_y_at_least_one ≤ 2 * A ^ 2 * X ^ 2 := by
        have : |a| * parameter_y_at_least_one = |y2 * p + C0prime_lower_bound * (c * parameter_y_at_least_one)| := by
          rw [← hasFDeriv_im_of_hasDerivAt, abs_mul, abs_of_pos im_beta_pos]
        rw [this]
        calc |y2 * p + C0prime_lower_bound * (c * parameter_y_at_least_one)| ≤ |y2 * p| + |C0prime_lower_bound * (c * parameter_y_at_least_one)| := abs_add_le _ _
          _ = y2 * |p| + |C0prime_lower_bound| * (|c| * parameter_y_at_least_one) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos beta_im_positive, abs_of_pos im_beta_pos]
          _ ≤ A * X * (A * X) + A * (A * X) := by
              apply add_le_add
              · exact mul_le_mul y2_le_ax hpX (abs_nonneg _) h_nonneg_product_5
              · exact mul_le_mul (hx2.trans hKA) param_y_bound (by positivity) h_poly_coeff_nonneg
          _ ≤ 2 * A ^ 2 * X ^ 2 := f2
      have pow_k_eq_16 : |a| * residual_vector ≤ 2 * A ^ 2 * X ^ 2 := by
        have := mul_le_mul_of_nonneg_left hy1 (abs_nonneg a)
        linarith
      have apply_bound_lemma : |a| ≤ A * (2 * A ^ 2 * X ^ 2) := h_residual_bound _ _ (abs_nonneg a) pow_k_eq_16
      calc |a| ≤ A * (2 * A ^ 2 * X ^ 2) := apply_bound_lemma
        _ = 2 * A ^ 3 * X ^ 2 := by ring
    have b_bound : |b| ≤ 4 * A ^ 4 * X ^ 2 := by
      have hb' : b = C0prime_lower_bound * p - y2 * (c * parameter_y_at_least_one) - a * x1 := by linarith
      have one_le_pow_eighteen : y2 * (|c| * parameter_y_at_least_one) ≤ X := by
        have : y2 * (|c| * parameter_y_at_least_one) ≤ y2 * (c ^ 2 * parameter_y_at_least_one) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcc im_beta_pos.le) beta_im_positive.le
        calc y2 * (|c| * parameter_y_at_least_one) ≤ y2 * (c ^ 2 * parameter_y_at_least_one) := this
          _ = c ^ 2 * parameter_y_at_least_one * y2 := by ring
          _ ≤ X := h_c2_y2_le_x
      rw [hb']
      calc |C0prime_lower_bound * p - y2 * (c * parameter_y_at_least_one) - a * x1| ≤ |C0prime_lower_bound * p - y2 * (c * parameter_y_at_least_one)| + |a * x1| := abs_sub _ _
        _ ≤ |C0prime_lower_bound * p| + |y2 * (c * parameter_y_at_least_one)| + |a * x1| := by
            have := abs_sub (C0prime_lower_bound * p) (y2 * (c * parameter_y_at_least_one)); linarith
        _ = |C0prime_lower_bound| * |p| + y2 * (|c| * parameter_y_at_least_one) + |a| * |x1| := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos beta_im_positive, abs_of_pos im_beta_pos]
        _ ≤ A * (A * X) + X + 2 * A ^ 3 * X ^ 2 * A := by
            apply add_le_add (add_le_add ?_ one_le_pow_eighteen)
            · exact mul_le_mul coeff_abs_le_x (hx1.trans hKA) (abs_nonneg _) (by positivity)
            · exact mul_le_mul (hx2.trans hKA) hpX (abs_nonneg _) h_poly_coeff_nonneg
        _ ≤ 4 * A ^ 4 * X ^ 2 := pair_three_eq_not
    exact ⟨by linarith, b_bound, by linarith, by linarith⟩

end abc_analytic_foundation.H.mobius_transform_beta_bounds

namespace abc_analytic_foundation.H

open abc_analytic_foundation.H.mobius_transform_beta_bounds in
theorem matrix_entry_bound_holds : matrix_entry_bound_monomial_span_quadratic_relation := by
  intro n P
  refine ⟨4 * (1 + ((∑ j, (P.e j : ℝ)) + |P.B|) + P.residual_vector⁻¹) ^ 4, ?_⟩
  intro X u g i k hX hu hrel det_bound_divisibility
  have main_hypothesis_chain_two_unconditional := beta_bounds_on_region_R P hu i
  have h_dim_bound := beta_bounds_on_region_R P hu k
  have he0 : ∀ j, (0 : ℝ) ≤ (P.e j : ℝ) * u.im := fun j =>
    mul_nonneg (Nat.cast_nonneg _) (by linarith [hu.2.2])
  obtain ⟨hasFDeriv_re_of_hasDerivAt, hasFDeriv_im_of_hasDerivAt⟩ := matrix_action_real_imag_split hrel
  have hdet' : (g.det : ℝ) = (g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0 := by
    rw [Matrix.det_fin_two]; push_cast; ring
  have hpos : (0 : ℝ) < g.det := by exact_mod_cast hrel.1
  have hK0 : (0 : ℝ) ≤ (∑ j, (P.e j : ℝ)) + |P.B| := (abs_nonneg _).trans main_hypothesis_chain_two_unconditional.1
  have hy : 0 < P.residual_vector := P.residual_pos
  have hs := matrix_coefficients_bounded_by_A4X2 (g 0 0) (g 0 1) (g 1 0) (g 1 1) (P.β u i).re (P.β u i).im
    (P.β u k).re (P.β u k).im ((∑ j, (P.e j : ℝ)) + |P.B|) P.residual_vector X
    (1 + ((∑ j, (P.e j : ℝ)) + |P.B|) + P.residual_vector⁻¹)
    (integer_zero_or_abs_ge_one _) (integer_zero_or_abs_ge_one _) (integer_zero_or_abs_ge_one _) main_hypothesis_chain_two_unconditional.1 h_dim_bound.1 hy
    (by linarith [main_hypothesis_chain_two_unconditional.2, he0 i]) (by linarith [h_dim_bound.2, he0 k]) (by rw [← hdet']; exact hpos)
    (by rw [← hdet']; exact det_bound_divisibility) hX (by have := inv_pos.2 hy; linarith)
    (by have := inv_pos.2 hy; linarith) (by linarith) hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
  intro a b
  fin_cases a <;> fin_cases b
  · exact hs.1
  · exact hs.2.1
  · exact hs.2.2.1
  · exact hs.2.2.2

end abc_analytic_foundation.H
