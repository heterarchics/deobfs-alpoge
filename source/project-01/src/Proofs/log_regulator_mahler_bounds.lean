import Proofs.diophantine_height_bounds

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.diophantine_approximation_main_2
open NumberField Module
open bounded_height_framework_2.E.diophantine_approximation_main_2 (scaled_k_pow8 four_times_k decay_rate_formula)

namespace log_regulator_mahler_bounds

theorem log_le_linear_bound_log_regulator_mahler_bounds (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    Real.log y ≤ Real.log c + y / c - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hc)
  rw [Real.log_div hy.ne' hc.ne'] at h
  linarith

theorem a_log_X_bound (a X : ℝ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) : a * Real.log X ≤ X - 2 * a := by
  have ha0 : 0 < a := by linarith
  have h_log_height_nonneg_4 : 0 < X := by nlinarith
  have h1 := log_le_linear_bound_log_regulator_mahler_bounds X (2 * a) h_log_height_nonneg_4 (by linarith)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 2 * a by linarith)
  have h3 : a * (X / (2 * a)) = X / 2 := by field_simp
  calc a * Real.log X ≤ a * (Real.log (2 * a) + X / (2 * a) - 1) :=
        mul_le_mul_of_nonneg_left h1 ha0.le
    _ = a * Real.log (2 * a) + X / 2 - a := by rw [mul_sub, mul_add, h3, mul_one]
    _ ≤ a * (2 * a - 1) + X / 2 - a := by nlinarith [mul_le_mul_of_nonneg_left h2 ha0.le]
    _ ≤ X - 2 * a := by nlinarith

theorem a_log_prime_bound (a X : ℝ) (q : ℕ) (ha : 1 ≤ a) (hX : 4 * a ^ 2 ≤ X) (hq : q.Prime)
    (hqX : (q : ℝ) ≤ 2 * X ^ 10) : a / 10 * Real.log q ≤ X := by
  have h_log_height_nonneg_4 : 0 < X := by nlinarith
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hl : Real.log q ≤ Real.log 2 + 10 * Real.log X := by
    calc Real.log q ≤ Real.log (2 * X ^ 10) := Real.log_le_log zero_character_bounded_denominator hqX
      _ = Real.log 2 + 10 * Real.log X := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hm := a_log_X_bound a X ha hX
  calc a / 10 * Real.log q ≤ a / 10 * (1 + 10 * Real.log X) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith
    _ = a / 10 + a * Real.log X := by ring
    _ ≤ X := by linarith

theorem log_three_plus_mahler_bound (F : Type) [Field F] [NumberField F] (h0 : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F) :
    Real.log (3 + aux_diameter_fn F) ≤ 4 * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have he : 1 ≤ Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := Real.one_le_exp h0
  have hde : 1 ≤ (finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) he
  have hpos : 0 < (finrank ℚ F : ℝ) := by linarith
  have hle : 3 + aux_diameter_fn F ≤ 5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := by
    unfold aux_diameter_fn
    nlinarith
  have h5 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
    linarith
  have nonvanishing_log_representation : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  calc Real.log (3 + aux_diameter_fn F)
        ≤ Real.log (5 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)) :=
        Real.log_le_log (by unfold aux_diameter_fn; positivity) hle
    _ = Real.log 5 + 2 * Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
          Real.log_pow, Real.log_exp]
        push_cast
        ring
    _ ≤ 4 * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) := by linarith

end log_regulator_mahler_bounds

open log_regulator_mahler_bounds in
theorem prime_bound_log_inequalities : prime_and_log_bounds := by
  intro hT F _ _ k Q' q J hk left_kernel_of_one_minus_eps hq h_extra_60
  obtain ⟨l_pos, -, hB, hBc, -⟩ := hT F
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have truncated_lemma : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ from_membership
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  set a : ℝ := 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) with ha
  have h_sq_eq : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) = a ^ 2 := by rw [ha]; push_cast; ring
  have imaginary_part_inequality : 10 ^ 4 * (Q' + 1) ≤ a := by rw [ha]; nlinarith
  have a_sq_le_j : a ^ 2 ≤ J := h_sq_eq ▸ (hB _).trans left_kernel_of_one_minus_eps
  have j_squared_eq_neg_one : 0 < J := by nlinarith
  have aeval_homogeneous_scalar_mul_polynomial_kernel_quotient : ((four_times_k k : ℕ) : ℝ) = 4 * k := by simp [four_times_k]
  have scaled_k_pow8_eq : ((scaled_k_pow8 k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [scaled_k_pow8]
  have four_k_eq : (four_times_k k : ℝ) * J = 4 * k * J := by rw [aeval_homogeneous_scalar_mul_polynomial_kernel_quotient]
  have term_zjxdia : J ≤ (four_times_k k : ℝ) * J := by rw [four_k_eq]; nlinarith
  have four_a_sq_bound : 4 * a ^ 2 ≤ (four_times_k k : ℝ) * J := by rw [four_k_eq]; nlinarith
  have integral_valued_implies_bounded_denominator : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have log_bound := a_log_prime_bound a ((four_times_k k : ℝ) * J) q (by nlinarith) four_a_sq_bound hq h_extra_60
  have scaled_k_pow8_eq_2 : (scaled_k_pow8 k : ℝ) * (Q' + 1) = a / 10 := by rw [scaled_k_pow8_eq, ha]; ring
  refine ⟨j_squared_eq_neg_one, integral_valued_implies_bounded_denominator, by rw [scaled_k_pow8_eq_2]; exact log_bound, ?_, ?_, ?_⟩
  · have h1 : 1000 * (k : ℝ) ^ 8 * Real.log q ≤ 4 * k * J := by
      have hle : 1000 * (k : ℝ) ^ 8 ≤ a / 10 := by rw [ha]; nlinarith
      calc 1000 * (k : ℝ) ^ 8 * Real.log q ≤ a / 10 * Real.log q :=
            mul_le_mul_of_nonneg_right hle integral_valued_implies_bounded_denominator.le
        _ ≤ (four_times_k k : ℝ) * J := log_bound
        _ = 4 * k * J := four_k_eq
    have h2 : 4 * (k : ℝ) * J ≤ 25 * (k : ℝ) ^ 2 * J := by nlinarith
    have h3 : 40 * (k : ℝ) ^ 6 * Real.log q ≤ J := by
      have hpos : 0 < 25 * (k : ℝ) ^ 2 := by positivity
      by_contra hc
      rw [not_le] at hc
      have := mul_lt_mul_of_pos_left hc hpos
      nlinarith
    rw [decay_rate_formula, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  · have hle : (Q' : ℝ) ≤ a / 10 := by rw [ha]; nlinarith
    calc (Q' : ℝ) * Real.log q ≤ a / 10 * Real.log q := mul_le_mul_of_nonneg_right hle integral_valued_implies_bounded_denominator.le
      _ ≤ (four_times_k k : ℝ) * J := log_bound
  · have hr := log_three_plus_mahler_bound F l_pos
    have hc := hBc ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) 1 (Nat.one_le_iff_ne_zero.mpr (by positivity))
    rw [h_sq_eq, pow_one] at hc
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have nonvanishing_log_representation : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
    have H_product_rule : 1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F ≤
        (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) := by nlinarith
    have h_four_q_le_a_sq : 4 * (Q' : ℝ) ≤ a ^ 2 := by nlinarith
    have hS : 0 ≤ 1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F := by linarith
    calc (Q' : ℝ) * Real.log (3 + aux_diameter_fn F)
          ≤ Q' * (4 * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F)) :=
          mul_le_mul_of_nonneg_left hr h_log_height_nonneg_2
      _ = 4 * Q' * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) := by ring
      _ ≤ a ^ 2 * (1 + Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F) :=
          mul_le_mul h_four_q_le_a_sq H_product_rule hS (by positivity)
      _ ≤ auxiliary_bound_gaussian_theta_transformations ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F := hc
      _ ≤ J := left_kernel_of_one_minus_eps
      _ ≤ (four_times_k k : ℝ) * J := term_zjxdia

end bounded_height_framework_2.algebraic_number_theory_minkowski.diophantine_approximation_main_2
