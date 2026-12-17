module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension.analytic_inequality_bounds

theorem log_square_bound (W x : ℝ) (hW : 1 ≤ W) (hx : 1 ≤ x) :
    (1 + Real.log x) ^ 2 ≤ 25 * W ^ 2 * x ^ (1 / (2 * W)) := by
  have h_w_nonneg_2 : 0 < W := by linarith
  have hε : 0 < 1 / (4 * W) := by positivity
  have nonvanishing_log_representation := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ x) hε
  have hy1 : 1 ≤ x ^ (1 / (4 * W)) := Real.one_le_rpow hx hε.le
  have log_height_division_bound : x ^ (1 / (4 * W)) / (1 / (4 * W)) = 4 * W * x ^ (1 / (4 * W)) := by
    field_simp
  rw [log_height_division_bound] at nonvanishing_log_representation
  have h_last_bound_3 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : 1 + Real.log x ≤ 5 * W * x ^ (1 / (4 * W)) := by nlinarith
  have h2 : (1 + Real.log x) ^ 2 ≤ (5 * W * x ^ (1 / (4 * W))) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  have h3 : (x ^ (1 / (4 * W))) ^ 2 = x ^ (1 / (2 * W)) := by
    rw [← Real.rpow_mul_natCast (by linarith : (0 : ℝ) ≤ x)]
    congr 1
    field_simp
    norm_num
  calc (1 + Real.log x) ^ 2 ≤ (5 * W * x ^ (1 / (4 * W))) ^ 2 := h2
    _ = 25 * W ^ 2 * (x ^ (1 / (4 * W))) ^ 2 := by ring
    _ = 25 * W ^ 2 * x ^ (1 / (2 * W)) := by rw [h3]

theorem exp_growth_bound_analytic_inequality_bounds (W a : ℝ) (k : ℕ) (hW : 1 ≤ W) (ha : 1 ≤ a) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ E : ℝ, 2 ≤ E → ∃ K : ℕ,
      W * (a * Real.exp E ^ k * (1 + Real.log ((K : ℝ) + 1)) ^ 2) ^ W ≤ K ∧
        a * Real.exp E ^ k * ((K : ℝ) + 1) ≤ Real.exp (E ^ c * c) := by
  have h_w_nonneg_2 : 0 < W := by linarith
  have h_2l_le_w : 0 ≤ Real.log W := Real.log_nonneg hW
  have hla : 0 ≤ Real.log a := Real.log_nonneg ha
  have h_norm_bound_22 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have h_log25_nonneg : 0 ≤ Real.log 25 := Real.log_nonneg (by norm_num)
  set A : ℝ := Real.log a + Real.log 5 + 2 * Real.log W + 2 * W * (Real.log 25 + 2 * Real.log W + Real.log a)
    with hA
  set B : ℝ := (k : ℝ) + 2 * W * k with hB
  have h_poly_coeff_nonneg : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  refine ⟨A + B + 1, by linarith, fun E hE => ?_⟩
  set Q : ℝ := a * Real.exp E ^ k with hQ
  have h_q_plus_one_bound : 1 ≤ Q := one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ (Real.one_le_exp (by linarith)))
  have h_log_height_nonneg_2 : 0 < Q := by linarith
  set M : ℝ := W * (25 * W ^ 2 * Q) ^ W with hM
  have hb1 : 1 ≤ 25 * W ^ 2 * Q := by nlinarith
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le hW (Real.one_le_rpow hb1 h_w_nonneg_2.le)
  clear_value M
  clear_value Q
  refine ⟨⌈2 * M ^ 2⌉₊ + 1, ?_, ?_⟩
  · push_cast
    set K : ℝ := (⌈2 * M ^ 2⌉₊ : ℝ) + 1 with hK
    have k_log_pos : 2 * M ^ 2 + 1 ≤ K := by have := Nat.le_ceil (2 * M ^ 2); linarith
    have hK1 : 1 ≤ K + 1 := by nlinarith
    have hsq := log_square_bound W (K + 1) hW hK1
    have h_last_bound_3 : 0 ≤ (1 + Real.log (K + 1)) ^ 2 := sq_nonneg _
    have h3 : Q * (1 + Real.log (K + 1)) ^ 2 ≤ 25 * W ^ 2 * Q * (K + 1) ^ (1 / (2 * W)) := by
      have := mul_le_mul_of_nonneg_left hsq h_log_height_nonneg_2.le
      linarith
    have h4 : (Q * (1 + Real.log (K + 1)) ^ 2) ^ W ≤ (25 * W ^ 2 * Q * (K + 1) ^ (1 / (2 * W))) ^ W :=
      Real.rpow_le_rpow (by positivity) h3 h_w_nonneg_2.le
    have h5 : (25 * W ^ 2 * Q * (K + 1) ^ (1 / (2 * W))) ^ W =
        (25 * W ^ 2 * Q) ^ W * Real.sqrt (K + 1) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by linarith),
        Real.sqrt_eq_rpow]
      congr 2
      field_simp
    have ht := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ K + 1)
    have height_of_finite_family_nonneg := Real.sqrt_nonneg (K + 1)
    have reduction_coordinate_height_dichotomy : M * Real.sqrt (K + 1) ≤ K := by
      by_contra hc
      push Not at hc
      have omega1_relation : 0 ≤ M := by linarith
      have : K ^ 2 < (M * Real.sqrt (K + 1)) ^ 2 := by
        have hK0 : 0 ≤ K := by linarith
        nlinarith
      rw [mul_pow, ht] at this
      nlinarith
    calc W * (Q * (1 + Real.log (K + 1)) ^ 2) ^ W
        ≤ W * ((25 * W ^ 2 * Q) ^ W * Real.sqrt (K + 1)) := by
          rw [← h5]
          exact mul_le_mul_of_nonneg_left h4 h_w_nonneg_2.le
      _ = M * Real.sqrt (K + 1) := by rw [hM]; ring
      _ ≤ K := reduction_coordinate_height_dichotomy
  · push_cast
    have hKu : (⌈2 * M ^ 2⌉₊ : ℝ) < 2 * M ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h_analytic_at_4 : (⌈2 * M ^ 2⌉₊ : ℝ) + 1 + 1 ≤ 5 * M ^ 2 := by nlinarith
    have h_log_eq : Real.log Q = Real.log a + k * E := by
      rw [hQ, Real.log_mul (by linarith) (by positivity), Real.log_pow, Real.log_exp]
    have h_log_nonneg_16 : Real.log M = Real.log W + W * (Real.log 25 + 2 * Real.log W + Real.log Q) := by
      rw [hM, Real.log_mul h_w_nonneg_2.ne' (by positivity), Real.log_rpow (by positivity),
        Real.log_mul (by positivity) h_log_height_nonneg_2.ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast
      ring
    have nonvanishing_log_representation : Real.log (Q * (5 * M ^ 2)) = A + B * E := by
      rw [Real.log_mul h_log_height_nonneg_2.ne' (by positivity), Real.log_mul (by norm_num : (5 : ℝ) ≠ 0) (by positivity),
        Real.log_pow, h_log_nonneg_16, h_log_eq, hA, hB]
      push_cast
      ring
    have h_special_derivation : E ≤ E ^ (A + B + 1) := by
      calc E = E ^ (1 : ℝ) := (Real.rpow_one E).symm
        _ ≤ E ^ (A + B + 1) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc Q * ((⌈2 * M ^ 2⌉₊ : ℝ) + 1 + 1) ≤ Q * (5 * M ^ 2) := mul_le_mul_of_nonneg_left h_analytic_at_4 h_log_height_nonneg_2.le
      _ = Real.exp (A + B * E) := by rw [← nonvanishing_log_representation, Real.exp_log (by positivity)]
      _ ≤ Real.exp (E ^ (A + B + 1) * (A + B + 1)) := by
          apply Real.exp_le_exp.2
          have fourier_parity : (1 : ℝ) ≤ E := by linarith
          nlinarith

end spectral_character_approximation.matroid_extension.analytic_inequality_bounds

end
