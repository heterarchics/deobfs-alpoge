import Mathlib
import Proofs.bounded_exponentiation_dual
import Proofs.approximability_algebraic_ops
set_option autoImplicit false

namespace bilinear_form_shift_operator

private lemma log_power_linear_bound (n : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    Real.log (2 * M ^ n + 1) ≤ 2 + n * M := by
  have m_pos_x : 0 < M := by linarith
  have house_pow_le_pow_house : (1 : ℝ) ≤ M ^ n := one_le_pow₀ hM
  have h1 : Real.log (2 * M ^ n + 1) ≤ Real.log (3 * M ^ n) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
  have h3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have h4 : Real.log M ≤ M := by
    have := Real.log_le_sub_one_of_pos m_pos_x
    linarith
  have h5 : (n : ℝ) * Real.log M ≤ n * M := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg n)
  linarith

theorem bounded_exponentiation_property_assembly : bounded_exponentiation_property := by
  intro n R₀ hR hκ
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 90 * (2 * 2 ^ n * (n + 1) + 3) + 2 := ⟨_, rfl⟩
  refine ⟨1 + K * n + 3 * n, approximation_growth_bounds.le_one_of_le_enum hR (by rw [hK]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.map_div_2 | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.sub_2 | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.abs_approximability | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_log | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_mul_inv | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_pow_inv | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_div_inv) | exact approximation_growth_bounds.Le.le_of_le_default | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_default), ?_⟩
  clear hκ hR
  intro d η s hη hs
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * 2 ^ n * d * (n + 2 + η) + 3 := ⟨_, rfl⟩
  have hB0 : 0 ≤ 90 * s * B := by rw [hB]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈90 * s * B⌉₊ + 1 := ⟨_, rfl⟩
  have m_eq_ceil : (M : ℝ) = ⌈90 * s * B⌉₊ + 1 := by rw [hM]; push_cast; ring
  have hM1 : (1 : ℝ) ≤ M := by
    rw [m_eq_ceil]; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ⌈90 * s * B⌉₊)]
  have h_bound_90sb : 90 * s * B ≤ M := by
    rw [m_eq_ceil]; linarith [Nat.le_ceil (90 * s * B)]
  have m_upper_bound : (M : ℝ) ≤ 90 * s * B + 2 := by
    rw [m_eq_ceil]; linarith [Nat.ceil_lt_add_one hB0]
  refine ⟨M, by omega, ?_, ?_⟩
  · have nonvanishing_log_representation := log_power_linear_bound n hM1
    have h_constants_bound : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    have e2 : (2 + n * M + η : ℝ) ≤ (n + 2 + η) * M := by
      have : η ≤ η * M := by nlinarith
      nlinarith
    have e1 : 2 * 2 ^ n * (d : ℝ) * (Real.log (2 * (M : ℝ) ^ n + 1) + η)
        ≤ 2 * 2 ^ n * d * ((n + 2 + η) * M) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have phi_preserves_sum_condition : (M : ℝ) * B ≤ M ^ 2 / (90 * s) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have bounded_rational_projection_from_linear_map : 2 * 2 ^ n * (d : ℝ) * ((n + 2 + η) * M) + 2 < M * B := by
      rw [hB]; nlinarith
    linarith
  · obtain ⟨X, hX⟩ : ∃ X : ℝ, X = d + η + s + 2 := ⟨_, rfl⟩
    rw [← hX]
    have hX2 : 2 ≤ X := by rw [hX]; linarith
    have h_log_height_nonneg_4 : 0 ≤ X := by linarith
    have h_x_cubed_le : 8 ≤ X ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hX2 3
      norm_num at this
      linarith
    have h_x_sq_ge_four : 4 ≤ X ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) hX2 2
      norm_num at this
      linarith
    have a1 : (n : ℝ) + 2 + η ≤ (n + 1) * X := by nlinarith
    have a2 : (d : ℝ) * (n + 2 + η) ≤ X * ((n + 1) * X) :=
      mul_le_mul (by rw [hX]; linarith) a1 (by positivity) h_log_height_nonneg_4
    have hBX : B ≤ (2 * 2 ^ n * (n + 1) + 3) * X ^ 2 := by
      have : 2 * 2 ^ n * ((d : ℝ) * (n + 2 + η)) ≤ 2 * 2 ^ n * (X * ((n + 1) * X)) :=
        mul_le_mul_of_nonneg_left a2 (by positivity)
      rw [hB]; nlinarith
    have hsB : s * B ≤ X * ((2 * 2 ^ n * (n + 1) + 3) * X ^ 2) :=
      mul_le_mul (by rw [hX]; linarith) hBX (by rw [hB]; positivity) h_log_height_nonneg_4
    have subalgebra_from_hypotheses_2 : (M : ℝ) ≤ K * X ^ 3 := by
      rw [hK]; push_cast; nlinarith
    have hKX : (K : ℝ) ≤ X ^ K := by
      have h1 : (K : ℝ) ≤ 2 ^ K := by exact_mod_cast (Nat.lt_two_pow_self).le
      exact h1.trans (pow_le_pow_left₀ (by norm_num) hX2 K)
    have h_power_ineq_3 : (M : ℝ) ^ n ≤ (X ^ K) ^ n * (X ^ 3) ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (subalgebra_from_hypotheses_2.trans
        (mul_le_mul_of_nonneg_right hKX (by positivity))) n
    rw [pow_add, pow_add, pow_one, pow_mul, pow_mul]
    have : 0 ≤ (M : ℝ) ^ n := by positivity
    nlinarith

end bilinear_form_shift_operator

