module
public import Proofs.log_power_eighth_root_bound

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module

theorem log_power_bound_valuation_height_bounds_5 {d : ℕ} (hd : 1 ≤ d) {X : ℝ} (hX : 10 ^ 50 * d ≤ X) {p : ℕ}
    (hp : X ^ (640 * d) < p) : X ^ (65 * d) * log p ^ (8 * d + 3) < (p : ℝ) ^ (1 / 4 : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hX1 : 1 ≤ X := by
    have scaled_lambda_le_2 : (1 : ℝ) ≤ 10 ^ 50 := by norm_num
    nlinarith
  have h_log_height_nonneg_3 : 0 ≤ X := by linarith
  have h_pow_bound_10 : 1 ≤ X ^ (640 * d) := one_le_pow₀ hX1
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hp0 : (0 : ℝ) ≤ p := by linarith
  set q : ℝ := (p : ℝ) ^ (1 / 8 : ℝ) with hq
  have zero_character_bounded_denominator : 0 < q := Real.rpow_pos_of_pos (by linarith) _
  have h_pow_ineq_3 : q ^ 8 = p := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hp0]
    norm_num
  have bounded_height_bound : X ^ (80 * d) < q := by
    refine lt_of_pow_lt_pow_left₀ 8 zero_character_bounded_denominator.le ?_
    rw [h_pow_ineq_3, ← pow_mul]
    have h : 80 * d * 8 = 640 * d := by ring
    rw [h]
    exact hp
  have nonvanishing_log_representation := log_power_bound_by_eighth_root hp1 (8 * d + 3)
  rw [← hq] at nonvanishing_log_representation
  have hc : (8 * ((8 * d + 3 : ℕ) : ℝ)) ≤ X := by
    push_cast
    have scaled_lambda_le_2 : (88 : ℝ) ≤ 10 ^ 50 := by norm_num
    nlinarith
  have hc0 : (0 : ℝ) ≤ 8 * ((8 * d + 3 : ℕ) : ℝ) := by positivity
  have c_le_x : (8 * ((8 * d + 3 : ℕ) : ℝ)) ^ (8 * d + 3) ≤ X ^ (11 * d) :=
    (pow_le_pow_left₀ hc0 hc _).trans (pow_le_pow_right₀ hX1 (by omega))
  have imaginary_part_lower : log p ^ (8 * d + 3) ≤ X ^ (11 * d) * q :=
    nonvanishing_log_representation.trans (mul_le_mul_of_nonneg_right c_le_x zero_character_bounded_denominator.le)
  have pow_k_eq_16 : X ^ (65 * d) * X ^ (11 * d) ≤ X ^ (80 * d) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hX1 (by omega)
  have hq4 : (p : ℝ) ^ (1 / 4 : ℝ) = q * q := by
    rw [hq, ← Real.rpow_add (by linarith)]
    norm_num
  rw [hq4]
  calc X ^ (65 * d) * log p ^ (8 * d + 3) ≤ X ^ (65 * d) * (X ^ (11 * d) * q) :=
        mul_le_mul_of_nonneg_left imaginary_part_lower (pow_nonneg h_log_height_nonneg_3 _)
    _ = X ^ (65 * d) * X ^ (11 * d) * q := by ring
    _ ≤ X ^ (80 * d) * q := mul_le_mul_of_nonneg_right pow_k_eq_16 zero_character_bounded_denominator.le
    _ < q * q := mul_lt_mul_of_pos_right bounded_height_bound zero_character_bounded_denominator

end valuation_height_bounds_3
