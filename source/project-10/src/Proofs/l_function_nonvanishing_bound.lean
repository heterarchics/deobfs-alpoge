module

public import Proofs.tower_exponent_bounds
import Proofs.complex_log_lift_bounds

@[expose] public section

namespace valuation_height_bounds_4

private lemma exp_nat_le_three_pow_valuation_height_bounds_5 (k : ℕ) : Real.exp k ≤ 3 ^ k := by
  rw [← mul_one (k : ℝ), Real.exp_nat_mul]
  have := Real.exp_one_lt_d9
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by norm_num at this ⊢; linarith) k

private lemma bounds_valuation_height_bounds_5 (A n : ℕ) : 0 < inverse_polynomial_bound A n ∧
    inverse_polynomial_bound A n ≤ 1 / 2 ∧
    6 * ((A : ℝ) + 1) * ((n : ℝ) + 1) * inverse_polynomial_bound A n = 1 := by
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpos : 0 < 6 * ((A : ℝ) + 1) * ((n : ℝ) + 1) := by positivity
  refine ⟨by rw [inverse_polynomial_bound]; positivity, ?_, by rw [inverse_polynomial_bound]; field_simp⟩
  rw [inverse_polynomial_bound, div_le_div_iff₀ hpos (by norm_num)]
  nlinarith [mul_nonneg h_poly_coeff_nonneg quadratic_form_real_part_nonnegativity]

private lemma fraction_bound_by_product (A n : ℕ) :
    (1 - inverse_polynomial_bound A n / (4 - inverse_polynomial_bound A n)) /
      (1 - (1 - inverse_polynomial_bound A n / (4 - inverse_polynomial_bound A n))) ≤
      24 * ((A : ℝ) + 1) * ((n : ℝ) + 1) := by
  obtain ⟨hη, eta_le_one_2, h_eta_nonneg_2⟩ := bounds_valuation_height_bounds_5 A n
  generalize inverse_polynomial_bound A n = η at hη eta_le_one_2 h_eta_nonneg_2 ⊢
  have h_eta_pos_2 : 4 - η ≠ 0 := by linarith
  have h_eta_identity : (1 - η / (4 - η)) / (1 - (1 - η / (4 - η))) * η = 4 - 2 * η := by
    rw [sub_sub_cancel]
    field_simp
    ring
  generalize (1 - η / (4 - η)) / (1 - (1 - η / (4 - η))) = k at h_eta_identity ⊢
  nlinarith

private lemma inverse_bound_polynomial (A n : ℕ) :
    (1 / ((n : ℝ) + 1) / 2 * inverse_polynomial_bound A n /
      (16 * (Real.exp 25 * Real.exp 25) * ((A : ℝ) + 1)))⁻¹ ≤
      192 * 3 ^ 50 * ((A : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_exp_le_pow : Real.exp 25 ≤ 3 ^ 25 := by
    have := exp_nat_le_three_pow_valuation_height_bounds_5 25
    rwa [Nat.cast_ofNat] at this
  have scaled_lambda_le_2 : Real.exp 25 * Real.exp 25 ≤ 3 ^ 50 := by
    calc Real.exp 25 * Real.exp 25 ≤ (3 : ℝ) ^ 25 * 3 ^ 25 :=
          mul_le_mul h_exp_le_pow h_exp_le_pow (Real.exp_pos _).le (by positivity)
      _ = 3 ^ 50 := by norm_num
  have heq : (1 / ((n : ℝ) + 1) / 2 * inverse_polynomial_bound A n /
      (16 * (Real.exp 25 * Real.exp 25) * ((A : ℝ) + 1)))⁻¹ =
      192 * (Real.exp 25 * Real.exp 25) * ((A : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
    rw [inverse_polynomial_bound]
    field_simp
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left scaled_lambda_le_2 (by norm_num)) (by positivity)) (by positivity)

private lemma exp_bound_by (A n : ℕ) :
    Real.exp (3 * ((A : ℝ) + 1 + 1 + ((A : ℝ) + 1) ^ 2) + 6 + 3 ^ 25 *
      (192 * 3 ^ 50 * ((A : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) ^
        (24 * ((A : ℝ) + 1) * ((n : ℝ) + 1))) ≤ tower_exponent_bound_valuation_height_bounds_5_3 A n := by
  have hK : 24 * ((A : ℝ) + 1) * ((n : ℝ) + 1) = ((24 * (A + 1) * (n + 1) : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hK, Real.rpow_natCast, tower_exponent_bound_valuation_height_bounds_5_3, Nat.cast_pow, Nat.cast_ofNat]
  convert exp_nat_le_three_pow_valuation_height_bounds_5 (3 * ((A + 1) + 1 + (A + 1) ^ 2) + 6 +
      3 ^ 25 * (192 * 3 ^ 50 * (A + 1) ^ 2 * (n + 1) ^ 2) ^ (24 * (A + 1) * (n + 1))) using 2
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

theorem nonvanishing_with_explicit_bound_result : nonvanishing_with_explicit_bound := by
  intro A n G m hm hG hz h4 hA s hs
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hn : 1 ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  obtain ⟨hη, eta_le_one_2, h_eta_nonneg_2⟩ := bounds_valuation_height_bounds_5 A n
  have eta_bound_delta : 6 * ((A : ℝ) + 1) * inverse_polynomial_bound A n ≤ 1 / ((n : ℝ) + 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h_q_plus_one_bound : (1 : ℝ) ≤ 192 * 3 ^ 50 * ((A : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (by linarith))) (one_le_pow₀ hn)
  have hbound := analytic_bound_near_one (by linarith) hm hη eta_le_one_2 (by positivity)
    (by rw [div_le_one (by linarith)]; exact hn) eta_bound_delta h_q_plus_one_bound (inverse_bound_polynomial A n)
    (fraction_bound_by_product A n) hG hz h4 (fun s h0 h12 => (hA s h0 h12).trans
      (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg s.im]))) hs
  rw [show 1 / ((n : ℝ) + 1) * m = m / ((n : ℝ) + 1) by ring] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right (exp_bound_by A n) (Real.exp_pos _).le)

end valuation_height_bounds_4
