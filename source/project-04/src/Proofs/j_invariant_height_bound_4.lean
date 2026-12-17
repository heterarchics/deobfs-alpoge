module
public import Proofs.prime_growth_bounds

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open Real

theorem height_bound_inequality_j_invariant_torsion {p A d h P R D : ℝ} (hd : 1 ≤ d) (hA : 10 ^ 30 * d ^ 7 ≤ A)
    (hp : A ^ 600 < p) (hh : 0 ≤ h) (h_log_height_sum : h + 1 ≤ 3600 * (1 + A * (1 + D)) * log p)
    (hdisc : D ≤ d * R + d ^ 2 * log d)
    (h_diff_det_hyp : R ≤ log (6 * p) + d * P + 2 * d ^ 2 * log p +
      10 ^ 33 * d ^ 6 * (h + log p ^ 3) / p ^ (1 / 4 : ℝ))
    (degree_bound_eq_3 : P ≤ 2 / (p + 1) * h + 80) : h ≤ 10 ^ 6 * A * d ^ 3 * log p ^ 2 := by
  obtain ⟨h_prime_growth, complexification_tensor_lift, -, hq⟩ := prime_growth_bounds hd hA hp
  have hp1 : 1 ≤ p := le_of_lt (lt_of_le_of_lt (one_le_pow₀ (by norm_num)) h_prime_growth)
  clear h_prime_growth hp
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp1
  have moller_character_formula : 0 ≤ d := by linarith
  have h_bounded_dep_13 : 1 ≤ d ^ 7 := one_le_pow₀ hd
  have hA1 : 1 ≤ A := by nlinarith
  have h_poly_coeff_nonneg : 0 ≤ A := by linarith
  have zero_character_bounded_denominator : 0 < p ^ (1 / 4 : ℝ) := rpow_pos_of_pos hp0 _
  have hqp : p ^ (1 / 4 : ℝ) ≤ p + 1 := by
    have := rpow_le_rpow_of_exponent_le hp1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rw [rpow_one] at this
    linarith
  have h_log_bound_20 : log (6 * p) ≤ 5 + log p := by
    rw [log_mul (by norm_num) hp0.ne']
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
    linarith
  have h_log_nonneg_11 : log d ≤ d := by
    have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < d)
    linarith
  generalize log p = L at *
  generalize p ^ (1 / 4 : ℝ) = q at *
  have l_pos : 0 ≤ L := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = h / q := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = L ^ 3 / q := ⟨_, rfl⟩
  have h_log_height_nonneg_3 : 0 ≤ X := hX ▸ div_nonneg hh zero_character_bounded_denominator.le
  have hK0 : 10 ^ 70 * (A * d ^ 7 * L ^ 4) ≤ q := by
    have := mul_le_mul_of_nonneg_right hA (by positivity : (0 : ℝ) ≤ A * L ^ 4)
    nlinarith
  have hK1 : 10 ^ 70 * (A * L * d ^ 7) ≤ q := by
    have analytic_coord_subalg : L ≤ L ^ 4 := le_self_pow₀ complexification_tensor_lift (by norm_num)
    have := mul_le_mul_of_nonneg_left analytic_coord_subalg (by positivity : (0 : ℝ) ≤ 10 ^ 70 * (A * d ^ 7))
    nlinarith
  have subalgebra_from_hypotheses : 10 ^ 70 * (A * L * d ^ 7 * X) ≤ h := by
    rw [hX, show 10 ^ 70 * (A * L * d ^ 7 * (h / q)) = 10 ^ 70 * (A * L * d ^ 7) * h / q by ring,
      div_le_iff₀ zero_character_bounded_denominator]
    nlinarith [mul_le_mul_of_nonneg_right hK1 hh]
  have h_defect_bound : 10 ^ 70 * (A * L * d ^ 7 * Y) ≤ 1 := by
    rw [hY, show 10 ^ 70 * (A * L * d ^ 7 * (L ^ 3 / q)) = 10 ^ 70 * (A * d ^ 7 * L ^ 4) / q by ring,
      div_le_one zero_character_bounded_denominator]
    exact hK0
  have hpx : 2 / (p + 1) * h ≤ 2 * X := by
    have h2 : 2 / (p + 1) ≤ 2 / q := div_le_div_of_nonneg_left (by norm_num) zero_character_bounded_denominator hqp
    have := mul_le_mul_of_nonneg_right h2 hh
    rw [hX]
    linarith [show 2 / q * h = 2 * (h / q) by ring]
  have hE : 10 ^ 33 * d ^ 6 * (h + L ^ 3) / q = 10 ^ 33 * d ^ 6 * X + 10 ^ 33 * d ^ 6 * Y := by
    rw [hX, hY]; ring
  rw [hE] at h_diff_det_hyp
  have hRb : R ≤ (5 + L) + d * (2 * X + 80) + 2 * d ^ 2 * L + 10 ^ 33 * d ^ 6 * X +
      10 ^ 33 * d ^ 6 * Y := by
    have := mul_le_mul_of_nonneg_left (degree_bound_eq_3.trans (by linarith : 2 / (p + 1) * h + 80 ≤ 2 * X + 80)) moller_character_formula
    linarith
  have h_param_power_bound : D ≤ 89 * (d ^ 3 * L) + (2 + 10 ^ 33) * (d ^ 7 * X) + 10 ^ 33 * (d ^ 7 * Y) := by
    have hdR := mul_le_mul_of_nonneg_left hRb moller_character_formula
    have hdl := mul_le_mul_of_nonneg_left h_log_nonneg_11 (by positivity : (0 : ℝ) ≤ d ^ 2)
    have h1 : d ≤ d ^ 3 := le_self_pow₀ hd (by norm_num)
    have h2 : d ^ 2 ≤ d ^ 3 := pow_le_pow_right₀ hd (by norm_num)
    have h3 : d ^ 3 ≤ d ^ 3 * L := le_mul_of_one_le_right (by positivity) complexification_tensor_lift
    have h4 : d * L ≤ d ^ 3 * L := mul_le_mul_of_nonneg_right h1 l_pos
    have h5 : d ^ 2 * X ≤ d ^ 7 * X := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd (by norm_num)) h_log_height_nonneg_3
    nlinarith
  have hI : 1 + A * (1 + D) ≤ 1 + A * (1 + (89 * (d ^ 3 * L) + (2 + 10 ^ 33) * (d ^ 7 * X) +
      10 ^ 33 * (d ^ 7 * Y))) := by
    have := mul_le_mul_of_nonneg_left h_param_power_bound h_poly_coeff_nonneg
    linarith
  have left_kernel_of_one_minus_eps := mul_le_mul_of_nonneg_right hI l_pos
  have g1 : 1 ≤ d ^ 3 * L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) complexification_tensor_lift
  have g2 : A * L ≤ A * L * (d ^ 3 * L) := le_mul_of_one_le_right (by positivity) g1
  have eta2_over_eta3_cubed : L ≤ A * L := le_mul_of_one_le_left l_pos hA1
  have analytic_zeta_polynomial_dependence_result : 0 ≤ A * d ^ 3 * L ^ 2 := by positivity
  nlinarith

end valuation_height_bounds_4.entropy_structure
