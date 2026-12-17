module
public import Proofs.prime_growth_bounds

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open Real

theorem density_hypothesis_contradiction {p A d h : ℝ} (hd : 1 ≤ d) (hA : 10 ^ 30 * d ^ 7 ≤ A) (hp : A ^ 600 < p)
    (hh : 0 ≤ h) (hbound : h ≤ 10 ^ 6 * A * d ^ 3 * log p ^ 2)
    (himage : p ≤ 10 ^ 700 * (d + h) ^ 120) : False := by
  obtain ⟨h_det_norm_lower_bound, complexification_tensor_lift, h_l_exists_2, -⟩ := prime_growth_bounds hd hA hp
  have hp0 : 0 < p := lt_trans (by positivity) h_det_norm_lower_bound
  set q : ℝ := p ^ (1 / 1200 : ℝ) with h_def_q
  have zero_character_bounded_denominator : 0 < q := rpow_pos_of_pos hp0 _
  have hqp : q ^ 1200 = p := by
    rw [h_def_q, ← rpow_natCast, ← rpow_mul hp0.le]
    norm_num
  have q_gt_ten_pow : (10 : ℝ) ^ 15 < q := by
    refine lt_of_pow_lt_pow_left₀ 1200 zero_character_bounded_denominator.le ?_
    rw [← pow_mul, hqp]
    exact h_det_norm_lower_bound
  have h_poly_expr : d ^ 3 ≤ d ^ 7 := pow_le_pow_right₀ hd (by norm_num)
  have h_bounded_dep_13 : d ≤ d ^ 7 := le_self_pow₀ hd (by norm_num)
  have h_d_pow_le_a : d ^ 7 ≤ A := by
    have h1 : 1 ≤ d ^ 7 := one_le_pow₀ hd
    nlinarith
  have hA1 : 1 ≤ A := le_trans (one_le_pow₀ hd) h_d_pow_le_a
  have h_a_le_bound : A ^ 2 < q ^ 4 := by
    refine lt_of_pow_lt_pow_left₀ 300 (by positivity) ?_
    calc (A ^ 2) ^ 300 = A ^ 600 := by ring
      _ < p := hp
      _ = q ^ 1200 := hqp.symm
      _ = (q ^ 4) ^ 300 := by ring
  have l_pos : 0 ≤ log p := by linarith
  have h_r_bound_le_qy : 1 ≤ log p ^ 2 := one_le_pow₀ complexification_tensor_lift
  have h_d_le_ypow : d ≤ A ^ 2 * log p ^ 2 := by
    have exp_cancel : A ≤ A ^ 2 := by nlinarith
    have hA2 : A ^ 2 ≤ A ^ 2 * log p ^ 2 := le_mul_of_one_le_right (by positivity) h_r_bound_le_qy
    linarith
  have h_denom_bound_2 : h ≤ 10 ^ 6 * (A ^ 2 * log p ^ 2) := by
    calc h ≤ 10 ^ 6 * A * d ^ 3 * log p ^ 2 := hbound
      _ ≤ 10 ^ 6 * A * A * log p ^ 2 := by gcongr; linarith
      _ = 10 ^ 6 * (A ^ 2 * log p ^ 2) := by ring
  have frobenius_power_eq : A ^ 2 * log p ^ 2 ≤ 1440000 * q ^ 6 := by
    calc A ^ 2 * log p ^ 2 ≤ q ^ 4 * (1200 * q) ^ 2 :=
          mul_le_mul h_a_le_bound.le (pow_le_pow_left₀ l_pos h_l_exists_2 2) (by positivity) (by positivity)
      _ = 1440000 * q ^ 6 := by ring
  have hX : d + h ≤ 10 ^ 13 * q ^ 6 := by
    have h_six_q_pow_pos : 0 ≤ q ^ 6 := by positivity
    nlinarith
  have h_vanishes_2 : q ^ 480 * q ^ 720 ≤ (10 ^ 700 * (10 ^ 13) ^ 120) * q ^ 720 := by
    calc q ^ 480 * q ^ 720 = p := by rw [← pow_add, hqp]
      _ ≤ 10 ^ 700 * (d + h) ^ 120 := himage
      _ ≤ 10 ^ 700 * (10 ^ 13 * q ^ 6) ^ 120 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hX 120) (by positivity)
      _ = (10 ^ 700 * (10 ^ 13) ^ 120) * q ^ 720 := by rw [mul_pow, ← pow_mul q, mul_assoc]
  have h_q_pow_bound_2 : q ^ 480 ≤ 10 ^ 700 * (10 ^ 13) ^ 120 :=
    le_of_mul_le_mul_right h_vanishes_2 (by positivity)
  have ideal_restriction_norm_bound : ((10 : ℝ) ^ 15) ^ 480 < q ^ 480 := pow_lt_pow_left₀ q_gt_ten_pow (by positivity) (by norm_num)
  have hcmp : (10 : ℝ) ^ 700 * (10 ^ 13) ^ 120 ≤ ((10 : ℝ) ^ 15) ^ 480 := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  exact lt_irrefl _ ((h_q_pow_bound_2.trans hcmp).trans_lt ideal_restriction_norm_bound)

end valuation_height_bounds_4.entropy_structure
