module
public import Proofs.torsion_isogeny_threshold
public import Proofs.log_power_eighth_root_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module

theorem prime_gap_bound {c γ d : ℕ} (hd : 1 ≤ d) {κ a t : ℝ} (hκ₁ : 1 ≤ κ)
    (hκ : κ < 6 / 5) (ha : 0 ≤ a) (ht : 0 ≤ t) {p : ℕ} (hp : torsion_bound_threshold c γ d κ a < p)
    (hH : t + 1 ≤ 200 * (1 + a) * log p / (1 - 5 * κ / 6)) : (c : ℝ) * (d + t) ^ γ < p := by
  unfold torsion_bound_threshold at hp
  have h_cc_nonzero : 0 < 1 - 5 * κ / 6 := by linarith
  set η : ℝ := 1 - 5 * κ / 6 with hη
  set Y : ℝ := (1 + a) / η with hY
  have h_r_bound_le_qy : 1 ≤ Y := by
    rw [hY, le_div_iff₀ h_cc_nonzero]
    linarith
  have moller_column_decomposition : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h_diag_bound : (0 : ℝ) ≤ γ := Nat.cast_nonneg γ
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  set B : ℝ := d * (γ + 1) * (1 + a) / η with hB
  have h_sl3_instance : B = d * (γ + 1) * Y := by rw [hB, hY]; ring
  have hB1 : 1 ≤ B := by
    rw [h_sl3_instance]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le moller_column_decomposition (by linarith)) h_r_bound_le_qy
  set Z : ℝ := 10 ^ 50 * (c + 1) * B ^ 2 with morphism_evaluation_at_points
  have hp' : Z ^ (8 * (γ + 1)) < p := hp
  clear_value η Y B Z
  have h_lin_form_bound : B ≤ (c + 1) * B ^ 2 := by
    nlinarith [mul_nonneg hc0 (sq_nonneg B), mul_nonneg (by linarith : (0 : ℝ) ≤ B)
      (by linarith : (0 : ℝ) ≤ B - 1)]
  have h_support_subset_9 : 10 ^ 50 * B ≤ Z := by
    rw [morphism_evaluation_at_points, mul_assoc]
    exact mul_le_mul_of_nonneg_left h_lin_form_bound (by norm_num)
  have jac_det_field : 1 ≤ Z := by nlinarith
  have h_intro_25 : (c : ℝ) ≤ Z := by
    have h1 : 1 ≤ 10 ^ 50 * B ^ 2 := by nlinarith
    calc (c : ℝ) ≤ (c + 1) * 1 := by linarith
      _ ≤ (c + 1) * (10 ^ 50 * B ^ 2) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = Z := by rw [morphism_evaluation_at_points]; ring
  have h_div_2 : Z ≤ Z ^ (8 * (γ + 1)) := le_self_pow₀ jac_det_field (by omega)
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hL : 1 ≤ log p := by
    rw [Real.le_log_iff_exp_le hp0]
    have h3 : (3 : ℝ) ≤ 10 ^ 50 * B := by nlinarith
    linarith [Real.exp_one_lt_d9]
  set q : ℝ := (p : ℝ) ^ (1 / 8 : ℝ) with hq
  have integral_valued_implies_bounded_denominator : 1 ≤ q := Real.one_le_rpow hp1 (by norm_num)
  have zero_character_bounded_denominator : 0 < q := by linarith
  have h_pow_ineq_2 : q ^ 8 = p := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    norm_num
  clear_value q
  have h_quadratic_eq : Z ^ (γ + 1) < q := by
    refine lt_of_pow_lt_pow_left₀ 8 zero_character_bounded_denominator.le ?_
    rw [h_pow_ineq_2, ← pow_mul, mul_comm]
    exact hp'
  have nonvanishing_log_representation := log_power_bound_by_eighth_root hp1 γ
  rw [← hq] at nonvanishing_log_representation
  set L : ℝ := log p with hessian_def
  clear_value L
  have ht' : t ≤ 200 * Y * L := by
    have h : 200 * (1 + a) * L / η = 200 * Y * L := by rw [hY]; ring
    linarith
  have aeval_rename_eq : 1 ≤ Y * L := one_le_mul_of_one_le_of_one_le h_r_bound_le_qy hL
  have hdt : (d : ℝ) + t ≤ 201 * d * Y * L := by
    have h1 : (d : ℝ) ≤ d * (Y * L) := le_mul_of_one_le_right (by linarith) aeval_rename_eq
    have h2 : Y * L ≤ d * (Y * L) := le_mul_of_one_le_left (by linarith) moller_column_decomposition
    nlinarith
  have omega1_relation : 0 ≤ 201 * d * Y := by positivity
  have house_pow_le_pow_house : ((d : ℝ) + t) ^ γ ≤ (201 * d * Y) ^ γ * L ^ γ := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hdt γ
  have h_m_le_z_2 : 201 * d * Y * (8 * γ) ≤ Z := by
    have h : 201 * d * Y * (8 * γ) ≤ 1608 * B := by
      rw [h_sl3_instance]
      have h_d_le_ypow : 0 ≤ (d : ℝ) * Y := by positivity
      nlinarith
    have h' : 1608 * B ≤ 10 ^ 50 * B := by nlinarith
    linarith
  have h_power_inequality_2 : (201 * d * Y) ^ γ * (8 * γ) ^ γ ≤ Z ^ γ := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h_m_le_z_2 γ
  have hdt' : ((d : ℝ) + t) ^ γ ≤ Z ^ γ * q := by
    calc ((d : ℝ) + t) ^ γ ≤ (201 * d * Y) ^ γ * L ^ γ := house_pow_le_pow_house
      _ ≤ (201 * d * Y) ^ γ * ((8 * γ) ^ γ * q) :=
          mul_le_mul_of_nonneg_left nonvanishing_log_representation (pow_nonneg omega1_relation _)
      _ = (201 * d * Y) ^ γ * (8 * γ) ^ γ * q := by ring
      _ ≤ Z ^ γ * q := mul_le_mul_of_nonneg_right h_power_inequality_2 zero_character_bounded_denominator.le
  have h_eq_q : q * q ≤ (p : ℝ) := by
    rw [← h_pow_ineq_2, ← pow_two]
    exact pow_le_pow_right₀ integral_valued_implies_bounded_denominator (by norm_num)
  calc (c : ℝ) * (d + t) ^ γ ≤ c * (Z ^ γ * q) := mul_le_mul_of_nonneg_left hdt' hc0
    _ ≤ Z * (Z ^ γ * q) := mul_le_mul_of_nonneg_right h_intro_25 (by positivity)
    _ = Z ^ (γ + 1) * q := by ring
    _ < q * q := mul_lt_mul_of_pos_right h_quadratic_eq zero_character_bounded_denominator
    _ ≤ p := h_eq_q

end valuation_height_bounds_4
