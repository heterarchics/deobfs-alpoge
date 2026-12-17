module
public import Proofs.abc_quality_growth_bound

@[expose] public section

namespace valuation_height_bounds_4.abc_discriminant_gcd

private theorem z_pow_neg_one_sixth_bound {Z : ℝ} (morphism_evaluation_at_points : 0 < Z) (hZ' : Z ≤ 6912) :
    1 / 5 ≤ Z ^ (-(1 : ℝ) / 6) := by
  have h : Z ^ ((1 : ℝ) / 6) ≤ 5 :=
    calc Z ^ ((1 : ℝ) / 6) ≤ ((5 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) :=
          Real.rpow_le_rpow morphism_evaluation_at_points.le (by norm_num; linarith) (by norm_num)
      _ = 5 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [neg_div, Real.rpow_neg morphism_evaluation_at_points.le, one_div]
  exact inv_anti₀ (Real.rpow_pos_of_pos morphism_evaluation_at_points _) h

private theorem zero_left_abc_discriminant_gcd (B : ℤ) : max_numerator_denominator 0 B = 1 := by
  simp [max_numerator_denominator, scaled_resultant_ratio]

private theorem zero_right_abc_discriminant_gcd {A : ℤ} (hA : A ≠ 0) : max_numerator_denominator A 0 = 1728 := by
  have h : scaled_resultant_ratio A 0 = 1728 := by
    rw [scaled_resultant_ratio, elliptic_curve_discriminant]
    push_cast
    field_simp
    ring
  rw [max_numerator_denominator, h]
  rfl

theorem secondary_theorem_combined_conditions : combined_conditions_implies_final_property := by
  intro C₁ C₂ h_intro_42 intro_3 left_kernel_of_one_minus_eps n X Z hX morphism_evaluation_at_points S hS
  have norm_sum_pos : 0 < Z := by linarith
  have hXZ : 0 ≤ X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6) := by positivity
  simp only [sum_of_two_params]
  push_cast
  rcases le_or_gt Z 6912 with h_coeff_bounded_3 | z_l_product_formula
  · have hcard := intro_3 n X hX S fun q hq => ⟨(hS q hq).1, (hS q hq).2.1, (hS q hq).2.2.1⟩
    have house_pow_le_pow_house : X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) ≤ X ^ (1 + 1 / ((n : ℝ) + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hX (by linarith)
    have z_pow_neg_sixth_bound := z_pow_neg_one_sixth_bound norm_sum_pos h_coeff_bounded_3
    have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ 5 * Z ^ (-(1 : ℝ) / 6) := by linarith
    calc (S.card : ℝ) ≤ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := hcard
      _ ≤ C₂ n * (X ^ (1 + 1 / ((n : ℝ) + 1)) * (5 * Z ^ (-(1 : ℝ) / 6))) := by
          gcongr
          exact house_pow_le_pow_house.trans (le_mul_of_one_le_right (by positivity) house_one_le_one_house_function_and_theta_polynomials)
      _ ≤ 5 * (C₁ n + C₂ n) * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6) := by
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (C₁ n)) hXZ]
  · have h_lift_preserves_pair : ∀ q ∈ S, integer_point_in_box X (Z / 6912) q.1 q.2 := by
      intro q hq
      obtain ⟨h_main_bound_2, hD, hN, hj⟩ := hS q hq
      have hA : q.1 ≠ 0 := by
        intro h
        rw [h, zero_left_abc_discriminant_gcd] at hj
        push_cast at hj
        linarith
      have hB : q.2 ≠ 0 := by
        intro h
        rw [h, zero_right_abc_discriminant_gcd hA] at hj
        push_cast at hj
        linarith
      refine ⟨h_main_bound_2, hA, hB, hD, hN, ?_⟩
      rw [div_le_iff₀ (by norm_num)]
      calc Z ≤ max_numerator_denominator q.1 q.2 := hj
        _ ≤ ((6912 * max_cubic_quadratic q.1 q.2 : ℕ) : ℝ) := by exact_mod_cast left_kernel_of_one_minus_eps q.1 q.2 hD
        _ = max_cubic_quadratic q.1 q.2 * 6912 := by push_cast; ring
    have hcard :=
      h_intro_42 n X (Z / 6912) hX (by rw [le_div_iff₀ (by norm_num)]; linarith) S h_lift_preserves_pair
    have z_pow_neg_sixth_bound := z_pow_neg_one_sixth_bound (Z := 6912) (by norm_num) le_rfl
    have hz_property : 0 ≤ Z ^ (-(1 : ℝ) / 6) := by positivity
    have hc : (Z / 6912) ^ (-(1 : ℝ) / 6) ≤ 5 * Z ^ (-(1 : ℝ) / 6) := by
      rw [Real.div_rpow norm_sum_pos.le (by norm_num), div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left z_pow_neg_sixth_bound hz_property]
    calc (S.card : ℝ)
        ≤ C₁ n * X ^ (1 + 1 / ((n : ℝ) + 1)) * (Z / 6912) ^ (-(1 : ℝ) / 6) := hcard
      _ ≤ C₁ n * X ^ (1 + 1 / ((n : ℝ) + 1)) * (5 * Z ^ (-(1 : ℝ) / 6)) := by gcongr
      _ ≤ 5 * (C₁ n + C₂ n) * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6) := by
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (C₂ n)) hXZ]

end valuation_height_bounds_4.abc_discriminant_gcd
