module

public import Proofs.entropy_mutual_info_bound

@[expose] public section

noncomputable section

namespace spectral_character_approximation.rational_approximation_existence_2.power_and_error_term_bounds


theorem linear_times_power_decay {x K p r : ℝ} (hx : 1 ≤ x) (hK0 : 0 ≤ K) (hK : K ≤ x) (hpr : p + 2 ≤ r) :
    K * (x * x ^ p) ≤ x ^ r := by
  have hx0 : 0 < x := by linarith
  have hxp : 0 ≤ x ^ p := Real.rpow_nonneg hx0.le _
  calc K * (x * x ^ p) ≤ x * (x * x ^ p) := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = x ^ (p + 2) := by rw [Real.rpow_add hx0, Real.rpow_two]; ring
    _ ≤ x ^ r := Real.rpow_le_rpow_of_exponent_le hx hpr

theorem power_mul_le_pow_mul {x p Z : ℝ} (hx : 1 ≤ x) (hp : 0 ≤ p) (one_point_weighted_sum_probabilistic_independence_bounds : x ^ p ≤ Z) (k : ℕ) :
    x ^ (p * k) ≤ Z ^ k := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_mul_natCast hx0.le]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hx0.le _) one_point_weighted_sum_probabilistic_independence_bounds k

theorem error_term_bound_under_constraints {τ T s : ℝ} (g_nonzero_tau : 0 ≤ τ) (hs0 : 0 < s) (hs1 : s ≤ 1 / 100) (h_mul_le_26 : s * T = 1)
    (hτ : τ ≤ s ^ 8) : additive_combinatorics_sieve.entropy_growth_bound (2 * τ) T ≤ 4 * s ^ 2 := by
  have exp8_lower_bound : s ^ 8 ≤ s := pow_le_of_le_one hs0.le (by linarith) (by norm_num)
  have h12 : 2 * τ ≤ 1 / 2 := by nlinarith [pow_pos hs0 8]
  have h4 : 2 * τ ≤ (2 * s ^ 2) ^ 4 := by nlinarith [pow_pos hs0 8]
  have z_sub_x_ne_zero : s ^ 8 * T = s ^ 7 := by
    calc s ^ 8 * T = s ^ 7 * (s * T) := by ring
      _ = s ^ 7 := by rw [h_mul_le_26, mul_one]
  have valuation_subring_integral : 0 ≤ T := by
    by_contra hneg
    push_neg at hneg
    nlinarith
  have h_pow_seven_le_four : s ^ 7 ≤ s ^ 4 := pow_le_pow_of_le_one hs0.le (by linarith) (by norm_num)
  have h2 : 2 * τ * T ≤ (2 * s ^ 2) ^ 2 := by
    have : τ * T ≤ s ^ 8 * T := mul_le_mul_of_nonneg_right hτ valuation_subring_integral
    nlinarith [pow_pos hs0 4]
  have := additive_combinatorics_sieve.Field.entropy_and_mutual_information_bounds.upper_bound_entropy_and_mutual_information_bounds (by linarith) (by positivity) h12 h4 h2
  linarith

theorem sqrt_power_bound {x a k d : ℝ} (hx1 : 1 ≤ x) (ha : 0 ≤ a) (hk : 0 ≤ k) (moller_character_formula : 0 ≤ d) (hdx : 8 * d ≤ x) :
    2 * (d * (x ^ ((a + 12) * k) + 2)) ≤ x ^ ((a + 12) * (k + 1)) := by
  have hx0 : 0 < x := by linarith
  have h_r0_lower_bound : 1 ≤ x ^ ((a + 12) * k) := Real.one_le_rpow hx1 (mul_nonneg (by linarith) hk)
  have hsplit : x ^ ((a + 12) * (k + 1)) = x ^ ((a + 12) * k) * x ^ (a + 12) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have hxa : x ≤ x ^ (a + 12) := by
    conv_lhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  rw [hsplit]
  have pow_nonneg_7 : 0 ≤ x ^ ((a + 12) * k) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hxa pow_nonneg_7, mul_nonneg (sub_nonneg.2 hdx) pow_nonneg_7,
    mul_nonneg moller_character_formula (sub_nonneg.2 h_r0_lower_bound), mul_nonneg moller_character_formula pow_nonneg_7]

theorem composite_power_inequality {x a d D f eT s : ℝ} (hx : 200000 ≤ x) (ha : 0 ≤ a) (hd : d ≤ x) (hD0 : 0 ≤ D) (hD : D ≤ x)
    (rational_in_zmultiples_implies_zero : 0 ≤ f) (hf : f ≤ 4 * s ^ 2) (h_ramification_tower : eT ≤ s ^ 2) (pfaffian_as_determinant_of_submatrix : s ^ 2 ≤ x ^ (-(8 * a + 240))) :
    20 * d * x ^ (-(20 * (a + 12))) + (D * (1000 * x ^ (-(20 * (a + 12))) + 1000 * f) + eT) ≤
      x ^ (-(2 * a + 20)) := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have he₀ : 0 ≤ x ^ (-(20 * (a + 12))) := Real.rpow_nonneg hx0.le _
  have opaque_X_property_from_group_data : 1000 * x ^ (-(20 * (a + 12))) + 1000 * f ≤
      1000 * x ^ (-(20 * (a + 12))) + 4000 * x ^ (-(8 * a + 240)) := by linarith
  have hD' := mul_le_mul hD opaque_X_property_from_group_data (by linarith) hx0.le
  have hsx : s ^ 2 ≤ x * x ^ (-(8 * a + 240)) :=
    pfaffian_as_determinant_of_submatrix.trans (le_mul_of_one_le_left (Real.rpow_nonneg hx0.le _) hx1)
  have h_pow_le_pow_48 : d * x ^ (-(20 * (a + 12))) ≤ x * x ^ (-(20 * (a + 12))) := mul_le_mul_of_nonneg_right hd he₀
  have t1 := linear_times_power_decay hx1 (K := 2040) (p := -(20 * (a + 12))) (r := -(2 * a + 20)) (by norm_num)
    (by linarith) (by linarith)
  have t2 := linear_times_power_decay hx1 (K := 8002) (p := -(8 * a + 240)) (r := -(2 * a + 20)) (by norm_num)
    (by linarith) (by linarith)
  linarith

theorem log_product_le_pow {x a d h supported_by_K_only R₀ Z : ℝ} (hx1 : 1 ≤ x) (ha : 0 ≤ a) (moller_column_decomposition : 1 ≤ d) (hdx : 8 * d ≤ x)
    (z_lower_bound_2 : 100 ≤ Z) (hh : Z ^ 100 ≤ h) (h_is_integral_14 : x ≤ Z) (spec_map_comp_eq : 0 ≤ supported_by_K_only) (h_support_le_z : supported_by_K_only ≤ Z) (h_r0_lower_bound : 1 ≤ R₀)
    (h_r0_le_z : R₀ ≤ Z) (h_theta : x ^ (10 * a + 70) ≤ Z ^ 3) (lam_pow_bound : x ^ (20 * (a + 12)) ≤ Z ^ 5) :
    d * (h * x ^ (-(10 * a + 79))) + supported_by_K_only * d * (d * (R₀ + 2)) * Real.log (2 * (d * (R₀ + 2)) / x ^ (-(20 * (a + 12))))
      ≤ h * x ^ (-(10 * a + 70)) := by
  have hx0 : 0 < x := by linarith
  have jac_det_field : 1 ≤ Z := by linarith
  have norm_le_one_2 : 1 ≤ h := (one_le_pow₀ jac_det_field).trans hh
  have cons_le_sum_pairs : 0 < x ^ (-(10 * a + 70)) := Real.rpow_pos_of_pos hx0 _
  have iterate_monotone_x : x ^ (-(10 * a + 79)) = x ^ (-(10 * a + 70)) * x ^ (-9 : ℝ) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have h_lower_bound_11 : d * x ^ (-9 : ℝ) ≤ 1 / 2 := by
    have h1 : x ^ (-9 : ℝ) ≤ x ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    have h2 : d * x⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hx0]; linarith
    calc d * x ^ (-9 : ℝ) ≤ d * x⁻¹ := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ 1 / 2 := h2
  have h_log_height_eq_2 : 0 ≤ h * x ^ (-(10 * a + 70)) := mul_nonneg (by linarith) cons_le_sum_pairs.le
  have h_det_norm_pos : d * (h * x ^ (-(10 * a + 79))) ≤ h * x ^ (-(10 * a + 70)) / 2 := by
    rw [iterate_monotone_x]
    calc d * (h * (x ^ (-(10 * a + 70)) * x ^ (-9 : ℝ)))
        = h * x ^ (-(10 * a + 70)) * (d * x ^ (-9 : ℝ)) := by ring
      _ ≤ h * x ^ (-(10 * a + 70)) * (1 / 2) := mul_le_mul_of_nonneg_left h_lower_bound_11 h_log_height_eq_2
      _ = h * x ^ (-(10 * a + 70)) / 2 := by ring
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = d * (R₀ + 2) := ⟨_, rfl⟩
  rw [← hS]
  have h_d_exists : d ≤ Z := by linarith
  have det_diophantine : S ≤ 3 * Z ^ 2 := by
    rw [hS]
    calc d * (R₀ + 2) ≤ Z * (3 * Z) :=
          mul_le_mul h_d_exists (by linarith) (by linarith) (by linarith)
      _ = 3 * Z ^ 2 := by ring
  have hS1 : 1 ≤ S := by rw [hS]; nlinarith
  have hy : 2 * S / x ^ (-(20 * (a + 12))) = 2 * S * x ^ (20 * (a + 12)) := by
    rw [Real.rpow_neg hx0.le, div_inv_eq_mul]
  have hP0 : 1 ≤ x ^ (20 * (a + 12)) := Real.one_le_rpow hx1 (by linarith)
  have hy1 : 1 ≤ 2 * S * x ^ (20 * (a + 12)) := by nlinarith
  have h_log_nonneg_59 : 0 ≤ Real.log (2 * S / x ^ (-(20 * (a + 12)))) := by rw [hy]; exact Real.log_nonneg hy1
  have h_log_bound_166 : Real.log (2 * S / x ^ (-(20 * (a + 12)))) ≤ 6 * Z ^ 7 := by
    rw [hy]
    refine (Real.log_le_sub_one_of_pos (by linarith)).trans ?_
    have h1 : 2 * S * x ^ (20 * (a + 12)) ≤ (6 * Z ^ 2) * Z ^ 5 :=
      mul_le_mul (by linarith) lam_pow_bound (by linarith) (by positivity)
    have h2 : (6 * Z ^ 2) * Z ^ 5 = 6 * Z ^ 7 := by ring
    linarith
  have h_product_bound_4 : supported_by_K_only * d * S * Real.log (2 * S / x ^ (-(20 * (a + 12)))) ≤ 18 * Z ^ 11 := by
    have h1 : supported_by_K_only * d ≤ Z * Z := mul_le_mul h_support_le_z h_d_exists (by linarith) (by linarith)
    have h2 : supported_by_K_only * d * S ≤ Z * Z * (3 * Z ^ 2) := mul_le_mul h1 det_diophantine (by linarith) (by positivity)
    have h3 := mul_le_mul h2 h_log_bound_166 h_log_nonneg_59 (by positivity)
    have h4 : Z * Z * (3 * Z ^ 2) * (6 * Z ^ 7) = 18 * Z ^ 11 := by ring
    linarith
  have h_v_in_z : (Z ^ 3)⁻¹ ≤ x ^ (-(10 * a + 70)) := by
    rw [Real.rpow_neg hx0.le]; exact inv_anti₀ (Real.rpow_pos_of_pos hx0 _) h_theta
  have h_z_power_bound_2 : Z ^ 97 ≤ h * x ^ (-(10 * a + 70)) := by
    have h1 : Z ^ 97 = Z ^ 100 * (Z ^ 3)⁻¹ := by
      rw [show (100 : ℕ) = 97 + 3 from rfl, pow_add, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    rw [h1]
    exact mul_le_mul hh h_v_in_z (by positivity) (by linarith)
  have h_radical_pos : 36 * Z ^ 11 ≤ Z ^ 97 := by
    have h1 : 36 ≤ Z ^ 86 := by
      have := le_self_pow₀ jac_det_field (show (86 : ℕ) ≠ 0 by norm_num); linarith
    have h2 : Z ^ 97 = Z ^ 11 * Z ^ 86 := by rw [← pow_add]
    rw [h2]; nlinarith [pow_pos (show (0 : ℝ) < Z by linarith) 11]
  linarith

end spectral_character_approximation.rational_approximation_existence_2.power_and_error_term_bounds
