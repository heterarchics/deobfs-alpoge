module

public import Proofs.prime_log_sum_bounds_2

@[expose] public section

noncomputable section

namespace spectral_character_approximation

theorem log_one_plus_theta_bound {θ Z : ℝ} {m : ℕ} (one_point_weighted_sum_probabilistic_independence_bounds : 0 ≤ Z) (h_siegel_exists : 0 ≤ θ)
    (hθ : θ ≤ Real.exp (Z ^ m)) : Real.log (1 + θ) ≤ 1 + Z ^ m := by
  have he : 1 ≤ Real.exp (Z ^ m) := Real.one_le_exp (pow_nonneg one_point_weighted_sum_probabilistic_independence_bounds m)
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  calc Real.log (1 + θ) ≤ Real.log (2 * Real.exp (Z ^ m)) :=
        Real.log_le_log (by linarith) (by linarith)
    _ = Real.log 2 + Z ^ m := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ 1 + Z ^ m := by linarith

theorem log_squared_le_sqrt_bound {h : ℝ} (hh : 1 ≤ h) : Real.log h ^ 2 ≤ 16 * Real.sqrt h := by
  have h0 : 0 ≤ h := by linarith
  set r := Real.sqrt (Real.sqrt h) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by linarith))
  have norm_inv_two_real_le_one : r ^ 2 = Real.sqrt h := Real.sq_sqrt (Real.sqrt_nonneg h)
  have h_r_le_r_pow4 : r ^ 4 = h := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, norm_inv_two_real_le_one, Real.sq_sqrt h0]
  have nonvanishing_log_representation : Real.log h = 4 * Real.log r := by
    rw [← h_r_le_r_pow4, Real.log_pow]; norm_num
  have hlr : Real.log r ≤ r := by
    have := Real.log_le_sub_one_of_pos hr0; linarith
  have h_last_bound_3 : 0 ≤ Real.log h := Real.log_nonneg hh
  have log_nonneg_17 : 0 ≤ Real.log r := by linarith
  calc Real.log h ^ 2 = 16 * Real.log r ^ 2 := by rw [nonvanishing_log_representation]; ring
    _ ≤ 16 * r ^ 2 := by gcongr
    _ = 16 * Real.sqrt h := by rw [norm_inv_two_real_le_one]

theorem composite_log_bound (C Z h θ x s supported_by_K_only : ℝ) (m : ℕ) (one_point_weighted_sum_probabilistic_independence_bounds : 100 ≤ Z) (h_param_14 : 6000 * |C| + 2 ≤ Z) (hx : 1 ≤ x)
    (h_is_integral_14 : x ≤ Z) (h_siegel_exists : 0 ≤ θ) (hθ : θ ≤ Real.exp (Z ^ m)) (supported_by_k_3 : |supported_by_K_only| ≤ Z)
    (hh : Z ^ (10 * m + 100) ≤ h) (hs0 : 0 ≤ s) (boolean_component_weight : x ^ 6 * s ≤ Z) :
    C * supported_by_K_only * Z ^ 20 * Real.log (Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) / (x * (1 + θ))⁻¹) ^ 2 + 10 ≤ h := by
  have jac_det_field : 1 ≤ Z := by linarith
  have h_z_nonneg : 0 < Z := by linarith
  have norm_le_one_2 : 1 ≤ h := le_trans (one_le_pow₀ jac_det_field) hh
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := by linarith
  have hx0 : 0 < x := by linarith
  have hw0 : 0 ≤ h * x * x ^ 5 * s := by positivity
  have hy : Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) / (x * (1 + θ))⁻¹ =
      Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) * (x * (1 + θ)) := by rw [div_inv_eq_mul]
  have nonvanishing_log_representation : Real.log (Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) / (x * (1 + θ))⁻¹) =
      20 * Real.log Z + Real.log (1 + θ + h * x * x ^ 5 * s) + (Real.log x + Real.log (1 + θ)) := by
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  have h_l_ne_zero_2 : Real.log Z ≤ Z := by have := Real.log_le_sub_one_of_pos h_z_nonneg; linarith
  have rank_subset_le : Real.log x ≤ Z := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have h_approx_prop_2 := log_one_plus_theta_bound h_z_nonneg.le h_siegel_exists hθ
  have cons_le_sum_pairs : 0 ≤ x ^ 6 * s := by positivity
  have h_log_height_6 : Real.log (1 + θ + h * x * x ^ 5 * s) ≤ Real.log (1 + θ) + Real.log h + Z := by
    have hle : 1 + θ + h * x * x ^ 5 * s ≤ (1 + θ) * (h * (1 + x ^ 6 * s)) := by
      have e : h * x * x ^ 5 * s = h * (x ^ 6 * s) := by ring
      have e2 : (1 + θ) * (h * (1 + x ^ 6 * s)) = h + h * (x ^ 6 * s) + θ * h + θ * (h * (x ^ 6 * s)) := by ring
      rw [e, e2]
      have t1 := mul_nonneg h_siegel_exists (mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions.le cons_le_sum_pairs)
      have t2 := mul_le_mul_of_nonneg_left norm_le_one_2 h_siegel_exists
      rw [mul_one] at t2
      linarith
    have l_ne_one : Real.log (1 + x ^ 6 * s) ≤ x ^ 6 * s := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + x ^ 6 * s by linarith); linarith
    calc Real.log (1 + θ + h * x * x ^ 5 * s) ≤ Real.log ((1 + θ) * (h * (1 + x ^ 6 * s))) :=
          Real.log_le_log (by positivity) hle
      _ = Real.log (1 + θ) + (Real.log h + Real.log (1 + x ^ 6 * s)) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
      _ ≤ Real.log (1 + θ) + Real.log h + Z := by linarith
  have h_log_nonneg_54 : 0 ≤ Real.log Z := Real.log_nonneg jac_det_field
  have h_log_nonneg_62 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h_log_one_plus_theta : 0 ≤ Real.log (1 + θ) := Real.log_nonneg (by linarith)
  have h_log_nonneg_67 : 0 ≤ Real.log (1 + θ + h * x * x ^ 5 * s) := Real.log_nonneg (by linarith)
  have h_log_nonneg_21 : 0 ≤ Real.log h := Real.log_nonneg norm_le_one_2
  set M : ℝ := Z ^ (m + 1) with hM
  have h_intro_2 : Z ≤ M := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ (m + 1) := pow_le_pow_right₀ jac_det_field (by omega)
  have h_pow_le_m : Z ^ m ≤ M := pow_le_pow_right₀ jac_det_field (by omega)
  have hM1 : 1 ≤ M := le_trans jac_det_field h_intro_2
  generalize hΛ : Real.log (Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) / (x * (1 + θ))⁻¹) = Λ at nonvanishing_log_representation ⊢
  have h_norm_nonzero : 0 ≤ Λ := by rw [nonvanishing_log_representation]; positivity
  have h_lambda_le_d : Λ ≤ Real.log h + 26 * M := by rw [nonvanishing_log_representation]; linarith
  have lambda_sq_bound : Λ ^ 2 ≤ 32 * Real.sqrt h + 1352 * M ^ 2 := by
    have h1 : Λ ^ 2 ≤ (Real.log h + 26 * M) ^ 2 := pow_le_pow_left₀ h_norm_nonzero h_lambda_le_d 2
    have h2 := log_squared_le_sqrt_bound norm_le_one_2
    have e : (Real.log h + 26 * M) ^ 2 + (Real.log h - 26 * M) ^ 2 = 2 * Real.log h ^ 2 + 1352 * M ^ 2 := by ring
    have t := sq_nonneg (Real.log h - 26 * M)
    linarith
  have frontier_ball_eq_sphere : C * supported_by_K_only * Z ^ 20 ≤ |C| * Z ^ 21 := by
    calc C * supported_by_K_only * Z ^ 20 ≤ |C * supported_by_K_only * Z ^ 20| := le_abs_self _
      _ = |C| * |supported_by_K_only| * Z ^ 20 := by rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Z ^ 20)]
      _ ≤ |C| * Z * Z ^ 20 := by gcongr
      _ = |C| * Z ^ 21 := by ring
  have lambda_sq_nonneg : 0 ≤ Λ ^ 2 := sq_nonneg _
  have h_convex_bound : C * supported_by_K_only * Z ^ 20 * Λ ^ 2 ≤ |C| * Z ^ 21 * (32 * Real.sqrt h + 1352 * M ^ 2) := by
    calc C * supported_by_K_only * Z ^ 20 * Λ ^ 2 ≤ |C| * Z ^ 21 * Λ ^ 2 := mul_le_mul_of_nonneg_right frontier_ball_eq_sphere lambda_sq_nonneg
      _ ≤ |C| * Z ^ 21 * (32 * Real.sqrt h + 1352 * M ^ 2) := by gcongr
  have hsq : Z ^ 50 ≤ Real.sqrt h := by
    refine Real.le_sqrt_of_sq_le ?_
    calc (Z ^ 50) ^ 2 = Z ^ 100 := by ring
      _ ≤ Z ^ (10 * m + 100) := pow_le_pow_right₀ jac_det_field (by omega)
      _ ≤ h := hh
  have valuation_compat_3 : 0 ≤ |C| := abs_nonneg C
  have h_poly_bound_8 : 64 * |C| * Z ^ 21 ≤ Z ^ 50 := by
    have : 64 * |C| ≤ Z ^ 29 := by
      calc 64 * |C| ≤ Z := by linarith
        _ = Z ^ 1 := (pow_one Z).symm
        _ ≤ Z ^ 29 := pow_le_pow_right₀ jac_det_field (by omega)
    calc 64 * |C| * Z ^ 21 ≤ Z ^ 29 * Z ^ 21 := by gcongr
      _ = Z ^ 50 := by ring
  have h_approx_cond_14 : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt height_bound_with_discriminant_height_and_lattice_definitions.le
  have h_det_norm_pos : |C| * Z ^ 21 * (32 * Real.sqrt h) ≤ h / 2 := by
    have h_derivation : 0 ≤ Real.sqrt h := Real.sqrt_nonneg h
    have : 64 * |C| * Z ^ 21 * Real.sqrt h ≤ Real.sqrt h * Real.sqrt h :=
      mul_le_mul_of_nonneg_right (le_trans h_poly_bound_8 hsq) h_derivation
    have e : |C| * Z ^ 21 * (32 * Real.sqrt h) = (64 * |C| * Z ^ 21 * Real.sqrt h) / 2 := by ring
    rw [e]
    linarith
  have hM2 : Z ^ 21 * M ^ 2 = Z ^ (2 * m + 23) := by rw [hM]; ring
  have h_det_norm_lower_bound : Z ^ (2 * m + 24) ≤ h :=
    le_trans (pow_le_pow_right₀ jac_det_field (by omega)) hh
  have q0_bound_ineq : Z ≤ Z ^ (2 * m + 24) := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ (2 * m + 24) := pow_le_pow_right₀ jac_det_field (by omega)
  have house_pow_le_pow_house : Z ^ (2 * m + 24) = Z * Z ^ (2 * m + 23) := by ring
  have hP0 : 0 ≤ Z ^ (2 * m + 23) := by positivity
  have h_product_bound_4 : |C| * Z ^ 21 * (1352 * M ^ 2) + 10 ≤ h / 2 := by
    have e : |C| * Z ^ 21 * (1352 * M ^ 2) = 1352 * |C| * Z ^ (2 * m + 23) := by
      rw [← hM2]; ring
    rw [e]
    have coeff_ineq : 5408 * |C| * Z ^ (2 * m + 23) ≤ Z * Z ^ (2 * m + 23) :=
      mul_le_mul_of_nonneg_right (by linarith) hP0
    rw [← house_pow_le_pow_house] at coeff_ineq
    linarith
  have e : |C| * Z ^ 21 * (32 * Real.sqrt h + 1352 * M ^ 2) =
      |C| * Z ^ 21 * (32 * Real.sqrt h) + |C| * Z ^ 21 * (1352 * M ^ 2) := by ring
  linarith
  
end spectral_character_approximation
