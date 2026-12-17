module
public import Proofs.faltings_height_weierstrass

public section

namespace valuation_height_bounds_3

open MeasureTheory Metric Polynomial

private lemma weierstrass_polynomial_expansion_valuation_height_bounds_5_2 (W : WeierstrassCurve ℂ) (u : ℂ) :
    weierstrass_cubic_polynomial W (u - W.b₂ / 12) = 4 * u ^ 3 - W.c₄ / 12 * u - W.c₆ / 216 := by
  simp only [weierstrass_cubic_polynomial, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

private lemma weierstrass_polynomial_nonvanishing_ae (W : WeierstrassCurve ℂ) : ∀ᵐ x : ℂ, weierstrass_cubic_polynomial W x ≠ 0 := by
  set p : ℂ[X] := C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆ with min_fac_def
  have hp : p ≠ 0 := by
    intro h
    have h3 := congrArg (fun q : ℂ[X] ↦ q.coeff 3) h
    simp [min_fac_def] at h3
  have house_zero_eq_zero_house_function_and_theta_polynomials : {x : ℂ | weierstrass_cubic_polynomial W x = 0} = {x | IsRoot p x} := by
    ext x
    simp [min_fac_def, weierstrass_cubic_polynomial]
  have h_ideal_membership_6 : volume {x : ℂ | weierstrass_cubic_polynomial W x = 0} = 0 := by
    rw [house_zero_eq_zero_house_function_and_theta_polynomials]
    exact (finite_setOfPred_isRoot hp).measure_zero _
  rw [ae_iff]
  simpa using h_ideal_membership_6

private lemma weierstrass_polynomial_norm_bound (W : WeierstrassCurve ℂ) {R : ℝ} (hR : 0 < R)
    (hc₄ : ‖W.c₄‖ ≤ R ^ 2) (c6_ne_zero : ‖W.c₆‖ ≤ R ^ 3) {x : ℂ} (hx : x ∈ ball (-(W.b₂ / 12)) R) :
    ‖weierstrass_cubic_polynomial W x‖ ≤ 5 * R ^ 3 := by
  set u := x + W.b₂ / 12 with h_u_exists_2
  have hu : ‖u‖ ≤ R := by
    rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at hx
    exact hx.le
  have hxu : x = u - W.b₂ / 12 := by rw [h_u_exists_2]; ring
  rw [hxu, weierstrass_polynomial_expansion_valuation_height_bounds_5_2]
  have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
  have hu3 : ‖u‖ ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ hu0 hu 3
  have c4_u_norm_bound : ‖W.c₄‖ * ‖u‖ ≤ R ^ 2 * R := mul_le_mul hc₄ hu hu0 (by positivity)
  calc ‖4 * u ^ 3 - W.c₄ / 12 * u - W.c₆ / 216‖
      ≤ ‖4 * u ^ 3‖ + ‖W.c₄ / 12 * u‖ + ‖W.c₆ / 216‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ = 4 * ‖u‖ ^ 3 + ‖W.c₄‖ * ‖u‖ / 12 + ‖W.c₆‖ / 216 := by
        simp only [norm_mul, norm_pow, norm_div, Complex.norm_ofNat]
        ring
    _ ≤ 5 * R ^ 3 := by nlinarith [pow_pos hR 3]

theorem integrability_implies_power_inequality : integrability_implies_archimedean_height_power_inequality := by
  intro hint W hΔ
  have hS : 0 < curve_invariant_max_norm W := by
    by_contra hlt
    have hle := not_lt.1 hlt
    have h₄ : ‖W.c₄‖ ^ 3 = 0 :=
      le_antisymm ((le_max_left _ _).trans hle) (by positivity)
    have h₆ : ‖W.c₆‖ ^ 2 = 0 :=
      le_antisymm ((le_max_right _ _).trans hle) (by positivity)
    have hc₄ : W.c₄ = 0 := norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h₄)
    have c6_ne_zero : W.c₆ = 0 := norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h₆)
    apply hΔ
    have h := W.c_relation
    rw [hc₄, c6_ne_zero] at h
    linear_combination h / 1728
  set R := curve_invariant_max_norm W ^ (1 / 6 : ℝ) with h_rho_def
  have hR : 0 < R := Real.rpow_pos_of_pos hS _
  have h_r_pow_six : R ^ 6 = curve_invariant_max_norm W := by
    rw [h_rho_def, ← Real.rpow_natCast, ← Real.rpow_mul hS.le]
    norm_num
  have hc₄ : ‖W.c₄‖ ≤ R ^ 2 := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).1 ?_
    rw [← pow_mul, h_r_pow_six]
    exact le_max_left _ _
  have c6_ne_zero : ‖W.c₆‖ ≤ R ^ 3 := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 ?_
    rw [← pow_mul, h_r_pow_six]
    exact le_max_right _ _
  have hinv : curve_invariant_max_norm W ^ (-(1 / 6 : ℝ)) = R⁻¹ := Real.rpow_neg hS.le _
  have hf : Integrable fun x : ℂ ↦ ‖weierstrass_cubic_polynomial W x‖⁻¹ := hint W hΔ
  have hdisc : ∫ _ in ball (-(W.b₂ / 12)) R, (5 * R ^ 3)⁻¹ ≤
      ∫ x in ball (-(W.b₂ / 12)) R, ‖weierstrass_cubic_polynomial W x‖⁻¹ := by
    refine setIntegral_mono_on_ae (integrableOn_const measure_ball_lt_top.ne) hf.integrableOn
      measurableSet_ball ?_
    filter_upwards [weierstrass_polynomial_nonvanishing_ae W] with x hx hxb
    exact inv_anti₀ (norm_pos_iff.2 hx) (weierstrass_polynomial_norm_bound W hR hc₄ c6_ne_zero hxb)
  have h_integral_le_full : ∫ x in ball (-(W.b₂ / 12)) R, ‖weierstrass_cubic_polynomial W x‖⁻¹ ≤ ∫ x, ‖weierstrass_cubic_polynomial W x‖⁻¹ :=
    setIntegral_le_integral hf (ae_of_all _ fun x ↦ inv_nonneg.2 (norm_nonneg _))
  rw [setIntegral_const, measureReal_def, Complex.volume_ball, smul_eq_mul] at hdisc
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le,
    ENNReal.coe_toReal, NNReal.coe_real_pi] at hdisc
  have complex_sign_to_zmod2 : R ^ 2 * Real.pi * (5 * R ^ 3)⁻¹ = Real.pi / 5 * R⁻¹ := by
    field_simp
  rw [complex_sign_to_zmod2] at hdisc
  rw [hinv, complex_archimedean_height_factor]
  have inv_pos_r : 0 < R⁻¹ := inv_pos.2 hR
  nlinarith [Real.pi_gt_three]

end valuation_height_bounds_3
