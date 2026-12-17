module
public import Proofs.mod_p_galois_torsion
public import Proofs.weierstrass_p_properties
public import Proofs.weierstrass_derivative_bounds

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain

theorem weierstrass_p_half_period_nonvanishing_main_result_and_hypothesis_chain_3 : weierstrass_p_half_period_nonvanishing_main_result_and_hypothesis_chain_2 := by
  intro Λ
  have ha : Λ.ω₂ / 2 ∉ Λ.lattice := Λ.ω₂_div_two_notMem_lattice
  have h_abs_bound_2 : 2 * (Λ.ω₂ / 2) ∈ Λ.lattice := by
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact Λ.ω₂_mem_lattice
  have complex_sign_to_zmod2 : 6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2 = 6 * Λ.sumInvPow (Λ.ω₂ / 2) 4 := by
    rw [← weierstrass_p_properties.weierstrassP_deriv_formula Λ _ ha,
      lattice_sum_fourth_power_bounds.deriv_weierstrass_p_formula_lattice_sum_fourth_power_bounds Λ _ ha]
  refine ⟨weierstrass_p_properties.weierstrass_ode_nonvanishing_at_half_lattice Λ ha h_abs_bound_2, fun ht => ?_⟩
  have hb := lattice_sum_fourth_power_bounds.sum_inv_pow_four_upper_bound Λ ht
  set t := |(Λ.ω₂ / Λ.ω₁).im| with t_def
  rw [complex_sign_to_zmod2, norm_mul, neg_mul]
  set A := (‖Λ.ω₁‖ ^ 4)⁻¹ with hA
  set X := Real.exp (-(Real.pi * t)) with hX
  set E := Real.exp (-(2 * Real.pi * t)) with hE
  have h_poly_coeff_nonneg : 0 ≤ A := by positivity
  have h_log_height_nonneg_3 : 0 ≤ X := (Real.exp_pos _).le
  have h_e_bounded : E ≤ 1 / 20 := by
    refine le_trans (Real.exp_le_exp.mpr ?_) lattice_sum_fourth_power_bounds.exp_neg_pi_le_one_twentieth
    nlinarith [Real.pi_pos]
  have hY : (1 - E)⁻¹ ≤ 20 / 19 := by
    have hpos : 0 < 1 - E := by linarith
    have h1 : (1 - E)⁻¹ * (1 - E) = 1 := inv_mul_cancel₀ hpos.ne'
    have h0 : 0 ≤ (1 - E)⁻¹ := inv_nonneg.mpr hpos.le
    nlinarith
  have log_height_nonneg_5 : 0 ≤ (1 - E)⁻¹ := inv_nonneg.mpr (by linarith)
  have hP : Real.pi ^ 4 ≤ 99 := by
    have := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 4
    norm_num at this
    linarith
  have hP0 : 0 ≤ Real.pi ^ 4 := by positivity
  have key : 160 / 3 * Real.pi ^ 4 * (1 - E)⁻¹ ≤ 10 ^ 4 := by
    have := mul_le_mul hP hY log_height_nonneg_5 (by norm_num)
    nlinarith
  have hnorm : ‖(6 : ℂ)‖ = 6 := by norm_num
  rw [hnorm]
  calc 6 * ‖Λ.sumInvPow (Λ.ω₂ / 2) 4‖ ≤ 6 * (A * (40 / 9 * Real.pi ^ 4) * (2 * (X * (1 - E)⁻¹))) := by
        linarith
    _ = A * X * (160 / 3 * Real.pi ^ 4 * (1 - E)⁻¹) := by ring
    _ ≤ A * X * 10 ^ 4 := mul_le_mul_of_nonneg_left key (mul_nonneg h_poly_coeff_nonneg h_log_height_nonneg_3)
    _ = 10 ^ 4 / ‖Λ.ω₁‖ ^ 4 * X := by rw [hA, div_eq_mul_inv]; ring

end valuation_height_bounds_4.main_result_and_hypothesis_chain
