module
public import Proofs.weierstrass_torsion_height_bounds

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_torsion_height_bounds

open diophantine_approximation_height_bounds Real Module NumberField

private lemma weierstrass_curve_from_period_pair_weierstrass_torsion_height_bounds (Λ : PeriodPair) :
    period_pair_matches_invariants (⟨0, 0, 0, -Λ.g₂ / 4, -Λ.g₃ / 4⟩ : WeierstrassCurve ℂ) Λ := by
  refine ⟨?_, ?_⟩ <;>
    simp [WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆] <;> ring

private lemma omega1_inverse_upper_bound (hS : lattice_norm_lower_bound_by_height_valuation_height_bounds_5_2) (Λ : PeriodPair)
    (hΔ : Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 = 6 ^ 12) :
    ‖Λ.ω₁‖⁻¹ ≤ 20 * (1 + ‖Λ.g₂‖) ^ (1 / 4 : ℝ) := by
  have hω : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
  have h1 := hS _ Λ (weierstrass_curve_from_period_pair_weierstrass_torsion_height_bounds Λ) Λ.ω₁ Λ.ω₁_mem_lattice hω
  have hg : 27 * Λ.g₃ ^ 2 = Λ.g₂ ^ 3 - 6 ^ 12 := by linear_combination -hΔ
  have hg3 : 27 * ‖Λ.g₃‖ ^ 2 ≤ ‖Λ.g₂‖ ^ 3 + 6 ^ 12 := by
    have := norm_sub_le (Λ.g₂ ^ 3) ((6 : ℂ) ^ 12)
    rw [← hg] at this
    simpa [norm_pow] using this
  have h_growth_bound_12 : 6 ^ 12 ≤ ‖Λ.g₂‖ ^ 3 + 27 * ‖Λ.g₃‖ ^ 2 := by
    have := norm_sub_le (Λ.g₂ ^ 3) (27 * Λ.g₃ ^ 2)
    rw [hΔ] at this
    simpa [norm_pow] using this
  set B := 1 + ‖Λ.g₂‖ with hB
  have ha := norm_nonneg Λ.g₂
  have hB1 : 1 ≤ B := by linarith
  have house_pow_le_pow_house : ‖Λ.g₂‖ ^ 3 ≤ B ^ 3 := pow_le_pow_left₀ ha (by linarith) 3
  have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ B ^ 3 := one_le_pow₀ hB1
  have hPL := weierstrass_curve_from_period_pair_weierstrass_torsion_height_bounds Λ
  set W : WeierstrassCurve ℂ := ⟨0, 0, 0, -Λ.g₂ / 4, -Λ.g₃ / 4⟩
  have h_c_sq_bound : W.c₄ = 12 * Λ.g₂ := by rw [hPL.1]; ring
  have h_c6_eq : W.c₆ = 216 * Λ.g₃ := by rw [hPL.2]; ring
  set S := curve_invariant_max_norm W with h_s_def_3
  have alg_dep_matroid_closure : S = max (1728 * ‖Λ.g₂‖ ^ 3) (46656 * ‖Λ.g₃‖ ^ 2) := by
    rw [h_s_def_3, curve_invariant_max_norm, h_c_sq_bound, h_c6_eq, norm_mul, norm_mul, mul_pow, mul_pow]
    norm_num
  have h_s_le_bound : S ≤ 20 ^ 12 * B ^ 3 := by
    rw [alg_dep_matroid_closure]; apply max_le <;> nlinarith
  have h_u_pos : 0 < S := by
    rw [alg_dep_matroid_closure]; nlinarith [le_max_left (1728 * ‖Λ.g₂‖ ^ 3) (46656 * ‖Λ.g₃‖ ^ 2),
      le_max_right (1728 * ‖Λ.g₂‖ ^ 3) (46656 * ‖Λ.g₃‖ ^ 2)]
  have h_omega_ge_half : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr hω
  have h2 : ‖Λ.ω₁‖⁻¹ ≤ S ^ (1 / 12 : ℝ) := by
    rw [Real.rpow_neg h_u_pos.le] at h1
    exact (inv_le_comm₀ (Real.rpow_pos_of_pos h_u_pos _) h_omega_ge_half).mp h1
  have h3 : S ^ (1 / 12 : ℝ) ≤ (20 ^ 12 * B ^ 3) ^ (1 / 12 : ℝ) :=
    Real.rpow_le_rpow h_u_pos.le h_s_le_bound (by norm_num)
  have h4 : (20 ^ 12 * B ^ 3 : ℝ) ^ (1 / 12 : ℝ) = 20 * B ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast B,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by linarith)]
    norm_num
  linarith

private lemma weierstrassP_squared_bound (hT : complex_torsion_coordinate_bound) (hW : lattice_point_torsion)
    (Λ : PeriodPair) (hΔ : Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 = 6 ^ 12) (z : ℂ) (hz : z ∉ Λ.lattice)
    (h_section_relation : 2 * z ∈ Λ.lattice) :
    ‖6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2‖ ≤ 10 ^ 20 * (1 + ‖Λ.g₂‖) ^ 2 := by
  have delta_ne_zero_5 : Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 ≠ 0 := by rw [hΔ]; norm_num
  obtain ⟨h, h0⟩ := hW Λ z 2 delta_ne_zero_5 hz (by rw [Nat.cast_ofNat]; exact h_section_relation)
  have hc : (Λ.g₂ / 108) ^ 3 - (Λ.g₃ / 216) ^ 2 = 1728 := by linear_combination hΔ / 1259712
  have hx := hT _ _ _ _ 2 h hc (by norm_num) h0
  have ha := norm_nonneg Λ.g₂
  have hm : max 1 ‖Λ.g₂ / 108‖ ≤ 1 + ‖Λ.g₂‖ := by
    refine max_le (by linarith) ?_
    rw [norm_div]; norm_num; linarith
  have he : ‖Λ.weierstrassP z‖ ≤ 4 * 10 ^ 9 * (1 + ‖Λ.g₂‖) := by
    refine hx.trans ?_; push_cast; nlinarith
  have e2_intertwining := pow_le_pow_left₀ (norm_nonneg _) he 2
  calc ‖6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2‖
      ≤ ‖6 * Λ.weierstrassP z ^ 2‖ + ‖Λ.g₂ / 2‖ := norm_sub_le _ _
    _ = 6 * ‖Λ.weierstrassP z‖ ^ 2 + ‖Λ.g₂‖ / 2 := by simp [norm_pow]
    _ ≤ 10 ^ 20 * (1 + ‖Λ.g₂‖) ^ 2 := by nlinarith

private lemma period_ratio_imag_bound (hS : lattice_norm_lower_bound_by_height_valuation_height_bounds_5_2) (hD : weierstrass_p_half_period_nonvanishing_main_result_and_hypothesis_chain_2) (hT : complex_torsion_coordinate_bound)
    (hW : lattice_point_torsion) (hP : deriv_weierstrass_p_four_term_identity) (Λ : PeriodPair)
    (hΔ : Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 = 6 ^ 12) (hy : 1 ≤ |(Λ.ω₂ / Λ.ω₁).im|) :
    π * |(Λ.ω₂ / Λ.ω₁).im| ≤ 123 + 5 * Real.log (1 + ‖Λ.g₂‖) := by
  have h_not_in_lattice : (Λ.ω₁ + Λ.ω₂) / 2 ∉ Λ.lattice := by
    have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice (L := Λ) (α := 1 / 2) (β := 1 / 2)).not.mpr
      (by norm_num)
    convert this using 2; push_cast; ring
  have h1 := weierstrassP_squared_bound hT hW Λ hΔ (Λ.ω₁ / 2) Λ.ω₁_div_two_notMem_lattice
    (by rw [mul_div_cancel₀ _ two_ne_zero]; exact Λ.ω₁_mem_lattice)
  have h3 := weierstrassP_squared_bound hT hW Λ hΔ _ h_not_in_lattice
    (by rw [mul_div_cancel₀ _ two_ne_zero]; exact add_mem Λ.ω₁_mem_lattice Λ.ω₂_mem_lattice)
  have h2 := (hD Λ).2 hy
  have H_product_rule := congrArg norm (hP Λ)
  rw [hΔ, norm_mul, norm_mul] at H_product_rule
  have h_dual_compatibility : ‖6 * Λ.weierstrassP (Λ.ω₁ / 2) ^ 2 - Λ.g₂ / 2‖ *
      ‖6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2‖ *
      ‖6 * Λ.weierstrassP ((Λ.ω₁ + Λ.ω₂) / 2) ^ 2 - Λ.g₂ / 2‖ = 6 ^ 12 / 2 := by
    rw [H_product_rule, neg_div, norm_neg, norm_div, norm_pow]; norm_num
  have hR := omega1_inverse_upper_bound hS Λ hΔ
  set y := |(Λ.ω₂ / Λ.ω₁).im|
  set B := 1 + ‖Λ.g₂‖ with hB
  have hB1 : 1 ≤ B := by linarith [norm_nonneg Λ.g₂]
  have r_ge_four : 10 ^ 4 / ‖Λ.ω₁‖ ^ 4 ≤ 10 ^ 4 * 20 ^ 4 * B := by
    have := pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hR 4
    rw [mul_pow, ← Real.rpow_natCast (B ^ (1 / 4 : ℝ)), ← Real.rpow_mul (by linarith)] at this
    rw [div_eq_mul_inv, ← inv_pow]
    norm_num at this ⊢
    linarith
  set q := Real.exp (-π * y)
  have hq : 0 < q := Real.exp_pos _
  have h_q_exists_5 : q * Real.exp (π * y) = 1 := by rw [← Real.exp_add]; simp
  have step : 6 ^ 12 / 2 ≤ (10 ^ 20 * B ^ 2) * (10 ^ 4 * 20 ^ 4 * B * q) * (10 ^ 20 * B ^ 2) := by
    have h2' := h2.trans (mul_le_mul_of_nonneg_right r_ge_four hq.le)
    rw [← h_dual_compatibility]
    gcongr
  have second_order_expansion_identity_derivation_extension := mul_le_mul_of_nonneg_right step (Real.exp_pos (π * y)).le
  have heq : (10 ^ 20 * B ^ 2) * (10 ^ 4 * 20 ^ 4 * B * q) * (10 ^ 20 * B ^ 2) * Real.exp (π * y)
      = 10 ^ 44 * 20 ^ 4 * B ^ 5 := by
    rw [show (10 ^ 20 * B ^ 2) * (10 ^ 4 * 20 ^ 4 * B * q) * (10 ^ 20 * B ^ 2) * Real.exp (π * y)
      = 10 ^ 44 * 20 ^ 4 * B ^ 5 * (q * Real.exp (π * y)) by ring, h_q_exists_5, mul_one]
  rw [heq] at second_order_expansion_identity_derivation_extension
  have chain_link : 0 ≤ B ^ 5 := by positivity
  have key : Real.exp (π * y) ≤ 10 ^ 41 * B ^ 5 := by linarith
  have nonvanishing_log_representation := Real.log_le_log (Real.exp_pos _) key
  rw [Real.log_exp, Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at nonvanishing_log_representation
  have eval_sum_result : Real.log 10 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num), show (3 : ℝ) = (3 : ℕ) * 1 by norm_num,
      Real.exp_nat_mul]
    have hx : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (10 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
  push_cast at nonvanishing_log_representation
  linarith

theorem period_bound_implication_weierstrass_torsion_height_bounds_2 : period_bound_implication_weierstrass_torsion_height_bounds_3 := by
  intro hS hD hT hW hP Λ h_main_bound hΔ
  refine ⟨?_, omega1_inverse_upper_bound hS Λ hΔ⟩
  have nonvanishing_log_representation : 0 ≤ Real.log (1 + ‖Λ.g₂‖) := Real.log_nonneg (by linarith [norm_nonneg Λ.g₂])
  have hn := (Complex.norm_le_abs_re_add_abs_im (Λ.ω₂ / Λ.ω₁)).trans
    (add_le_add_left h_main_bound.2 |(Λ.ω₂ / Λ.ω₁).im|)
  rcases lt_or_ge |(Λ.ω₂ / Λ.ω₁).im| 1 with hy | hy
  · linarith
  · have := period_ratio_imag_bound hS hD hT hW hP Λ hΔ hy
    nlinarith [Real.pi_gt_three]

end valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_torsion_height_bounds
