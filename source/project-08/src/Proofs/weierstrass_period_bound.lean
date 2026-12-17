module

public import Proofs.torsion_height_diophantine

@[expose] public section

namespace valuation_height_bounds_4.diophantine_approximation_and_torsion

open WeierstrassCurve

private theorem weierstrass_curve_period_pos {W : WeierstrassCurve ℂ} (hΔ : W.Δ ≠ 0) : 0 < curve_invariant_max_norm W := by
  rcases eq_or_ne W.c₄ 0 with h₄ | h₄
  · have h₆ : W.c₆ ≠ 0 := by
      rintro h₆
      apply hΔ
      have h := W.c_relation
      rw [h₄, h₆] at h
      simpa using h
    exact lt_max_of_lt_right (pow_pos (norm_pos_iff.2 h₆) 2)
  · exact lt_max_of_lt_left (pow_pos (norm_pos_iff.2 h₄) 3)

private theorem weierstrass_curve_period_bound {W : WeierstrassCurve ℂ} (hΔ : W.Δ ≠ 0) :
    curve_invariant_max_norm W ≤ 1729 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖W.Δ‖ := by
  have hM : 1 ≤ max 1 ‖W.c₄ ^ 3 / W.Δ‖ := le_max_left _ _
  have hD : 0 ≤ ‖W.Δ‖ := norm_nonneg _
  have h₄ : ‖W.c₄‖ ^ 3 ≤ max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖W.Δ‖ := by
    have h : ‖W.c₄‖ ^ 3 = ‖W.c₄ ^ 3 / W.Δ‖ * ‖W.Δ‖ := by
      rw [← norm_pow, ← norm_mul, div_mul_cancel₀ _ hΔ]
    rw [h]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hD
  have h₆ : ‖W.c₆‖ ^ 2 ≤ ‖W.c₄‖ ^ 3 + 1728 * ‖W.Δ‖ := by
    have h : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by linear_combination W.c_relation
    calc ‖W.c₆‖ ^ 2 = ‖W.c₄ ^ 3 - 1728 * W.Δ‖ := by rw [← norm_pow, h]
      _ ≤ ‖W.c₄ ^ 3‖ + ‖1728 * W.Δ‖ := norm_sub_le _ _
      _ = ‖W.c₄‖ ^ 3 + 1728 * ‖W.Δ‖ := by rw [norm_pow, norm_mul]; norm_num
  have h_det_eq_d : ‖W.Δ‖ ≤ max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖W.Δ‖ := le_mul_of_one_le_left hD hM
  exact max_le (by nlinarith) (by nlinarith)

theorem main_implication_2_holds : main_implication_2_diophantine_approximation_and_torsion := by
  intro hU hR hC₀ h_transfer_property W p T hΔ hp hp3 hT
  obtain ⟨L, hL⟩ := hU W hΔ
  obtain ⟨L', h_proj_eq, hL'⟩ := hR W L p T hΔ hL hp hp3 hT
  have hS := weierstrass_curve_period_pos hΔ
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have ha : 0 < curve_invariant_max_norm W ^ (-(1 / 12 : ℝ)) := Real.rpow_pos_of_pos hS _
  have norm_pow_cancel : (curve_invariant_max_norm W ^ (-(1 / 12 : ℝ))) ^ 12 = (curve_invariant_max_norm W)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS.le]
    norm_num [Real.rpow_neg_one]
  have h_rho_short : ∀ ω ∈ L'.lattice, ω ≠ 0 → curve_invariant_max_norm W ^ (-(1 / 12 : ℝ)) / p ≤ ‖ω‖ := by
    intro ω hω h_orthogonal_nilpotent
    have h := h_transfer_property W L hL _ (h_proj_eq ω hω) (mul_ne_zero (by exact_mod_cast hp.ne_zero) h_orthogonal_nilpotent)
    rw [norm_mul, Complex.norm_natCast] at h
    rw [div_le_iff₀ hp0]
    linarith
  have hdisc : ‖weierstrass_discriminant_valuation_height_bounds_5 L'‖ ≤ (exponent_51 : ℝ) * (p : ℝ) ^ 12 * curve_invariant_max_norm W :=
    calc ‖weierstrass_discriminant_valuation_height_bounds_5 L'‖
        ≤ (exponent_51 : ℝ) / (curve_invariant_max_norm W ^ (-(1 / 12 : ℝ)) / p) ^ 12 :=
          hC₀ L' _ (div_pos ha hp0) h_rho_short
      _ = (exponent_51 : ℝ) * (p : ℝ) ^ 12 * curve_invariant_max_norm W := by
          rw [div_pow, norm_pow_cancel, div_div_eq_mul_div, div_inv_eq_mul]
  have hconst : 1729 * (exponent_51 : ℝ) ≤ two_pow_62 := by
    norm_num [exponent_51, two_pow_62]
  have h_delta_abs_pos : 0 < ‖W.Δ‖ := norm_pos_iff.2 hΔ
  have h : 1 * ‖W.Δ‖ ≤ (two_pow_62 : ℝ) * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ *
      ‖division_polynomial_product W p T‖ * ‖W.Δ‖ :=
    calc 1 * ‖W.Δ‖ = ‖weierstrass_discriminant_valuation_height_bounds_5 L'‖ * ‖division_polynomial_product W p T‖ := by
          rw [one_mul, ← norm_mul, hL']
      _ ≤ (exponent_51 : ℝ) * (p : ℝ) ^ 12 * curve_invariant_max_norm W * ‖division_polynomial_product W p T‖ := by gcongr
      _ ≤ (exponent_51 : ℝ) * (p : ℝ) ^ 12 * (1729 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖W.Δ‖) *
          ‖division_polynomial_product W p T‖ := by gcongr; exact weierstrass_curve_period_bound hΔ
      _ = 1729 * (exponent_51 : ℝ) * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ *
          ‖division_polynomial_product W p T‖ * ‖W.Δ‖ := by ring
      _ ≤ _ := by gcongr
  exact le_of_mul_le_mul_right h h_delta_abs_pos

end valuation_height_bounds_4.diophantine_approximation_and_torsion
