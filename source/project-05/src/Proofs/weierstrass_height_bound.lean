module
public import Proofs.faltings_height_weierstrass

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds NumberField Real Module

private lemma weierstrass_height_upper_bound (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0) :
    curve_invariant_max_norm W ≤ 1729 * ‖W.Δ‖ * max 1 ‖W.c₄ ^ 3 / W.Δ‖ := by
  have h_bound_sq : 0 < ‖W.Δ‖ := norm_pos_iff.mpr hΔ
  have hj : ‖W.c₄ ^ 3 / W.Δ‖ * ‖W.Δ‖ = ‖W.c₄‖ ^ 3 := by
    rw [norm_div, norm_pow, div_mul_cancel₀ _ h_bound_sq.ne']
  have h1 : (1 : ℝ) ≤ max 1 ‖W.c₄ ^ 3 / W.Δ‖ := le_max_left _ _
  have h2 : ‖W.c₄ ^ 3 / W.Δ‖ ≤ max 1 ‖W.c₄ ^ 3 / W.Δ‖ := le_max_right _ _
  have reduction_coordinate_height_dichotomy : ‖W.c₆‖ ^ 2 ≤ ‖W.c₄‖ ^ 3 + 1728 * ‖W.Δ‖ := by
    have hc : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by linear_combination W.c_relation
    calc ‖W.c₆‖ ^ 2 = ‖W.c₄ ^ 3 - 1728 * W.Δ‖ := by rw [← norm_pow, hc]
      _ ≤ ‖W.c₄ ^ 3‖ + ‖(1728 : ℂ) * W.Δ‖ := norm_sub_le _ _
      _ = ‖W.c₄‖ ^ 3 + 1728 * ‖W.Δ‖ := by
        rw [norm_pow, norm_mul]
        norm_num
  unfold curve_invariant_max_norm
  apply max_le
  · nlinarith
  · nlinarith

private lemma weierstrass_height_positivity (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0) : 0 < curve_invariant_max_norm W := by
  by_contra! h
  have h4 : W.c₄ = 0 := norm_eq_zero.mp <| (pow_eq_zero_iff three_ne_zero).mp <|
    le_antisymm ((le_max_left _ _).trans h) (by positivity)
  have reduction_coordinate_height_dichotomy : W.c₆ = 0 := norm_eq_zero.mp <| (pow_eq_zero_iff two_ne_zero).mp <|
    le_antisymm ((le_max_right _ _).trans h) (by positivity)
  have hc := W.c_relation
  rw [h4, reduction_coordinate_height_dichotomy] at hc
  exact hΔ (by simpa using hc)

private lemma weierstrass_log_inequality (hA : archimedean_height_power_inequality) (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0) :
    -log (‖W.Δ‖ * complex_archimedean_height_factor W ^ 6) ≤ log (max 1 ‖W.c₄ ^ 3 / W.Δ‖) + log 1729 := by
  have hS := weierstrass_height_positivity W hΔ
  have h_bound_sq : 0 < ‖W.Δ‖ := norm_pos_iff.mpr hΔ
  have ideal_restriction_norm_bound := hA W hΔ
  have hr : 0 < curve_invariant_max_norm W ^ (-(1 / 6 : ℝ)) := rpow_pos_of_pos hS _
  have reduction_coordinate_height_dichotomy : (curve_invariant_max_norm W ^ (-(1 / 6 : ℝ))) ^ 6 = (curve_invariant_max_norm W)⁻¹ := by
    rw [← rpow_mul_natCast hS.le, ← rpow_neg_one]
    norm_num
  have house_pow_le_pow_house : (curve_invariant_max_norm W)⁻¹ ≤ complex_archimedean_height_factor W ^ 6 := by
    rw [← reduction_coordinate_height_dichotomy]
    exact pow_le_pow_left₀ hr.le ideal_restriction_norm_bound 6
  have hq : 0 < ‖W.Δ‖ * (curve_invariant_max_norm W)⁻¹ := mul_pos h_bound_sq (inv_pos.mpr hS)
  have hm : (0 : ℝ) < max 1 ‖W.c₄ ^ 3 / W.Δ‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hle : -log (‖W.Δ‖ * complex_archimedean_height_factor W ^ 6) ≤ -log (‖W.Δ‖ * (curve_invariant_max_norm W)⁻¹) := by
    apply neg_le_neg
    exact log_le_log hq (mul_le_mul_of_nonneg_left house_pow_le_pow_house h_bound_sq.le)
  have hsize : curve_invariant_max_norm W * (‖W.Δ‖)⁻¹ ≤ max 1 ‖W.c₄ ^ 3 / W.Δ‖ * 1729 := by
    rw [mul_inv_le_iff₀ h_bound_sq]
    linarith [weierstrass_height_upper_bound W hΔ]
  calc -log (‖W.Δ‖ * complex_archimedean_height_factor W ^ 6) ≤ -log (‖W.Δ‖ * (curve_invariant_max_norm W)⁻¹) := hle
    _ = log (curve_invariant_max_norm W * (‖W.Δ‖)⁻¹) := by
      rw [← log_inv, mul_inv, inv_inv, mul_comm]
    _ ≤ log (max 1 ‖W.c₄ ^ 3 / W.Δ‖ * 1729) :=
      log_le_log (mul_pos hS (inv_pos.mpr h_bound_sq)) hsize
    _ = log (max 1 ‖W.c₄ ^ 3 / W.Δ‖) + log 1729 := log_mul hm.ne' (by norm_num)

theorem weierstrass_conjecture_a_implies_b_instance : conjecture_a_implies_b_valuation_height_bounds_5_3 := by
  intro hA F _ _ W hΔ
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hcard : (Fintype.card (F →+* ℂ) : ℝ) = finrank ℚ F := by
    exact_mod_cast NumberField.Embeddings.card F ℂ
  have hloc : ∀ σ : F →+* ℂ, -log (‖σ W.Δ‖ * complex_archimedean_height_factor (W.map σ) ^ 6) ≤
      log (max 1 ‖σ (j_invariant_variant W)‖) + log 1729 := by
    intro σ
    have delta_ne_zero_3 : (W.map σ).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero σ).mpr hΔ
    have key := weierstrass_log_inequality hA (W.map σ) delta_ne_zero_3
    have hj : σ (j_invariant_variant W) = (W.map σ).c₄ ^ 3 / (W.map σ).Δ := by
      simp [j_invariant_variant, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]
    rw [hj, ← WeierstrassCurve.map_Δ]
    exact key
  have hsum : -(∑ σ : F →+* ℂ, log (‖σ W.Δ‖ * complex_archimedean_height_factor (W.map σ) ^ 6)) ≤
      (∑ σ : F →+* ℂ, log (max 1 ‖σ (j_invariant_variant W)‖)) + finrank ℚ F * log 1729 := by
    rw [← Finset.sum_neg_distrib, ← hcard, ← nsmul_eq_mul, ← Finset.card_univ,
      ← Finset.sum_const, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ => hloc σ
  unfold faltings_height_valuation_height_bounds_5_2 faltings_height_valuation_height_bounds_5_3
  have log_height_division_bound : -(∑ σ : F →+* ℂ, log (‖σ W.Δ‖ * complex_archimedean_height_factor (W.map σ) ^ 6)) / finrank ℚ F ≤
      (∑ σ : F →+* ℂ, log (max 1 ‖σ (j_invariant_variant W)‖)) / finrank ℚ F + log 1729 := by
    rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
    linarith
  rw [neg_div] at log_height_division_bound
  linarith

end valuation_height_bounds_4

