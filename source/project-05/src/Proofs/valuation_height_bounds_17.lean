module
public import Proofs.height_discriminant_bounds_3

namespace valuation_height_bounds_4

private lemma nonneg_valuation_height_bounds_5_7 (A B : ℤ) : 0 ≤ log_height_bound_valuation_height_bounds_5_3 A B :=
  Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _))

private lemma fraction_upper_bound {J j₀ g d : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) (hJ₀ : J < j₀) (hg : 0 < g)
    (hd : g * (j₀ + 1) ≤ d) : 1 / d * J ≤ 1 / g := by
  have hd₀ : 0 < d := lt_of_lt_of_le (mul_pos hg (by linarith)) hd
  rw [one_div_mul_eq_div, div_le_div_iff₀ hd₀ hg, one_mul]
  calc J * g ≤ (j₀ + 1) * g := mul_le_mul_of_nonneg_right (by linarith) hg.le
    _ = g * (j₀ + 1) := mul_comm _ _
    _ ≤ d := hd

private lemma pos_valuation_height_bounds_5 (H : ℕ) : 0 < bounded_add_order H := by
  unfold bounded_add_order
  positivity

public theorem main_conclusion_prop_b : conclusion_prop_a := by
  intro K h_intro_vars h_step_bound
  obtain ⟨hc, h_vanishing_graded⟩ := h_intro_vars
  have hL : (0 : ℝ) < (scaled_sum_bound_valuation_height_bounds_5 : ℝ) := one_div_pos.mp hc
  have log_ratio_nonneg : scaled_sum_bound_valuation_height_bounds_5 ≤ combined_bound_valuation_height_bounds_5_2 K := le_max_left _ _
  have h_weighted_bound_4 : bounded_add_order (multiplicity_bound_valuation_height_bounds_5 K) * (multiplicity_bound_valuation_height_bounds_5 K + 1) ≤ combined_bound_valuation_height_bounds_5_2 K :=
    le_max_right scaled_sum_bound_valuation_height_bounds_5 (composite_bound_K K)
  have h_scaled_sum_le_combined : (scaled_sum_bound_valuation_height_bounds_5 : ℝ) ≤ (combined_bound_valuation_height_bounds_5_2 K : ℝ) := by exact_mod_cast log_ratio_nonneg
  have h_multiplicity_bound_4 : (bounded_add_order (multiplicity_bound_valuation_height_bounds_5 K) : ℝ) * ((multiplicity_bound_valuation_height_bounds_5 K : ℝ) + 1) ≤
      (combined_bound_valuation_height_bounds_5_2 K : ℝ) := by exact_mod_cast h_weighted_bound_4
  have hD : (0 : ℝ) < (combined_bound_valuation_height_bounds_5_2 K : ℝ) := hL.trans_le h_scaled_sum_le_combined
  have hg : (0 : ℝ) < (bounded_add_order (multiplicity_bound_valuation_height_bounds_5 K) : ℝ) := by
    exact_mod_cast pos_valuation_height_bounds_5 (multiplicity_bound_valuation_height_bounds_5 K)
  unfold bound_function_1
  refine ⟨one_div_pos.mpr hD, fun A B hΔ h_main_bound_2 P hP ↦ ?_⟩
  have left_kernel_of_one_minus_eps := nonneg_valuation_height_bounds_5_7 A B
  by_cases h_det_norm_lower_bound : (multiplicity_bound_valuation_height_bounds_5 K : ℝ) ≤ log_height_bound_valuation_height_bounds_5_3 A B
  · calc 1 / (combined_bound_valuation_height_bounds_5_2 K : ℝ) * log_height_bound_valuation_height_bounds_5_3 A B ≤ 1 / (scaled_sum_bound_valuation_height_bounds_5 : ℝ) * log_height_bound_valuation_height_bounds_5_3 A B :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hL h_scaled_sum_le_combined) left_kernel_of_one_minus_eps
      _ ≤ canonical_height_valuation_height_bounds_5_3 P := h_vanishing_graded A B hΔ h_main_bound_2 h_det_norm_lower_bound P hP
  · rw [not_le] at h_det_norm_lower_bound
    exact (fraction_upper_bound left_kernel_of_one_minus_eps h_det_norm_lower_bound hg h_multiplicity_bound_4).trans
      (h_step_bound A B hΔ (multiplicity_bound_valuation_height_bounds_5 K) h_det_norm_lower_bound.le P hP)

end valuation_height_bounds_4
