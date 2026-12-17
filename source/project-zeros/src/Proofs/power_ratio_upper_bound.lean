module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace spectral_character_approximation.power_ratio_and_upper_bounds

theorem power_ratio_bound_power_ratio_and_upper_bounds {x : ℝ} (hx : 1 ≤ x) {k m : ℕ} (final_assembly_result : k ≤ m) : x ^ k * (x ^ m)⁻¹ ≤ 1 := by
  have hm : 0 < x ^ m := pow_pos (by linarith) m
  rw [← div_eq_mul_inv, div_le_one hm]
  exact pow_le_pow_right₀ hx final_assembly_result

theorem upper_bound_on_S {S D log_sqrt_q G h x I a₀ μ theta_shifted_by_characteristic good_subring_structure c₁ c₂ c₃ c₄ : ℝ} (hh : 1 ≤ h) (hI : 1 ≤ I) (hQ : 0 ≤ log_sqrt_q)
    (hx : (99 + 18 * log_sqrt_q) ^ 2 ≤ x) (ha₀ : a₀ = h * x) (hμ : μ ≤ h)
    (height_product_bound_height_invariance_and_dependence : theta_shifted_by_characteristic + good_subring_structure ≤ D + I * h + h / x + h / x + 2 * μ) (hc : S - c₁ - c₃ ≤ theta_shifted_by_characteristic)
    (hq : log_sqrt_q * (G - c₂) - c₄ ≤ good_subring_structure) (h₁ : c₁ ≤ 6 * I * h) (h₂ : c₂ ≤ 6 * I * h)
    (h₃₄ : c₃ + c₄ ≤ 22 * I * h) :
    S ≤ D - log_sqrt_q * G + I * a₀ / (3 * Real.sqrt x) := by
  have h_iterate_bound_9 : 0 < 99 + 18 * log_sqrt_q := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hx1 : 1 ≤ x := le_trans (by nlinarith) hx
  have hs : 99 + 18 * log_sqrt_q ≤ Real.sqrt x := by
    have := Real.sqrt_le_sqrt hx
    rwa [Real.sqrt_sq h_iterate_bound_9.le] at this
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have he : I * a₀ / (3 * Real.sqrt x) = I * h * Real.sqrt x / 3 := by
    rw [ha₀, div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination (-3 * I * h) * hsq
  have hhx : h / x ≤ h := div_le_self (by linarith) hx1
  have h_remaining_3 : h ≤ I * h := by nlinarith
  have h_nonneg_32 : 0 ≤ I * h := by positivity
  have norm_inv_two_rat_le_one : log_sqrt_q * c₂ ≤ log_sqrt_q * (6 * I * h) := mul_le_mul_of_nonneg_left h₂ hQ
  have key : I * h * (33 + 6 * log_sqrt_q) ≤ I * h * Real.sqrt x / 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hs h_nonneg_32]
  rw [he]
  linarith

end spectral_character_approximation.power_ratio_and_upper_bounds
