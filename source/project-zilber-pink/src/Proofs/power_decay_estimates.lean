module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.power_decay_estimates


theorem power_decay_inequality_power_decay_estimates {linear_combination_map_modular_lift_approximations T β Q : ℝ} (hT : 100 ≤ linear_combination_map_modular_lift_approximations) (h_indep_family_2 : T = linear_combination_map_modular_lift_approximations ^ 30) (hβ : 0 < β) (h_log_height_nonneg_2 : 0 ≤ Q) (hQ : Q ≤ T) :
    Q * (20 * β * T ^ (-20 : ℤ)) ≤ β * linear_combination_map_modular_lift_approximations ^ (-140 : ℤ) := by
  have height_of_finite_family_nonneg : 0 < linear_combination_map_modular_lift_approximations := by linarith
  have h1 : (1 : ℝ) ≤ linear_combination_map_modular_lift_approximations := by linarith
  have e1 : T ^ (-20 : ℤ) = (linear_combination_map_modular_lift_approximations ^ 600)⁻¹ := by
    rw [h_indep_family_2, ← zpow_natCast, ← zpow_mul]; norm_num
  have e2 : linear_combination_map_modular_lift_approximations ^ (-140 : ℤ) = (linear_combination_map_modular_lift_approximations ^ 140)⁻¹ := by
    rw [zpow_neg]; norm_num
  have hQ' : Q ≤ linear_combination_map_modular_lift_approximations ^ 30 := h_indep_family_2 ▸ hQ
  have h_det_norm_lower_bound : (100 : ℝ) ≤ linear_combination_map_modular_lift_approximations ^ 430 := le_trans hT (le_self_pow₀ h1 (by norm_num))
  have key : 20 * Q * linear_combination_map_modular_lift_approximations ^ 140 ≤ linear_combination_map_modular_lift_approximations ^ 600 := by
    have hs : linear_combination_map_modular_lift_approximations ^ 600 = linear_combination_map_modular_lift_approximations ^ 30 * linear_combination_map_modular_lift_approximations ^ 140 * linear_combination_map_modular_lift_approximations ^ 430 := by ring
    have hp : 0 < linear_combination_map_modular_lift_approximations ^ 140 := by positivity
    have hp2 : 0 < linear_combination_map_modular_lift_approximations ^ 30 * linear_combination_map_modular_lift_approximations ^ 140 := by positivity
    rw [hs]
    nlinarith
  rw [e1, e2, show Q * (20 * β * (linear_combination_map_modular_lift_approximations ^ 600)⁻¹) = β * (20 * Q / linear_combination_map_modular_lift_approximations ^ 600) by ring]
  gcongr
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

theorem shifted_power_decay {linear_combination_map_modular_lift_approximations T x : ℝ} (hT : 100 ≤ linear_combination_map_modular_lift_approximations) (h_indep_family_2 : T = linear_combination_map_modular_lift_approximations ^ 30) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ linear_combination_map_modular_lift_approximations ^ 6) :
    (x + 1) * T ^ (-8 : ℤ) ≤ linear_combination_map_modular_lift_approximations ^ (-200 : ℤ) := by
  have height_of_finite_family_nonneg : 0 < linear_combination_map_modular_lift_approximations := by linarith
  have h1 : (1 : ℝ) ≤ linear_combination_map_modular_lift_approximations := by linarith
  have e1 : T ^ (-8 : ℤ) = (linear_combination_map_modular_lift_approximations ^ 240)⁻¹ := by
    rw [h_indep_family_2, ← zpow_natCast, ← zpow_mul]; norm_num
  have e2 : linear_combination_map_modular_lift_approximations ^ (-200 : ℤ) = (linear_combination_map_modular_lift_approximations ^ 200)⁻¹ := by
    rw [zpow_neg]; norm_num
  have h3 : (1 : ℝ) ≤ linear_combination_map_modular_lift_approximations ^ 3 := one_le_pow₀ h1
  have hx3 : x ≤ linear_combination_map_modular_lift_approximations ^ 3 := by
    have reduction_coordinate_height_dichotomy : linear_combination_map_modular_lift_approximations ^ 6 = (linear_combination_map_modular_lift_approximations ^ 3) ^ 2 := by ring
    nlinarith
  have h_det_norm_lower_bound : (100 : ℝ) ≤ linear_combination_map_modular_lift_approximations ^ 37 := le_trans hT (le_self_pow₀ h1 (by norm_num))
  have key : (x + 1) * linear_combination_map_modular_lift_approximations ^ 200 ≤ linear_combination_map_modular_lift_approximations ^ 240 := by
    have hs : linear_combination_map_modular_lift_approximations ^ 240 = linear_combination_map_modular_lift_approximations ^ 3 * linear_combination_map_modular_lift_approximations ^ 200 * linear_combination_map_modular_lift_approximations ^ 37 := by ring
    have hp : 0 < linear_combination_map_modular_lift_approximations ^ 200 := by positivity
    have hp2 : 0 < linear_combination_map_modular_lift_approximations ^ 3 * linear_combination_map_modular_lift_approximations ^ 200 := by positivity
    rw [hs]
    nlinarith
  rw [e1, e2, ← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact key

theorem combined_power_decay {linear_combination_map_modular_lift_approximations T β shifted_family x : ℝ} (hT : 100 ≤ linear_combination_map_modular_lift_approximations) (h_indep_family_2 : T = linear_combination_map_modular_lift_approximations ^ 30) (hβ : 0 < β) (h_shifted_nonneg : 0 ≤ shifted_family)
    (effective_transfer_hyp : shifted_family ≤ β * linear_combination_map_modular_lift_approximations ^ 2) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ linear_combination_map_modular_lift_approximations ^ 6) :
    linear_combination_map_modular_lift_approximations ^ (-40 : ℤ) * shifted_family * ((x + 1) * T ^ (-8 : ℤ)) ≤ β * linear_combination_map_modular_lift_approximations ^ (-140 : ℤ) := by
  have height_of_finite_family_nonneg : 0 < linear_combination_map_modular_lift_approximations := by linarith
  have h1 : (1 : ℝ) ≤ linear_combination_map_modular_lift_approximations := by linarith
  have hn := shifted_power_decay hT h_indep_family_2 hx0 hx
  have ha : 0 ≤ (x + 1) * T ^ (-8 : ℤ) := by
    have : 0 < T := by rw [h_indep_family_2]; positivity
    positivity
  have h_k_pos_2 : linear_combination_map_modular_lift_approximations ^ (-40 : ℤ) = (linear_combination_map_modular_lift_approximations ^ 40)⁻¹ := by rw [zpow_neg]; norm_num
  have t_swap_eq : linear_combination_map_modular_lift_approximations ^ (-200 : ℤ) = (linear_combination_map_modular_lift_approximations ^ 200)⁻¹ := by rw [zpow_neg]; norm_num
  have h_zpow_neg : linear_combination_map_modular_lift_approximations ^ (-140 : ℤ) = (linear_combination_map_modular_lift_approximations ^ 140)⁻¹ := by rw [zpow_neg]; norm_num
  rw [t_swap_eq] at hn
  rw [h_k_pos_2, h_zpow_neg]
  calc (linear_combination_map_modular_lift_approximations ^ 40)⁻¹ * shifted_family * ((x + 1) * T ^ (-8 : ℤ))
      ≤ (linear_combination_map_modular_lift_approximations ^ 40)⁻¹ * (β * linear_combination_map_modular_lift_approximations ^ 2) * (linear_combination_map_modular_lift_approximations ^ 200)⁻¹ := by gcongr
    _ = β * (linear_combination_map_modular_lift_approximations ^ 238)⁻¹ := by field_simp
    _ ≤ β * (linear_combination_map_modular_lift_approximations ^ 140)⁻¹ := by
        gcongr <;> first | exact h1 | norm_num

theorem log_linear_bound_power_decay_estimates {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) : Real.log (1 + h) ≤ T ^ 2 := by
  have valuation_subring_integral : 0 < T := by linarith
  have h1 : (1 : ℝ) ≤ T := by linarith
  have p : (1 : ℝ) ≤ T ^ 62 := one_le_pow₀ h1
  have hsq : (10000 : ℝ) ≤ T ^ 2 := by nlinarith
  have h_size_bound : 1 + h ≤ T ^ 64 := by
    have q : T ^ 64 = T ^ 62 * T ^ 2 := by ring
    rw [q]
    nlinarith
  calc Real.log (1 + h) ≤ Real.log (T ^ 64) := Real.log_le_log (by linarith) h_size_bound
    _ = 64 * Real.log T := by rw [Real.log_pow]; norm_num
    _ ≤ 64 * (T - 1) := by gcongr; exact Real.log_le_sub_one_of_pos valuation_subring_integral
    _ ≤ T ^ 2 := by nlinarith

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.power_decay_estimates
