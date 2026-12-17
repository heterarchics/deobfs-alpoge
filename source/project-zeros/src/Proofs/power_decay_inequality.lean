module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

theorem power_decay_inequality_main_existence_theorem {r_val β shifted_family nN base_u_squared : ℝ} (hT : 100 ≤ r_val) (hβ : 1 ≤ β) (effective_transfer_hyp : β ≤ shifted_family) (valuation_bound_submodule_2 : 0 ≤ nN)
    (hN : nN ≤ r_val ^ 6) (h_bound_56 : 0 ≤ base_u_squared) (hU : base_u_squared ≤ r_val ^ 6) :
    r_val ^ (-40 : ℤ) * (nN + base_u_squared) / 2 + 12 * (β * r_val ^ (-140 : ℤ)) / ((r_val ^ (-40 : ℤ)) ^ 2 * shifted_family) +
      2 * r_val ^ (-200 : ℤ) / r_val ^ (-40 : ℤ) ≤ r_val ^ (-31 : ℤ) := by
  have valuation_subring_integral : 0 < r_val := by linarith
  have analytic_approx : 1 ≤ r_val := by linarith
  have kernel_nonzero_2 : r_val ≠ 0 := valuation_subring_integral.ne'
  have h_shifted_nonneg : 0 < shifted_family := by linarith
  have hp : ∀ k : ℤ, 0 < r_val ^ k := fun k => zpow_pos valuation_subring_integral k
  have h1 : r_val ^ (-40 : ℤ) * (nN + base_u_squared) / 2 ≤ r_val ^ (-34 : ℤ) := by
    have reduction_coordinate_height_dichotomy : r_val ^ (-40 : ℤ) * r_val ^ (6 : ℕ) = r_val ^ (-34 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ kernel_nonzero_2]; norm_num
    have a := mul_le_mul_of_nonneg_left hN (hp (-40)).le
    have b := mul_le_mul_of_nonneg_left hU (hp (-40)).le
    linarith
  have h2 : 12 * (β * r_val ^ (-140 : ℤ)) / ((r_val ^ (-40 : ℤ)) ^ 2 * shifted_family) ≤ 12 * r_val ^ (-60 : ℤ) := by
    have hsq : (r_val ^ (-40 : ℤ)) ^ 2 * r_val ^ (-60 : ℤ) = r_val ^ (-140 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ kernel_nonzero_2]; norm_num
    have hq : 0 < (r_val ^ (-40 : ℤ)) ^ 2 * r_val ^ (-60 : ℤ) := by
      have := hp (-40); have := hp (-60); positivity
    have hd : 0 < (r_val ^ (-40 : ℤ)) ^ 2 * shifted_family := by
      have := hp (-40); positivity
    rw [div_le_iff₀ hd, ← hsq]
    have c := mul_le_mul_of_nonneg_left effective_transfer_hyp hq.le
    nlinarith
  have h3 : 2 * r_val ^ (-200 : ℤ) / r_val ^ (-40 : ℤ) = 2 * r_val ^ (-160 : ℤ) := by
    rw [div_eq_iff (hp _).ne', mul_assoc, ← zpow_add₀ kernel_nonzero_2]; norm_num
  have h_div_le_self : r_val ^ (-60 : ℤ) ≤ r_val ^ (-34 : ℤ) := zpow_le_zpow_right₀ analytic_approx (by norm_num)
  have zpow_neg_le : r_val ^ (-160 : ℤ) ≤ r_val ^ (-34 : ℤ) := zpow_le_zpow_right₀ analytic_approx (by norm_num)
  have h31 : r_val ^ (3 : ℕ) * r_val ^ (-34 : ℤ) = r_val ^ (-31 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ kernel_nonzero_2]; norm_num
  have hc : (100 : ℝ) ^ 3 ≤ r_val ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
  have h_pow_le_6 : (15 : ℝ) ≤ r_val ^ 3 := by linarith
  have d := mul_le_mul_of_nonneg_right h_pow_le_6 (hp (-34)).le
  linarith

theorem exp_lower_bound_main_existence_theorem {r_val η β : ℝ} (hT : 0 < r_val) (hη : r_val⁻¹ ≤ η) (eta_le_one : η ≤ 1) (hβ : 0 ≤ β) :
    β / (2 * r_val) ≤ (1 - Real.exp (-η)) * β := by
  have h_cc_nonzero : 0 < η := lt_of_lt_of_le (inv_pos.mpr hT) hη
  have hE : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
  have hinv : (Real.exp η)⁻¹ ≤ (1 + η)⁻¹ := inv_anti₀ (by linarith) hE
  have hk : (1 + η)⁻¹ ≤ 1 - η / 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
  have hc : r_val⁻¹ / 2 ≤ 1 - Real.exp (-η) := by
    rw [Real.exp_neg]; linarith
  have he : β / (2 * r_val) = (r_val⁻¹ / 2) * β := by
    rw [div_eq_mul_inv, mul_inv]; ring
  rw [he]
  exact mul_le_mul_of_nonneg_right hc hβ

theorem double_neg31_le_neg30 {r_val : ℝ} (hT : 2 ≤ r_val) : 2 * r_val ^ (-31 : ℤ) ≤ r_val ^ (-30 : ℤ) := by
  have valuation_subring_integral : 0 < r_val := by linarith
  have h : r_val ^ (-30 : ℤ) = r_val ^ (-31 : ℤ) * r_val := by
    rw [← zpow_add_one₀ valuation_subring_integral.ne']; norm_num
  have hp := zpow_pos valuation_subring_integral (-31 : ℤ)
  rw [h]; nlinarith

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
