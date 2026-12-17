module
public import Proofs.composite_bound_functions
public import Proofs.sigma_eta_series_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm
open eta_series_power_series EisensteinSeries ModularForm

theorem main_result_alternative_conjecture_statement : alternative_conjecture_statement_valuation_height_bounds_5 := by
  refine ⟨![fun q => eta_series_sum 3 240 q ^ 3, fun q => eta_series_sum 5 (-504) q ^ 2],
    ![fun n => PowerSeries.coeff n (sigma_power_series_eta_series_power_series 3 240 ^ 3),
      fun n => PowerSeries.coeff n (sigma_power_series_eta_series_power_series 5 (-504) ^ 2)], ?_, ?_, ?_, ?_⟩
  · intro i q hq
    fin_cases i
    · exact eta_series_pow_has_sum (k := 3) (by norm_num) 240 3 hq
    · exact eta_series_pow_has_sum (k := 5) (by norm_num) (-504) 2 hq
  · intro i γ τ
    fin_cases i
    · change eta_series_sum 3 240 _ ^ 3 = _ * eta_series_sum 3 240 _ ^ 3
      rw [eta_series_k3_A240_eq_E4, eta_series_k3_A240_eq_E4, modular_form_transform E₄ γ τ]
      ring
    · change eta_series_sum 5 (-504) _ ^ 2 = _ * eta_series_sum 5 (-504) _ ^ 2
      rw [eta_series_k5_A504_eq_E6, eta_series_k5_A504_eq_E6, modular_form_transform E₆ γ τ]
      ring
  · intro i Y hY h_r_bound_le_qy q hq
    fin_cases i
    · refine (eta_series_power_norm_bound (k := 3) (by norm_num) 240 (m := 3) (by norm_num) hY h_r_bound_le_qy
        hq).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      unfold constant_x
      push_cast
      norm_num [Nat.factorial]
    · refine (eta_series_power_norm_bound (k := 5) (by norm_num) (-504) (m := 2) (by norm_num) hY h_r_bound_le_qy
        hq).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      unfold constant_x
      push_cast
      norm_num [Nat.factorial]
  · intro D c hc
    refine countable_zero_set_of_homogeneous_combination (u0 := fun q => eta_series_sum 3 240 q ^ 3)
      (u1 := fun q => eta_series_sum 5 (-504) q ^ 2) ?_ (fun r => ?_) D c hc
    · refine nonzero_analytic_zeros_countable
        (a := fun n => ((PowerSeries.coeff n (sigma_power_series_eta_series_power_series 5 (-504) ^ 2) : ℤ) : ℂ))
        (fun h => ?_) fun q hq => eta_series_pow_has_sum (k := 5) (by norm_num) (-504) 2 hq
      have h0 := congrFun h 0
      simp [eta_series_pow_constant_coeff_one] at h0
    · refine nonzero_analytic_zeros_countable
        (a := fun n => ((PowerSeries.coeff n (sigma_power_series_eta_series_power_series 3 240 ^ 3) : ℤ) : ℂ) -
          r * ((PowerSeries.coeff n (sigma_power_series_eta_series_power_series 5 (-504) ^ 2) : ℤ) : ℂ))
        (fun h => ?_) fun q hq => ?_
      · have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp only [eta_series_pow_constant_coeff_one, eta_series_pow_linear_coeff, Pi.zero_apply] at h0 h1
        push_cast at h0 h1
        have hr : r = 1 := by linear_combination -h0
        rw [hr] at h1
        norm_num at h1
      · convert (eta_series_pow_has_sum (k := 3) (by norm_num) 240 3 hq).sub
          ((eta_series_pow_has_sum (k := 5) (by norm_num) (-504) 2 hq).mul_left r) using 1
        ext n
        ring

end valuation_height_bounds_4
