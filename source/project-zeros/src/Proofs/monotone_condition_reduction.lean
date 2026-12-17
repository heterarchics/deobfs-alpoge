module

public import Proofs.admissible_parameters

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.monotone_condition_reduction

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair

theorem monotone_upper_monotone_condition_reduction {ω : prime_weight_structure} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.frame_prop_condition Y ζ) (hζ : ζ ≤ ζ') : ω.frame_prop_condition Y ζ' := by
  intro P hP
  obtain ⟨h1, h2⟩ := h P hP
  refine ⟨h1, h2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg Y)

theorem condition_reduction_to_smaller_exponent {c c' : ℕ} (hc : 2 * c' + 10 ≤ c) {Θ : ℝ} {sc : sieve_parameter_context} {h η : ℝ} {M : ℕ}
    (hE : filter_condition_structure c Θ sc h η M) {t : ℝ≥0} (ht : sc.T ^ c ≤ (t : ℝ)) (h_log_height_bound : (t : ℝ) ≤ h) :
    filter_condition_structure c' Θ sc h η M ∧ sc.T ^ c' ≤ (t : ℝ) ∧ ((t : ℝ) * sc.G * sc.T) ^ c' ≤ sc.ω.Λ ∧
      sc.e ≤ (sc.T ^ c')⁻¹ ∧ sc.T ^ 10 ≤ (t : ℝ) ∧ 1 ≤ t := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  have analytic_approx : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hcc : c' ≤ c := by omega
  have eval_sum_result : 10 ≤ c := by omega
  have h_continuous_3 : sc.T ^ c' ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx hcc
  have h_weight_bound_12 : 1 ≤ sc.T ^ c := one_le_pow₀ analytic_approx
  have norm_le_one_2 : 1 ≤ h := h_weight_bound_12.trans hE.t_upper_bound
  have h_mem_t : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
  have wronskian_valuation_bounds_2 : 1 ≤ sc.G := analytic_approx.trans sc.t_upper_bound
  have hΘ : 1 ≤ Θ := by
    have h3 : Real.exp 1 ≤ sc.T := by
      have he := Real.exp_one_lt_d9
      norm_num at he
      have h_bound_51 : (3 : ℝ) ≤ sc.T :=
        le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT
      exact le_of_lt (lt_of_lt_of_le (he.trans (by norm_num)) h_bound_51)
    have nonvanishing_log_representation : (1 : ℝ) ≤ Real.log sc.T :=
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 1) h3
    exact nonvanishing_log_representation.trans hE.base_log_T_leq_log_hT
  have h_inv_pow_anti : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) h_continuous_3
  have hcR : -(c : ℝ) ≤ -(c' : ℝ) := by
    have : (c' : ℝ) ≤ c := by exact_mod_cast hcc
    linarith
  have h_infimum_bound_2 : filter_condition_structure c' Θ sc h η M :=
    { main_hypothesis_implies_conclusion_main_hypothesis_bundle := hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle
      linear_log_cubic_bound := hE.linear_log_cubic_bound.trans h_inv_pow_anti
      h_inv_le_tau := hE.h_inv_le_tau
      lower_endpoint_bound := (pow_le_pow_right₀ h_mem_t hcc).trans hE.lower_endpoint_bound
      scale_bound := (pow_le_pow_right₀ h_mem_t hcc).trans hE.scale_bound
      lo_is_nat_floor := hE.lo_is_nat_floor
      thin := monotone_upper_monotone_condition_reduction hE.thin h_inv_pow_anti
      Y_sandwich_bound := hE.Y_sandwich_bound
      threshold_bound_5 := (pow_le_pow_right₀ h_mem_t hcc).trans hE.threshold_bound_5
      theta_power_bound_5 := (pow_le_pow_right₀ hΘ hcc).trans hE.theta_power_bound_5
      t_upper_bound := h_continuous_3.trans hE.t_upper_bound
      size_le_t_pow := hE.size_le_t_pow
      h_eta_pos_4 := hE.h_eta_pos_4
      eta_bound_7 := hE.eta_bound_7.trans (Real.rpow_le_rpow_of_exponent_le hΘ hcR)
      base_log_T_leq_log_hT := hE.base_log_T_leq_log_hT
      log_y_bound_3 := hE.log_y_bound_3
      h_log_bound_137 := hE.h_log_bound_137
      eta_lower_bound_2 := hE.eta_lower_bound_2
      g_power_le_omega := (pow_le_pow_right₀ wronskian_valuation_bounds_2 hcc).trans hE.g_power_le_omega }
  refine ⟨h_infimum_bound_2, h_continuous_3.trans ht, ?_, hE.linear_log_cubic_bound.trans h_inv_pow_anti, (pow_le_pow_right₀ analytic_approx eval_sum_result).trans ht, ?_⟩
  · have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
    have valuation_subring_integral : (0 : ℝ) ≤ sc.T := zero_le_one.trans analytic_approx
    have h_min_spec : (0 : ℝ) ≤ sc.G := zero_le_one.trans wronskian_valuation_bounds_2
    have hm1 : 1 ≤ max (h * sc.T) sc.G := h_mem_t.trans (le_max_left _ _)
    have H_product_rule : (t : ℝ) * sc.G * sc.T ≤ max (h * sc.T) sc.G * max (h * sc.T) sc.G :=
      calc (t : ℝ) * sc.G * sc.T = ((t : ℝ) * sc.T) * sc.G := by ring
        _ ≤ (h * sc.T) * sc.G :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_log_height_bound valuation_subring_integral) h_min_spec
        _ ≤ max (h * sc.T) sc.G * max (h * sc.T) sc.G :=
          mul_le_mul (le_max_left _ _) (le_max_right _ _) h_min_spec (zero_le_one.trans hm1)
    have house_pow_le_pow_house : ((t : ℝ) * sc.G * sc.T) ^ c' ≤ max (h * sc.T) sc.G ^ c :=
      calc ((t : ℝ) * sc.G * sc.T) ^ c'
          ≤ (max (h * sc.T) sc.G * max (h * sc.T) sc.G) ^ c' :=
            pow_le_pow_left₀ (mul_nonneg (mul_nonneg height_of_finite_family_nonneg h_min_spec) valuation_subring_integral) H_product_rule c'
        _ = max (h * sc.T) sc.G ^ (2 * c') := by rw [← sq, ← pow_mul]
        _ ≤ max (h * sc.T) sc.G ^ c := pow_le_pow_right₀ hm1 (by omega)
    refine house_pow_le_pow_house.trans ?_
    rcases max_cases (h * sc.T) sc.G with ⟨h_deriv_on_ratfunc, _⟩ | ⟨h_deriv_on_ratfunc, _⟩
    · rw [h_deriv_on_ratfunc]; exact hE.scale_bound
    · rw [h_deriv_on_ratfunc]; exact hE.g_power_le_omega
  · have h1t : (1 : ℝ) ≤ t := h_weight_bound_12.trans ht
    exact_mod_cast h1t

end spectral_character_approximation.canonical_submodule_pair.monotone_condition_reduction
