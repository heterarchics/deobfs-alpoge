module
public import Proofs.sieve_hypothesis_bundle

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.sieve_parameter_existence

open additive_combinatorics_sieve entropy_decomposition_determinant normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.main_sieve_estimate

theorem ite_equiv : ∃ c : ℕ, ∀ {sc : sieve_parameter_context} {h η β Θ : ℝ} {r M : ℕ} {k₀ : ℤ}, large_params_struct h η β r k₀ →
    canonical_submodule_pair.filter_condition_structure c Θ sc h η M → (ceiling_step_count β r : ℝ) ≤ Θ → 1 / β ≤ Θ →
    (3 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
    sc.T ≤ ((Real.toNNReal (scaled_height h * total_step_count β r) : ℝ≥0) : ℝ) ∧
    ((Real.toNNReal (scaled_height h * total_step_count β r) : ℝ≥0) : ℝ) ≤ sc.G ∧
    sc.G ^ 100 ≤ sc.ω.Λ ∧
    (((total_step_count β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) + (ceiling_step_count β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
    zmod_equidistribution_main.sieve_decay_power sc 1 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 ∧
    2 / ((Real.toNNReal (scaled_height h * total_step_count β r) : ℝ≥0) : ℝ) ≤ zmod_equidistribution_main.sieve_decay_power sc 5 ∧
    0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
  refine ⟨3000, ?_⟩
  intro sc h η β Θ r M k₀ hN hE h_right_ne_zero hβ
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have analytic_approx : 1 ≤ sc.T := by linarith
  have beta_ne_zero : 0 < β := hN.beta_pos_x
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.h_r_ge_one_2
  have ceil_plus_one_le : 1200 * (r : ℝ) ≤ (ceiling_step_count β r : ℝ) := by
    have h1 : 60 * (r : ℝ) / β ≤ (ceiling_step_count β r : ℝ) := Nat.le_ceil _
    have h2 : 1200 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ beta_ne_zero]; nlinarith [hN.beta_bound_4]
    linarith
  have hΘ : (1200 : ℝ) ≤ Θ := by linarith
  have r_le_theta : 1200 * (r : ℝ) ≤ Θ := by linarith
  have h_scaled_bound_le_threshold : Θ ^ 3000 ≤ sc.T := hE.theta_power_bound_5
  have implies_chain_step : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 3000) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (pow_nonneg (by linarith) _) h_scaled_bound_le_threshold (by norm_num)
    have h2 : (Θ ^ 3000) ^ (1 / 1000 : ℝ) = Θ ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    rw [h2] at h1; exact h1
  have theta_cubed_bound : Θ ≤ Θ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hsq : 1200 ≤ Θ ^ 2 := by nlinarith
  have mf_height_exponent_bound : 1200 * Θ ≤ Θ ^ 3 := by
    calc 1200 * Θ ≤ Θ ^ 2 * Θ := mul_le_mul_of_nonneg_right hsq (by linarith)
      _ = Θ ^ 3 := by ring
  have h_remaining_34 : Θ ≤ sc.T := le_trans (le_self_pow₀ (by linarith) (by norm_num)) h_scaled_bound_le_threshold
  have height_product_bound : sc.T ≤ h := le_trans (le_self_pow₀ analytic_approx (by norm_num)) hE.t_upper_bound
  have hρ : (total_step_count β r : ℝ) = (ceiling_step_count β r : ℝ) + 2 * r := by simp [total_step_count]
  have rho_cont_diff : (1200 : ℝ) ≤ (total_step_count β r : ℝ) := by rw [hρ]; nlinarith
  have aeval_rho_eq : (total_step_count β r : ℝ) ≤ 2 * Θ := by rw [hρ]; nlinarith
  have h_poly_coeff_nonneg : 0 ≤ scaled_height h * total_step_count β r :=
    mul_nonneg (by unfold scaled_height; linarith [hN.h_pos]) (Nat.cast_nonneg _)
  have hA : ((Real.toNNReal (scaled_height h * total_step_count β r) : ℝ≥0) : ℝ) = 7 / 5 * h * total_step_count β r := by
    rw [Real.coe_toNNReal _ h_poly_coeff_nonneg]; rfl
  have h_mem_t : 100 ≤ h * sc.T := by nlinarith
  have hG : (h * sc.T) ^ 2 ≤ sc.G :=
    le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hE.threshold_bound_5
  have subordinate_pair : sc.T ≤ sc.G := sc.t_upper_bound
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA]; nlinarith
  · rw [hA]; nlinarith
  · exact le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hE.g_power_le_omega
  · have hinv : (((total_step_count β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
      rw [NNReal.coe_inv, NNReal.coe_natCast]
      exact inv_le_one_of_one_le₀ (by linarith)
    have radius_bound_2 : ((2 * r : ℝ≥0) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    rw [radius_bound_2]; nlinarith
  · unfold zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  · rw [hA]; unfold zmod_equidistribution_main.sieve_decay_power
    have hinv : sc.T⁻¹ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    have hB : 2 * sc.T ≤ 7 / 5 * h * total_step_count β r := by nlinarith
    have hB0 : 0 < 7 / 5 * h * (total_step_count β r : ℝ) := by nlinarith
    rw [div_le_iff₀ hB0]
    calc (2 : ℝ) = sc.T⁻¹ * (2 * sc.T) := by field_simp
      _ ≤ sc.T⁻¹ * (7 / 5 * h * total_step_count β r) := mul_le_mul_of_nonneg_left hB (by positivity)
      _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) * (7 / 5 * h * total_step_count β r) := mul_le_mul_of_nonneg_right hinv hB0.le
  · unfold zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_nonneg valuation_subring_integral.le _

end spectral_character_approximation.main_sieve_estimate.sieve_parameter_existence
