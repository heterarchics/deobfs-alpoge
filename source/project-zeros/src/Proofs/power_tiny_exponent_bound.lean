module
public import Proofs.sieve_hypothesis_bundle

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.main_approximation_error_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

theorem power_tiny_exponent_bound {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) {M t : ℝ} (hM₁ : 1 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ))
    (ht : sc.T ≤ t) :
    2 / t + 2 * additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (M * sc.T ^ (-10 : ℝ)) (sc.T ^ (1 / 2000 : ℝ)) ≤ 2 * zmod_equidistribution_main.sieve_decay_power sc 8 := by
  set T := sc.T with ht_def
  have h_sc_lower_bound : (100 : ℝ) ≤ T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have omega1_relation : 0 ≤ M := by linarith
  have h_le_submodule : M ≤ T ^ (1 : ℝ) :=
    hM.trans (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num))
  have g_nonzero_tau : 0 ≤ M * T ^ (-10 : ℝ) := mul_nonneg omega1_relation (Real.rpow_nonneg valuation_subring_integral.le _)
  have hτ : M * T ^ (-10 : ℝ) ≤ T ^ (-9 : ℝ) := by
    calc M * T ^ (-10 : ℝ) ≤ T ^ (1 : ℝ) * T ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right h_le_submodule (Real.rpow_nonneg valuation_subring_integral.le _)
      _ = T ^ (-9 : ℝ) := by rw [← Real.rpow_add valuation_subring_integral]; norm_num
  have im_lower_bound_relaxation : (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) ≤ T ^ (-6 : ℝ) := by
    calc (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) ≤ (T ^ (-9 : ℝ)) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow g_nonzero_tau hτ (by norm_num)
      _ = T ^ (-27 / 4 : ℝ) := by rw [← Real.rpow_mul valuation_subring_integral.le]; norm_num
      _ ≤ T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hh : T ^ (1 / 2000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_cont_within : M * T ^ (-10 : ℝ) * T ^ (1 / 2000 : ℝ) ≤ T ^ (-6 : ℝ) := by
    calc M * T ^ (-10 : ℝ) * T ^ (1 / 2000 : ℝ) ≤ T ^ (-9 : ℝ) * T ^ (1 : ℝ) :=
          mul_le_mul hτ hh (Real.rpow_nonneg valuation_subring_integral.le _) (Real.rpow_nonneg valuation_subring_integral.le _)
      _ = T ^ (-8 : ℝ) := by rw [← Real.rpow_add valuation_subring_integral]; norm_num
      _ ≤ T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hsq : (2 * T ^ (-3 : ℝ)) ^ 2 = 4 * T ^ (-6 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (T ^ (-3 : ℝ)), ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  have hk : additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (M * T ^ (-10 : ℝ)) (T ^ (1 / 2000 : ℝ)) ≤ 2 * T ^ (-3 : ℝ) := by
    unfold additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h
    calc Real.sqrt (3 * (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4)
          + M * T ^ (-10 : ℝ) * T ^ (1 / 2000 : ℝ))
        ≤ Real.sqrt ((2 * T ^ (-3 : ℝ)) ^ 2) := by
          apply Real.sqrt_le_sqrt; rw [hsq]; linarith
      _ = 2 * T ^ (-3 : ℝ) := Real.sqrt_sq (by positivity)
  have h3 : T ^ (-3 : ℝ) ≤ T ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hinv : T ^ (-1 : ℝ) = 1 / T := by rw [Real.rpow_neg_one, one_div]
  have htT : 2 / t ≤ 2 / T := div_le_div_of_nonneg_left (by norm_num) valuation_subring_integral ht
  have hs : (3 : ℝ) ≤ T ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; rw [Real.le_sqrt (by norm_num) valuation_subring_integral.le]; linarith
  have hfin : 3 * T ^ (-1 : ℝ) ≤ T ^ (-((1 / 3 : ℝ) ^ 8)) := by
    calc 3 * T ^ (-1 : ℝ) ≤ T ^ (1 / 2 : ℝ) * T ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg valuation_subring_integral.le _)
      _ = T ^ (-1 / 2 : ℝ) := by rw [← Real.rpow_add valuation_subring_integral]; norm_num
      _ ≤ T ^ (-((1 / 3 : ℝ) ^ 8)) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_sum_bound_3 : zmod_equidistribution_main.sieve_decay_power sc 8 = T ^ (-((1 / 3 : ℝ) ^ 8)) := rfl
  rw [h_sum_bound_3]
  have : 2 / T = 2 * T ^ (-1 : ℝ) := by rw [hinv]; ring
  nlinarith [hk, h3, htT, hfin, this]

end spectral_character_approximation.main_sieve_estimate.main_approximation_error_bound
