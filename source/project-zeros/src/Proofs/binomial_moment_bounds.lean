module

public import Proofs.threshold_sieve_construction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds.approximation_structure_and_tower_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem binomial_ratio_identities {m k d : ℕ} (factorial_divisibility_preservation : k + (d + 1) = m) :
    threshold_ratio m k ≤ 1 ∧ ((m - k : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) * threshold_ratio m k ∧
      ((4 * m + k : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) * (1 - threshold_ratio m k) := by
  have hm : (0 : ℝ≥0) < 5 * m := mul_pos (by norm_num) (by exact_mod_cast (by omega : 0 < m))
  have h2 : ((m - k : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) * threshold_ratio m k := by
    unfold threshold_ratio
    first
    | (rw [mul_div_assoc', mul_div_cancel_left₀ _ hm.ne'])
    | (field_simp)
    | (rw [mul_div_cancel₀ _ hm.ne'])
  refine ⟨?_, h2, ?_⟩
  · unfold threshold_ratio
    rw [div_le_one hm]
    exact_mod_cast (by omega : m - k ≤ 5 * m)
  · rw [mul_tsub, mul_one, ← h2]
    refine eq_tsub_of_add_eq ?_
    have h4 : 4 * m + k + (m - k) = 5 * m := by omega
    exact_mod_cast h4

theorem moment_six_bounds {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) :
    zmod_equidistribution_main.sieve_decay_power sc 5 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 ∧ 2 / sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 6 ∧ 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := by
  obtain ⟨field_descent_to_polynomial, -, -⟩ := hT
  have cumulative_implication : (4 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (4 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) field_descent_to_polynomial
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) cumulative_implication
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  unfold zmod_equidistribution_main.sieve_decay_power
  refine ⟨Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num), ?_, Real.rpow_nonneg valuation_subring_integral.le _⟩
  have hs : (2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) (by linarith only [cumulative_implication])).2 (by linarith only [cumulative_implication])
  have h1 : (2 : ℝ) ≤ sc.T ^ (1 - (1 / 3 : ℝ) ^ 6) :=
    le_trans hs (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num))
  have h2 : sc.T ^ (-((1 / 3 : ℝ) ^ 6)) = sc.T ^ (1 - (1 / 3 : ℝ) ^ 6) / sc.T := by
    rw [← Real.rpow_sub_one valuation_subring_integral.ne']
    congr 1
    ring
  rw [h2]
  exact div_le_div_of_nonneg_right h1 valuation_subring_integral.le

end spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds.approximation_structure_and_tower_bounds
