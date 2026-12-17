module

public import Proofs.sieve_equidistribution_estimate

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_equidistribution

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem lower_bound_T_pow_one_over_1100 {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) : (200 : ℝ) ≤ sc.T ^ (1 / 1100 : ℝ) := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := eval2_homogeneous_scaling_compatible_embedding_lifting.1
  have h1 : (200 : ℝ) ^ 1100 ≤ sc.T := by
    calc (200 : ℝ) ^ 1100 ≤ (10 ^ 3) ^ 1100 := pow_le_pow_left₀ (by norm_num) (by norm_num) 1100
      _ = 10 ^ 3300 := by rw [← pow_mul]
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ sc.T := hT
  have h2 : ((200 : ℝ) ^ 1100) ^ (1 / 1100 : ℝ) = 200 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  calc (200 : ℝ) = ((200 : ℝ) ^ 1100) ^ (1 / 1100 : ℝ) := h2.symm
    _ ≤ sc.T ^ (1 / 1100 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)

theorem monotone_neg_power_inequality {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) {a b : ℝ} (hab : 1 / 1100 ≤ b - a) :
    200 * sc.T ^ (-b) ≤ sc.T ^ (-a) := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) eval2_homogeneous_scaling_compatible_embedding_lifting.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h1 : (200 : ℝ) ≤ sc.T ^ (b - a) :=
    (lower_bound_T_pow_one_over_1100 eval2_homogeneous_scaling_compatible_embedding_lifting).trans (Real.rpow_le_rpow_of_exponent_le analytic_approx hab)
  have h2 : sc.T ^ (-a) = sc.T ^ (b - a) * sc.T ^ (-b) := by
    rw [← Real.rpow_add valuation_subring_integral]
    congr 1
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg valuation_subring_integral.le _)

theorem auxiliary_expression_equals_decay_power {sc : sieve_parameter_context} (k : ℕ) : zmod_equidistribution_main.sieve_decay_power sc k = sc.T ^ (-((1 / 3 : ℝ) ^ k)) := rfl

theorem chain_of_inequalities_approximation_bounds_3 {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) :
    sc.T ^ (1 / 1000 : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 5 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 / 200 ∧ 1 / sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 6 / 200 ∧
      zmod_equidistribution_main.sieve_decay_power sc 6 ≤ zmod_equidistribution_main.sieve_decay_power sc 7 / 200 ∧ zmod_equidistribution_main.sieve_decay_power sc 1 ≤ zmod_equidistribution_main.sieve_decay_power sc 7 / 200 ∧
      1 / sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 7 / 200 ∧ zmod_equidistribution_main.sieve_decay_power sc 6 ≤ 1 / 8 := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) eval2_homogeneous_scaling_compatible_embedding_lifting.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have hinv : 1 / sc.T = sc.T ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one, one_div]
  have bounded_height_and_index_main_implication : sc.T ^ (1 / 1000 : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 5 = sc.T ^ (-(757 / 243000 : ℝ)) := by
    rw [auxiliary_expression_equals_decay_power, ← Real.rpow_add valuation_subring_integral]
    norm_num
  have nonzero_weight_existence_main_implication_chains_2 : zmod_equidistribution_main.sieve_decay_power sc 6 = sc.T ^ (-(1 / 729 : ℝ)) := by rw [auxiliary_expression_equals_decay_power]; norm_num
  have h_weight : zmod_equidistribution_main.sieve_decay_power sc 7 = sc.T ^ (-(1 / 2187 : ℝ)) := by rw [auxiliary_expression_equals_decay_power]; norm_num
  have e1 : zmod_equidistribution_main.sieve_decay_power sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by rw [auxiliary_expression_equals_decay_power]; norm_num
  have g1 := monotone_neg_power_inequality eval2_homogeneous_scaling_compatible_embedding_lifting (a := 1 / 729) (b := 757 / 243000) (by norm_num)
  have g2 := monotone_neg_power_inequality eval2_homogeneous_scaling_compatible_embedding_lifting (a := 1 / 729) (b := 1) (by norm_num)
  have eta2_over_eta3_cubed := monotone_neg_power_inequality eval2_homogeneous_scaling_compatible_embedding_lifting (a := 1 / 2187) (b := 1 / 729) (by norm_num)
  have analytic_zeta_polynomial_dependence_result := monotone_neg_power_inequality eval2_homogeneous_scaling_compatible_embedding_lifting (a := 1 / 2187) (b := 1 / 3) (by norm_num)
  have integer_null_vector_existence_result := monotone_neg_power_inequality eval2_homogeneous_scaling_compatible_embedding_lifting (a := 1 / 2187) (b := 1) (by norm_num)
  have auxiliary_lie_divisor_coefficient_bound := monotone_neg_power_inequality eval2_homogeneous_scaling_compatible_embedding_lifting (a := 0) (b := 1 / 729) (by norm_num)
  rw [neg_zero, Real.rpow_zero] at auxiliary_lie_divisor_coefficient_bound
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2]; linarith
  · rw [hinv, nonzero_weight_existence_main_implication_chains_2]; linarith
  · rw [nonzero_weight_existence_main_implication_chains_2, h_weight]; linarith
  · rw [e1, h_weight]; linarith
  · rw [hinv, h_weight]; linarith
  · rw [nonzero_weight_existence_main_implication_chains_2]; linarith

end spectral_character_approximation.sieve_equidistribution.approximation_bounds
