module
public import Proofs.zmod_tuple_bijections

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.filter_main_bound.scoring_threshold_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem threshold_bound_for_scoring (K : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ) (C : ℕ), lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    sc.T ≤ ϖ ∧ (K : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 5 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := by
  refine ⟨729 * K + 2, fun c hc sc g hE ε Θ r κ m N ϖ i₀ kl uniform_zero_bound C h_intro_43 => ?_⟩
  have hΘ : (100 : ℝ) ≤ Θ := h_intro_43.hundred_le_Theta
  have c_lt_two_pow : (2 : ℝ) ^ c ≤ sc.T := le_trans (pow_le_pow_left₀ (by norm_num) (by linarith) c) h_intro_43.theta_power_le_threshold
  have norm_inv_two_complex_le_one : 2 ≤ c := by omega
  have cumulative_implication : (4 : ℝ) ≤ sc.T := by
    have h : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ c := pow_le_pow_right₀ (by norm_num) norm_inv_two_complex_le_one
    norm_num at h
    linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  constructor
  · obtain ⟨-, -, -, hβ, -⟩ := hE.beta_T_bounds
    have iterated_tower_bounds_2 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) norm_inv_two_complex_le_one
    have hsq : 4 * sc.T ≤ sc.T ^ 2 := by nlinarith
    have exp_nilpotent_intertiner : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.h_eta_pos_4.le)
    have hb := mul_le_mul_of_nonneg_left exp_nilpotent_intertiner g.beta_pos_x.le
    rw [h_intro_43.approx_weight_eq]
    linarith
  · unfold zmod_equidistribution_main.sieve_decay_power
    have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 6)) = sc.T ^ ((2 : ℝ) / 729) * sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := by
      rw [← Real.rpow_add valuation_subring_integral]
      norm_num
    rw [hsplit]
    have h1 : ((2 : ℝ) ^ c) ^ ((2 : ℝ) / 729) ≤ sc.T ^ ((2 : ℝ) / 729) :=
      Real.rpow_le_rpow (by positivity) c_lt_two_pow (by norm_num)
    have h2 : ((2 : ℝ) ^ c) ^ ((2 : ℝ) / 729) = (2 : ℝ) ^ ((c : ℝ) * (2 / 729)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [h2] at h1
    have h3 : (2 : ℝ) ^ (K : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) * (2 / 729)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h : ((729 * K + 2 : ℕ) : ℝ) ≤ c := by exact_mod_cast hc
      push_cast at h
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      linarith
    have h4 : (K : ℝ) ≤ (2 : ℝ) ^ (K : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast (Nat.lt_two_pow_self (n := K)).le
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg valuation_subring_integral.le _)

end spectral_character_approximation.Filter.filter_main_bound.scoring_threshold_bound
