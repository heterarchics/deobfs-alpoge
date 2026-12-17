module

public import Proofs.sieve_hypothesis_bundle

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.key_inequality_proposition

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds

def key_inequality_prop : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_real_value US zc : ℝ} {S' : ℝ},
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 → 1 ≤ (Fintype.card (integral_section_main Φ β r) : ℝ) → 0 ≤ S' →
    S' ≤ Fintype.card (integral_section_main Φ β r) * sc.T ^ (1 / 1000 : ℝ) →
    2 / (scaled_height h * total_step_count β r) + 2 * additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (Fintype.card (integral_section_main Φ β r) * sc.T ^ (-10 : ℝ)) S' ≤
      C * zmod_equidistribution_main.sieve_decay_power sc 8 * Real.sqrt (Fintype.card (integral_section_main Φ β r))

theorem key_inequality_prop_holds : key_inequality_prop := by
  refine ⟨1, 6, by norm_num, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc S' noetherian_threshold hR hM1 hS0 hS
  set M : ℝ := (Fintype.card (integral_section_main Φ β r) : ℝ) with matrix_def_proof
  set T := sc.T with ht_def
  have h_sc_lower_bound : (100 : ℝ) ≤ T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have omega1_relation : 0 ≤ M := by linarith
  have h_le_submodule : M ≤ T ^ (1 : ℝ) :=
    hR.card_le.trans (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num))
  have height_product_bound : T ≤ h := by simpa using hR.env.t_upper_bound
  have ha : 2 / (scaled_height h * total_step_count β r) ≤ 2 / T := by
    rcases Nat.eq_zero_or_pos (total_step_count β r) with h0 | hpos
    · rw [h0, Nat.cast_zero, mul_zero, div_zero]
      positivity
    · have hρ : (1 : ℝ) ≤ (total_step_count β r : ℝ) := by exact_mod_cast hpos
      have hle : T ≤ scaled_height h * total_step_count β r := by
        unfold scaled_height
        nlinarith [mul_nonneg (le_trans valuation_subring_integral.le height_product_bound) (sub_nonneg.2 hρ)]
      exact div_le_div_of_nonneg_left (by norm_num) valuation_subring_integral hle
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
  have hS2 : S' ≤ T ^ (2 : ℝ) := by
    calc S' ≤ M * T ^ (1 / 1000 : ℝ) := hS
      _ ≤ T ^ (1 : ℝ) * T ^ (1 : ℝ) :=
          mul_le_mul h_le_submodule (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)) (Real.rpow_nonneg valuation_subring_integral.le _)
            (Real.rpow_nonneg valuation_subring_integral.le _)
      _ = T ^ (2 : ℝ) := by rw [← Real.rpow_add valuation_subring_integral]; norm_num
  have h_tau_in_s : M * T ^ (-10 : ℝ) * S' ≤ T ^ (-6 : ℝ) := by
    calc M * T ^ (-10 : ℝ) * S' ≤ T ^ (-9 : ℝ) * T ^ (2 : ℝ) :=
          mul_le_mul hτ hS2 hS0 (Real.rpow_nonneg valuation_subring_integral.le _)
      _ = T ^ (-7 : ℝ) := by rw [← Real.rpow_add valuation_subring_integral]; norm_num
      _ ≤ T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hsq : (2 * T ^ (-3 : ℝ)) ^ 2 = 4 * T ^ (-6 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (T ^ (-3 : ℝ)), ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  have hk : additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (M * T ^ (-10 : ℝ)) S' ≤ 2 * T ^ (-3 : ℝ) := by
    unfold additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h
    calc Real.sqrt (3 * (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) + M * T ^ (-10 : ℝ) * S')
        ≤ Real.sqrt ((2 * T ^ (-3 : ℝ)) ^ 2) := by
          apply Real.sqrt_le_sqrt; rw [hsq]; linarith
      _ = 2 * T ^ (-3 : ℝ) := Real.sqrt_sq (by positivity)
  have h3 : T ^ (-3 : ℝ) ≤ T ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hinv : T ^ (-1 : ℝ) = 1 / T := by rw [Real.rpow_neg_one, one_div]
  have he : T ^ (-1 : ℝ) ≤ zmod_equidistribution_main.sieve_decay_power sc 8 := by
    show T ^ (-1 : ℝ) ≤ T ^ (-((1 / 3 : ℝ) ^ 8))
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have he0 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 8 := le_trans (Real.rpow_nonneg valuation_subring_integral.le _) he
  have b_mem_m : 1 ≤ Real.sqrt M := Real.one_le_sqrt.2 hM1
  have h_ramsey_bound : 2 / T = 2 * T ^ (-1 : ℝ) := by rw [hinv]; ring
  calc 2 / (scaled_height h * total_step_count β r) + 2 * additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (M * T ^ (-10 : ℝ)) S'
      ≤ 2 / T + 2 * (2 * T ^ (-3 : ℝ)) := add_le_add ha (by linarith [hk])
    _ ≤ 6 * zmod_equidistribution_main.sieve_decay_power sc 8 := by rw [h_ramsey_bound]; nlinarith
    _ = 6 * zmod_equidistribution_main.sieve_decay_power sc 8 * 1 := by ring
    _ ≤ 6 * zmod_equidistribution_main.sieve_decay_power sc 8 * Real.sqrt M := mul_le_mul_of_nonneg_left b_mem_m (by positivity)

end spectral_character_approximation.main_sieve_estimate.key_inequality_proposition
