module

public import Proofs.sieve_predicate_ops
public import Proofs.predicate_height_bounds
public import Proofs.scaled_partition_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.sieve_parity_and_spectral_tools

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

theorem main_scaling_existence : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → grid_function_type} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ radius_val : ℝ}
    (κ : ℝ≥0),
    zmod_equidistribution_main.sieve_condition sc → sc.e ≤ (sc.T ^ c)⁻¹ → zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → matrix_word_data.parameter_constraints_predicate_height_bounds S S₁ radius_val → κ * R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → κ * D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ κ → κ ≤ 100 → (∀ α j k, κ * P α j k ≤ 1) →
    ∀ s : approximation_data_admissible_function_sieve w sc h η P q D R o ε,
      ∃ s' : approximation_data_admissible_function_sieve w sc h η (scale_predicate κ P) q (κ * D + S₁ ^ 6 * Real.log S) (κ * R + radius_val) (κ * o + radius_val)
          (κ * ε + o₁ sc),
        s'.y = s.y.smul κ ∧ ∀ δ : ℝ, zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η P) s.y lo U δ →
          zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (scale_predicate κ P)) s'.y lo (U - 10 * Real.log sc.T) (κ * δ + o₁ sc) := by
  obtain ⟨c, hc⟩ := spectral_character_approximation.canonical_submodule_pair.move_commutes_with_scaling
  refine ⟨c, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ radius_val κ hT he hSup hP coeff_complex_height_bound hz coordinate_satisfies_H hcard hr hR h_antidiag_card_bound
    hD hq hlo linarith_step h_derivation_in hU h1 lam_ge_hundred h_kappa_exp_eq s
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.h_height_lower_bound_2
  have hS : (100 : ℝ) ≤ S := hr.s_lower_bound_2
  have h_kappa_ge_one : (1 : ℝ) ≤ κ := by exact_mod_cast h1
  have h_kappa_bound_2 : (κ : ℝ) ≤ 100 := by exact_mod_cast lam_ge_hundred
  have hR' : R ≤ S₁ / 2 := by
    rcases le_or_gt 0 R with h0 | h0
    · nlinarith
    · linarith
  have hD' : D ≤ S / 10 ^ 10 := by
    rcases le_or_gt 0 D with h0 | h0
    · nlinarith
    · have : (0 : ℝ) ≤ S / 10 ^ 10 := by positivity
      linarith
  have intro_hypothesis : ∀ α, (scale_predicate κ P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ := by
    intro α
    obtain ⟨h_coeff_eq_5, h2', h_g3_fixed, h_a4_ne_zero⟩ := hP α
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k a b hab
      show κ * P α b k ≤ κ * P α a k
      exact mul_le_mul_of_nonneg_left (h_coeff_eq_5 k hab) (by positivity)
    · intro j k
      exact h_kappa_exp_eq α j k
    · intro j k hj
      show κ * P α j k = 0
      rw [h_g3_fixed j k hj, mul_zero]
    · intro j k kernel_nonzero_2
      refine h_a4_ne_zero j k fun h0 => kernel_nonzero_2 ?_
      show κ * P α j k = 0
      rw [h0, mul_zero]
  have h_kappa_le_s : (κ : ℝ) ≤ S₁ := by linarith
  have h_tower_bound_2 : 1 + (κ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have scaled_lambda_le : ((10 : ℝ) ^ (5000 : ℕ)) ^ (1 / 100 : ℝ) = (10 : ℝ) ^ (50 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      norm_num
    have hle := Real.rpow_le_rpow (by positivity) hT.1 (by norm_num : (0 : ℝ) ≤ 1 / 100)
    rw [scaled_lambda_le] at hle
    have smooth_res_compat : (101 : ℝ) ≤ (10 : ℝ) ^ (50 : ℕ) := by norm_num
    linarith
  exact hc κ hT he hSup hP coeff_complex_height_bound hz coordinate_satisfies_H hcard hr hR' h_antidiag_card_bound hD' hq hlo linarith_step hU intro_hypothesis h_kappa_le_s h_tower_bound_2 h_derivation_in s

end spectral_character_approximation.main_sieve_estimate.sieve_parity_and_spectral_tools
