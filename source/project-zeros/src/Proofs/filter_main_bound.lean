module

public import Proofs.zmod_tuple_bijections
import Proofs.approx_dist_covering_bound
import Proofs.sieve_auxiliary_monotone
import Proofs.le_relation_transfer_bound
import Proofs.filter_existence_bound
import Proofs.threshold_smoothness_bound
import Proofs.scoring_threshold_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.filter_main_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem filter_main_bound_existence : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), Function.Injective (lifted_eval 𝓔 N) →
    ∀ pairwise_ord_bounded : ℝ, (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N →
      Le (shift_modular (𝓔 := 𝓔) (N₁ := N₁)) (filter_refinement (w := w) 𝓔 N ϖ R) (approximation_data_field_sieve_construction.scaled_cycle (5 * m : ℝ≥0))
        (zmod_equidistribution_main.sieve_decay_power sc 6) := by
  obtain ⟨C₁, c₁, h_k_g_snd⟩ := main_covering_bound_sieve_constructions
  obtain ⟨c₂, hfl⟩ := le_relation_transfer.injective_family_le_bound
  obtain ⟨C₃, c₃, opaque_X_property_from_group_data⟩ := filter_existence_bound.filter_existence_bound_2
  obtain ⟨c₄, h_v_bound⟩ := threshold_existence.existence_of_threshold_c0_threshold_existence_2
  obtain ⟨h_witness_20, hfac⟩ := scoring_threshold_bound.threshold_bound_for_scoring (C₁ + 1)
  refine ⟨C₁ + C₃, c₁ + c₂ + c₃ + c₄ + h_witness_20, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound h_intro_43 𝓔 hinj pairwise_ord_bounded h_lifted_eval_bound h_log_pow_eq R hR1 valuation_compat N₁ _ hN₁
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith [h_intro_43.hundred_le_Theta]
  obtain ⟨h_sc_bound_2, h_sum_bound_3⟩ := hfac _ (by omega) sc g hE ε Θ r κ m N ϖ i₀ kl uniform_zero_bound _ h_intro_43
  have h_third_3 : Θ ^ c₁ ≤ sc.T := (h_intro_43.mono le_rfl (by omega : c₁ ≤ c₁ + c₂ + c₃ + c₄ + h_witness_20)).theta_power_le_threshold
  have composed_bound_ge_one : (ϖ : ℝ) * Θ ^ C₁ ≤ R := le_trans (nnreal_power_monotone ϖ h_defect_lower_bound (by omega)) hR1
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_defect_lower_bound) h_third_3
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have deficiency_eq_one : (1 : ℝ≥0) ≤ ϖ := by
    have h : (1 : ℝ) ≤ ϖ := le_trans analytic_approx h_sc_bound_2
    exact_mod_cast h
  have hz : ∀ v, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (make_filter_object (w := w) m v (lifted_eval 𝓔 N))) ((R : ℝ) / ϖ) (sc.T)⁻¹ := fun v =>
    opaque_X_property_from_group_data _ (by omega) w sc g hE ε Θ r κ m N ϖ i₀ kl uniform_zero_bound _ h_intro_43 (by omega) 𝓔 hinj pairwise_ord_bounded h_lifted_eval_bound h_log_pow_eq R hR1 v
  have hp := h_v_bound _ (by omega) w sc g hE ε Θ r κ m N ϖ i₀ kl uniform_zero_bound _ h_intro_43 N₁
  have hle : ∀ v, Le (shift_modular (𝓔 := 𝓔) (N₁ := N₁)) (make_filter_object (w := w) m v (lifted_eval 𝓔 N)) (approximation_data_field_sieve_construction.scaled_cycle (m : ℝ≥0))
      (zmod_equidistribution_main.sieve_decay_power sc 5) := fun v =>
    hfl _ (by omega) w sc g hE ε Θ r κ m N ϖ i₀ kl uniform_zero_bound _ h_intro_43 𝓔 hinj pairwise_ord_bounded h_lifted_eval_bound h_log_pow_eq N₁ hN₁ v
  have key := h_k_g_snd w sc g (hE.mono (by omega)) Θ h_intro_43.hundred_le_Theta h_third_3 ϖ R deficiency_eq_one composed_bound_ge_one valuation_compat
    (shift_modular (𝓔 := 𝓔) (N₁ := N₁)) (fun v => make_filter_object (w := w) m v (lifted_eval 𝓔 N)) (m : ℝ≥0) (zmod_equidistribution_main.sieve_decay_power sc 5) hle
    (sc9_nonneg sc 5) h_sc_bound_2 (sc.T)⁻¹ (inv_nonneg.mpr valuation_subring_integral.le) (by rw [inv_mul_cancel₀ valuation_subring_integral.ne']) hz hp
  refine Le.monotone_first key ?_
  push_cast at h_sum_bound_3
  linarith

end spectral_character_approximation.Filter.filter_main_bound
