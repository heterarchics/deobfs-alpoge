module

public import Proofs.zmod_tuple_bijections
public import Proofs.bounded_shift_inequality
public import Proofs.sieve_main_estimate
public import Proofs.sieve_auxiliary_monotone
public import Proofs.free_lattice_independence
public import Proofs.tower_map_additivity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

theorem bounded_injective_map_log_bound (hH : uniform_nonempty_property) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), Function.Injective (lifted_eval 𝓔 N) →
    ∀ pairwise_ord_bounded : ℝ, (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, pairwise_ord_bounded * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α),
      matrix_word_data.y_common_value (matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
  obtain ⟨algebraic_height_bounds_3, cs, hs⟩ := shift_estimates.shift hH
  obtain ⟨C_normalized, cm, hm⟩ := shift_estimates.small hH
  refine ⟨algebraic_height_bounds_3 + C_normalized, cs + cm, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound hS 𝓔 hinj pairwise_ord_bounded h_in_field_range h_log_pow_eq Q _ h_q_plus_one_bound card_lower_bound_5 J
  refine hm w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl uniform_zero_bound (hS.mono (by omega) (by omega)) 𝓔 hinj pairwise_ord_bounded
    h_in_field_range h_log_pow_eq Q (fun i => pow_le_of_le_pow sc (Nat.cast_nonneg _) (by omega) (h_q_plus_one_bound i)) card_lower_bound_5 J ?_
  intro N₁ _ hN₁ X D hXD
  have hle := matrix_word_data.le_truncation (hs w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl uniform_zero_bound (hS.mono (by omega) (by omega))
    𝓔 hinj pairwise_ord_bounded h_in_field_range h_log_pow_eq Q (fun i => pow_le_of_le_pow sc (Nat.cast_nonneg _) (by omega) (h_q_plus_one_bound i)) card_lower_bound_5 J N₁ hN₁) 1
  have h2 := hle.2 X D hXD
  have hD : uniform_random_variable D := hXD.snd
  have h_k_g_snd : (matrix_word_data.scale_tower 1 (matrix_word_data.perturbed_element_construction 1 id (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w (is_norm_on_R2 κ m → ZMod N₁)))).Y D = 0 := by
    show step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 1 ((matrix_word_data.zero_2 : approximation_data_field_sieve_construction w (is_norm_on_R2 κ m → ZMod N₁)).Y D ⊞₂
      (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => id (D o)) = 0
    rw [one_smul]
    exact matrix_word_data.tower_map_unit_scalar (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w (is_norm_on_R2 κ m → ZMod N₁)) D hD
  rw [h_k_g_snd, op_zero_right, op_zero_right] at h2
  exact h2

end spectral_character_approximation.Filter
