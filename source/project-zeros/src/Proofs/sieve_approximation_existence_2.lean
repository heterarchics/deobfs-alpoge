module

public import Proofs.zmod_tuple_bijections
public import Proofs.power_frame_estimates
public import Proofs.bounded_injective_map_bound
public import Proofs.sieve_inequality_result
public import Proofs.sieve_auxiliary_monotone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

theorem main_approximation_existence_sieve_constructions (hH : uniform_nonempty_property) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), Function.Injective (lifted_eval 𝓔 N) →
    ∀ pairwise_ord_bounded : ℝ, (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, pairwise_ord_bounded * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α),
      (𝓔.Nonempty → |matrix_word_data.y_common_value (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) ^ 2 -
            ∑ α : is_norm_on_R2 κ m, weighted_integral_sum_additive_combinatorics_sieve sc.n (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α)| ≤ zmod_equidistribution_main.sieve_decay_power sc 6) ∧
        matrix_word_data.y_common_value (matrix_word_data.scale_tower 1 (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) ≤ zmod_equidistribution_main.sieve_decay_power sc 5 ∧
        ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
        (∀ (α : is_norm_on_R2 κ m) (Q₂ : ℕ) [NeZero Q₂], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ →
          Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.field_sieve_data sc Q₂ (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α))) →
        ∀ ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc N₁ (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
          Le (shift_modular (𝓔 := 𝓔) (N₁ := N₁)) (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
            (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) (zmod_equidistribution_main.sieve_decay_power sc 5) := by
  obtain ⟨residue_norm_map, cn, hn⟩ := main_frame_estimate hH
  obtain ⟨integral_valuation_lift, cc, hc⟩ := bounded_injective_map_log_bound hH
  obtain ⟨sub_approximation_closure, cl, hl⟩ := main_inequality_result_sieve_constructions hH
  refine ⟨residue_norm_map + integral_valuation_lift + sub_approximation_closure, cn + cc + cl, ?_⟩
  generalize h_c_def_3 : residue_norm_map + integral_valuation_lift + sub_approximation_closure = C
  generalize h_c_def_4 : cn + cc + cl = c
  intro w sc g hE ε Θ r κ m N valuation_bound_submodule_2 ϖ i₀ kl uniform_zero_bound hS 𝓔 hinj pairwise_ord_bounded h_in_field_range h_log_pow_eq Q h_log_height_nonneg_2 h_q_plus_one_bound card_lower_bound_5 J
  refine ⟨fun kernel_nonzero_2 => hn w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl uniform_zero_bound (hS.mono (by omega) (by omega)) 𝓔 kernel_nonzero_2 hinj pairwise_ord_bounded
      h_in_field_range h_log_pow_eq Q (fun i => pow_le_of_le_pow sc (Nat.cast_nonneg _) (by omega) (h_q_plus_one_bound i)) card_lower_bound_5 J,
    hc w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl uniform_zero_bound (hS.mono (by omega) (by omega)) 𝓔 hinj pairwise_ord_bounded
      h_in_field_range h_log_pow_eq Q (fun i => pow_le_of_le_pow sc (Nat.cast_nonneg _) (by omega) (h_q_plus_one_bound i)) card_lower_bound_5 J, ?_⟩
  intro N₁ h_n1_nonneg_2 hN₁ hN₁' h_main_hypothesis_4 ζ hζ
  exact hl w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl uniform_zero_bound (hS.mono (by omega) (by omega)) 𝓔 hinj pairwise_ord_bounded
    h_in_field_range h_log_pow_eq Q (fun i => pow_le_of_le_pow sc (Nat.cast_nonneg _) (by omega) (h_q_plus_one_bound i)) card_lower_bound_5 J N₁ hN₁
    (le_trans (power_bound_monotone_sieve_constructions sc hS.ε_pos (by omega) (by omega)) hN₁') h_main_hypothesis_4 ζ hζ

end spectral_character_approximation.Filter
