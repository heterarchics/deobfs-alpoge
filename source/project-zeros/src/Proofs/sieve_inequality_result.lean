module

public import Proofs.zmod_tuple_bijections
public import Proofs.sieve_inequality_projections
public import Proofs.le_projection_group_action

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

theorem main_inequality_result_sieve_constructions (hH : uniform_nonempty_property) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), Function.Injective (lifted_eval 𝓔 N) →
    ∀ pairwise_ord_bounded : ℝ, (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, pairwise_ord_bounded * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
    (∀ (α : is_norm_on_R2 κ m) (Q₂ : ℕ) [NeZero Q₂], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ →
      Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.field_sieve_data sc Q₂ (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α))) →
    ∀ ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc N₁ (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
      Le (shift_modular (𝓔 := 𝓔) (N₁ := N₁)) (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) (zmod_equidistribution_main.sieve_decay_power sc 5) := by
  obtain ⟨C, c, hp⟩ := sieve_inequality_projections.sieve_inequality_main_sieve_inequality_projections hH
  refine ⟨C, c, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound hS 𝓔 hinj pairwise_ord_bounded h_in_field_range h_log_pow_eq Q _ h_q_plus_one_bound card_lower_bound_5 J N₁ _ hN₁ hN₁' h_main_hypothesis_4 ζ hζ
  have hbij : ∀ D : is_norm_on_R2 κ m → ZMod N₁, Function.Bijective fun x : lifted_state 𝓔 N => shift_modular x D := by
    intro D
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun y => (y.1, fun α => y.2 α - (((D α).val : ℕ) : ZMod N)), fun x => ?_, fun y => ?_⟩
    · refine Prod.ext rfl (funext fun α => ?_)
      simp [shift_modular, zmod_shift_add]
    · refine Prod.ext rfl (funext fun α => ?_)
      simp [shift_modular, zmod_shift_add]
  exact sieve_inequality_projections.le_projection_bound (fst_projection_fn := fun x D => shift_modular x D) hbij (fun _ _ => rfl)
    (hp w sc g hE ε Θ r κ m N ϖ i₀ kl uniform_zero_bound hS 𝓔 hinj pairwise_ord_bounded h_in_field_range h_log_pow_eq Q h_q_plus_one_bound card_lower_bound_5 J N₁ hN₁ hN₁' h_main_hypothesis_4 ζ hζ)

end spectral_character_approximation.Filter
