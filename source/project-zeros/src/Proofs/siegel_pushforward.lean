module
public import Proofs.residue_sieve_approximation
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.cross_modular_projection
public import Proofs.cross_modular_distance_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem siegel_lemma_with_pushforward : ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {to_onnf_abbrev : Parameters} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    {p g g' top : σ → ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}, lam ≤ 1 → zmod_equidistribution_main.sieve_condition sc → sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop sc.n (p α) ∧ additive_combinatorics_sieve.decreasing_truncated_sequence_prop sc.n (g α) ∧ additive_combinatorics_sieve.decreasing_truncated_sequence_prop sc.n (g' α) ∧ additive_combinatorics_sieve.decreasing_truncated_sequence_prop sc.n (top α)) →
    (∀ α, to_onnf_abbrev.consistent_weighting (p α) ∧ to_onnf_abbrev.consistent_weighting (g α) ∧ to_onnf_abbrev.consistent_weighting (g' α) ∧ to_onnf_abbrev.consistent_weighting (top α)) →
    (∀ α j μ, g α j μ = 0 ∨ g α j μ = 1) → (∀ α j μ, g' α j μ = 0 ∨ g' α j μ = 1) →
    (∀ α j μ, top α j μ = 0 ∨ top α j μ = 1) →
    (∀ α j μ, g α j μ ≤ g' α j μ) → (∀ α j μ, p α j μ ≤ lam) → (∀ α j μ, g' α j μ ≠ 0 → p α j μ = lam) →
    (∀ α j μ, p α j μ + (1 - lam) * g' α j μ ≤ top α j μ) →
    (∀ α (a : ℕ → ℝ → ℝ≥0), additive_combinatorics_sieve.decreasing_truncated_sequence_prop sc.n a → to_onnf_abbrev.consistent_weighting a → (∀ j μ, a j μ ≤ top α j μ) →
      (∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.field_sieve_data sc Q a)) ∧
      (∃ ζ : structure_with_cell_distance_bound w sc (q α) a, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ) ∧ (∃ ζ : structure_with_cell_distance_bound w sc (q' α) a, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ)) →
    (∀ α, (q' α : ℝ) * sc.T ^ 10 ≤ q α) → (∀ α, Real.log (q α) ≤ sc.T ^ (1 / 2000 : ℝ)) →
    ∀ (ζ₁ : ∀ α, structure_with_cell_distance_bound w sc (q α) (p α + (1 - lam) • g' α)) (ζ₂ : ∀ α, structure_with_cell_distance_bound w sc (q' α) (g α))
      (ζ : ∀ α, structure_with_cell_distance_bound w sc (q α) (p α + (1 - lam) • g α)),
    (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ₁ α)) → (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ₂ α)) → (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
    matrix_word_data.corner_distance_structure (matrix_word_data.push (combine_residue_vectors lam (1 - lam) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ₁ α).toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ₂ α).toapproximation_data_field_sieve_construction)))
      (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) (zmod_equidistribution_main.sieve_decay_power sc 5 * √(Fintype.card σ)) := by
  intro w sc to_onnf_abbrev σ _ _ q q' _ _ p g g' top lam is_homogeneous hT sieve_card_bound _ hst bound_second hg hg' h_adjoin_eq_top hgg' hp h_p_dvd_g htop hsup
    h_eq_q h_q_exists_3 ζ₁ ζ₂ ζ hζ₁ hζ₂ hζ
  have h_sum_bound_3 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have log_bound_8 := cross_modular_distance.push_operator_bound (w := w) lam (1 - lam) (F := fun α => (ζ₁ α).toapproximation_data_field_sieve_construction)
    (G := fun α => (ζ₂ α).toapproximation_data_field_sieve_construction) (H := fun α => (ζ α).toapproximation_data_field_sieve_construction) (e := fun _ => zmod_equidistribution_main.sieve_decay_power sc 5) (fun _ => h_sum_bound_3)
    (fun α _ _ h_subset_4 => cross_modular_distance.main_distance_bound_cross_modular_distance is_homogeneous hT sieve_card_bound (hst α) (bound_second α) (hg α) (hg' α) (h_adjoin_eq_top α)
      (hgg' α) (hp α) (h_p_dvd_g α) (htop α) (hsup α) (h_eq_q α) (h_q_exists_3 α) (hζ₁ α) (hζ₂ α) (hζ α) h_subset_4)
  intro X hX
  refine (log_bound_8 X hX).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq h_sum_bound_3]
  ring

end spectral_character_approximation.pairing_pattern_structure
