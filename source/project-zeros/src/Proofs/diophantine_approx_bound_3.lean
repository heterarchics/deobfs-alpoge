module

public import Proofs.combined_shifted_map_entropy
public import Proofs.galois_field_decomposition
public import Proofs.diophantine_approximation_stability
public import Proofs.weighted_sum_inequality_3
public import Proofs.weighted_sum_inequalities

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.main_structure_spectral_character_approximation

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_inequality_bound_diophantine_approximation_main_10_2 (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ infinite_place_coefficient_data k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → product_finite_type → vec_mod_q E.w.D q) (full_theorem_hypotheses_bundle : ι → product_finite_type → vec_mod_q E.w.D q'),
      E.parameter_constraints_diophantine_approximation_main_10 infinite_place_coefficient_data block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle →
    ∀ (r : ℕ) (Θ : ι → bounded_measurable_function L) (s : ℝ), (∀ b, bounded_measurable_function.is_pull_family E.g m (Θ b)) → (∀ b, E.closeness_condition m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.good_norm_condition m r q → E.good_norm_condition m r q' → (r : ℝ) ≤ E.Z ^ 3 → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s →
    ∀ f : κ → quotient_valid_sections L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → block_diagonal_matrix_house_bound_infrastructure k = block_diagonal_matrix_house_bound_infrastructure k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
      E.S.b (span_of_finset_pairwise Finset.univ (fun k₁ => E.ℛ.sieve_map_definition (E.mk_word (f k₁)) q (X k₁)) ⊞₂ E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle)
            (E.S.base_point (E.weighted_sum_mf block_diagonal_matrix_house_bound_infrastructure Θ s X full_theorem_hypotheses_bundle)) ≤
          ∑ b, (E.A : ℝ) * automorphism_family_weight m (Θ b) + s * E.entropy_bound_diophantine_approximation_main_10 κ q + E.g.β * (E.Z ^ k)⁻¹ ∧
        s * E.entropy_bound_diophantine_approximation_main_10 κ q - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) (E.S.base_point (E.weighted_sum_mf block_diagonal_matrix_house_bound_infrastructure Θ s X full_theorem_hypotheses_bundle)) := by
  intro infinite_place_coefficient_data k
  obtain ⟨k₁, c₁, h₁⟩ := spectral_character_approximation.weighted_sum_inequalities.zmod_shift_division hH infinite_place_coefficient_data k
  obtain ⟨k₂, c₂, h₂⟩ := spectral_character_approximation.weighted_sum_inequalities.restrict_parameters_to_smaller_exponent hH infinite_place_coefficient_data k
  refine ⟨max k₁ k₂, max c₁ c₂, ?_⟩
  intro E hE ι κ _ _ _ _ block_diagonal_matrix_house_bound_infrastructure m q q' _ _ X full_theorem_hypotheses_bundle hF r Θ s h_main_implication_2 h_has_fderiv_2 hS hS' hr hΘ hsA hβ f hf hd
  have hz : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_val_order : ∀ i, i ≤ max k₁ k₂ → ∀ b, E.closeness_condition m r (E.Z ^ i)⁻¹ (Θ b) := fun i hi b =>
    main_structure_spectral_character_approximation.closeness_condition.mono le_rfl le_rfl
      (inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hz) _) (pow_le_pow_right₀ hz hi)) (h_has_fderiv_2 b)
  exact ⟨h₁ E (hE.mono (le_max_left _ _)) block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle hF r Θ s h_main_implication_2 (h_val_order k₁ (le_max_left _ _)) hS hS' hr hΘ
      hsA hβ f hf hd,
    h₂ E (hE.mono (le_max_right _ _)) block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle hF r Θ s h_main_implication_2 (h_val_order k₂ (le_max_right _ _)) hS hS' hr hΘ
      hsA hβ f hf hd⟩

end spectral_character_approximation.main_structure_spectral_character_approximation

end
