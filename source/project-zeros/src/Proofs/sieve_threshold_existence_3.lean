module

public import Proofs.sieve_weighted_bounds
public import Proofs.weighted_sum_truncation
public import Proofs.stepped_function_sieve_bounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.sieve_support_properties

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sieve_main_existence :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
      (∀ (p : R.supp) (b : Fin tendsto_to_zero_transverse_tendsto.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ),
        ∑ i ∈ Finset.range ((R.L' p).alg_closure_zmod_p_unitary_approximation_setup + 1), ∑ k ∈ Finset.univ.filter (fun k => R.index_to_component k = b),
          R.S k ((R.L' p).dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) / 2) ∧
      (∀ (p : R.supp), (p.1.1.P : ℕ) = R.q₀ → ∀ (b : Fin tendsto_to_zero_transverse_tendsto.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ),
        ∑ i ∈ Finset.range ((R.L' p).alg_closure_zmod_p_unitary_approximation_setup + 1), ∑ k ∈ Finset.univ.filter (fun k => R.index_to_component k = b),
          R.S k ((R.L' p).dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ tendsto_to_zero_transverse_tendsto.sc.n) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun threshold_n _ scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ⟨Real.exp (12 + 4 * ((|a| + 12) * cH + 10 * (|a| + 8))), ?_⟩⟩
  intro tendsto_to_zero_transverse_tendsto R hx
  exact ⟨fun p b τ u => sub_2.double_sum_bound_half_sc_n R hx p b τ u,
    fun p hp b τ u => sub_2.double_sum_bound_sc_n R hx p hp b τ u⟩

end spectral_character_approximation.sieve_support_properties
