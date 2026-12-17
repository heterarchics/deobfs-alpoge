module

public import Proofs.support_function_threshold
public import Proofs.field_uniform_lower_bound

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem full_sieve_construction.existence_of_good_assignment (hH : additive_combinatorics_sieve.Field.field_galois_approximation.uniform_nonempty_property L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∃ v : R.supp → Fin tendsto_to_zero_transverse_tendsto.I → main_structure_spectral_character_approximation.weight_function_type L, (∀ p b, (R.L' p).good_vector_condition_spectral_character_approximation tendsto_to_zero_transverse_tendsto.log_sq_ceiling (tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1) (v p b)) ∧
    ∀ (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'), R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle →
      (∀ p ∈ R.min_as_double_indicator_sum,
        ∑ b, (((R.L' p).A : ℝ) * automorphism_family_weight tendsto_to_zero_transverse_tendsto.log_sq_ceiling ((R.L' p).weighted_step_function (v p b)) + (R.L' p).galois_averaged_triple_sum (R.flat_coefficient_extraction p.1 p.2 b)) -
            (tendsto_to_zero_transverse_tendsto.I + 1) * tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) ≤
          (R.dense_embedding p.1).b (R.construct_height_function X) ((R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle))) ∧
      ∀ p ∈ R.special_primes_attached,
        ∑ ν : Fin tendsto_to_zero_transverse_tendsto.N, (R.r' * tendsto_to_zero_transverse_tendsto.a₀ * weighted_integral_sum_spectral_character_approximation (Real.log tendsto_to_zero_transverse_tendsto.x) (R.S (.inl ν)) -
            tendsto_to_zero_transverse_tendsto.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log tendsto_to_zero_transverse_tendsto.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) -
            tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) ≤
          (R.dense_embedding p.1).b (R.construct_height_function X) ((R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := full_sieve_construction.existence_of_support_function_with_sum_inequality hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := full_sieve_construction.field_lower_bound_on_x hH β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun threshold_n hc scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ threshold_n (le_of_max_le_left hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₂, hx₂⟩ := h₂ threshold_n (le_of_max_le_right hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  refine ⟨max x₁ x₂, fun tendsto_to_zero_transverse_tendsto R hx => ?_⟩
  obtain ⟨v, boolean_component_weight, hg⟩ := hx₁ tendsto_to_zero_transverse_tendsto R (le_of_max_le_left hx)
  exact ⟨v, boolean_component_weight, fun X full_theorem_hypotheses_bundle h_encard_le => ⟨hg X full_theorem_hypotheses_bundle h_encard_le, hx₂ tendsto_to_zero_transverse_tendsto R (le_of_max_le_right hx) X full_theorem_hypotheses_bundle h_encard_le⟩⟩

end spectral_character_approximation
