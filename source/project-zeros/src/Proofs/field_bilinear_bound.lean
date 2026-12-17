module

public import Proofs.sieve_weighted_bounds
public import Proofs.galois_field_decomposition
public import Proofs.flat_derivative_support_bounds
public import Proofs.field_element_lower_bound

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem full_sieve_construction.field_bilinear_bound (hH : additive_combinatorics_sieve.Field.field_galois_approximation.uniform_nonempty_property L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ v : R.supp → Fin tendsto_to_zero_transverse_tendsto.I → main_structure_spectral_character_approximation.weight_function_type L, (∀ p b, (R.L' p).good_vector_condition_spectral_character_approximation tendsto_to_zero_transverse_tendsto.log_sq_ceiling (tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1) (v p b)) →
    ∀ (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'), R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle →
      (∀ p ∈ R.min_as_double_indicator_sum,
        (R.dense_embedding p.1).b (R.construct_height_function X ⊞₂ R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) ((R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle)) ≤
            ∑ b, ((R.L' p).A : ℝ) * automorphism_family_weight tendsto_to_zero_transverse_tendsto.log_sq_ceiling ((R.L' p).weighted_step_function (v p b)) + tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * R.complexity_bound_independence_sieve_construction +
              (tendsto_to_zero_transverse_tendsto.I + 1) * tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) ∧
          tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * R.complexity_bound_independence_sieve_construction - (tendsto_to_zero_transverse_tendsto.I + 1) * tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) ≤
            (R.dense_embedding p.1).b (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) ((R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle))) ∧
      ∀ p ∈ R.special_primes_attached, tendsto_to_zero_transverse_tendsto.scaled_x_squared * R.complexity_bound_independence_sieve_construction - tendsto_to_zero_transverse_tendsto.scaled_x_squared * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) ≤
        (R.dense_embedding p.1).b (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) ((R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := bilinear_form_lower_bound.main_bilinear_form_estimate hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := bilinear_form_lower_bound.lower_bound_for_field_element hH β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun threshold_n hc scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ threshold_n (le_trans (le_max_left _ _) hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₂, hx₂⟩ := h₂ threshold_n (le_trans (le_max_right _ _) hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  refine ⟨max x₁ x₂, fun tendsto_to_zero_transverse_tendsto R hx v boolean_component_weight X full_theorem_hypotheses_bundle hU => ⟨?_, ?_⟩⟩
  · exact hx₁ tendsto_to_zero_transverse_tendsto R (le_trans (le_max_left _ _) hx) v boolean_component_weight X full_theorem_hypotheses_bundle hU
  · exact hx₂ tendsto_to_zero_transverse_tendsto R (le_trans (le_max_right _ _) hx) v boolean_component_weight X full_theorem_hypotheses_bundle hU

end spectral_character_approximation
