module

public import Proofs.component_vector_construction
public import Proofs.fiberwise_injectivity
public import Proofs.threshold_constant_bound
public import Proofs.distance_triangle_inequality

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace rational_approximation_existence_2

theorem diophantine_approximation_bound_rational_approximation_existence_3 (hH : additive_combinatorics_sieve.Field.field_galois_approximation.uniform_nonempty_property L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'), R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle →
    ∃ y : tendsto_to_zero_transverse_tendsto.w.W.M.F, tendsto_to_zero_transverse_tendsto.w.IsRat y R.Z tendsto_to_zero_transverse_tendsto.D ∧
      dist y (primary_component_vector R X) ≤ 2 * tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) * Real.sqrt (tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.I) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := distance_triangle_fiberwise_injectivity.existence_of_threshold_distance_triangle_fiberwise_injectivity hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := distance_triangle_fiberwise_injectivity.existence_of_threshold_constant (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun threshold_n hc scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  obtain ⟨x₁, k₁⟩ := h₁ threshold_n (le_trans (le_max_left _ _) hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₂, k₂⟩ := h₂ threshold_n (le_trans (le_max_right _ _) hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  refine ⟨max x₁ x₂, fun tendsto_to_zero_transverse_tendsto R hx X full_theorem_hypotheses_bundle h_encard_le => ?_⟩
  haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  have hU : uniform_random_variable fun o (ν : Fin tendsto_to_zero_transverse_tendsto.N) => X (.inl ν) o :=
    distance_triangle_fiberwise_injectivity.projection_preserves_structured_property (fun o => ((fun k => X k o), fun b => full_theorem_hypotheses_bundle b o)) h_encard_le
  obtain ⟨y, hy, hdy⟩ := tendsto_to_zero_transverse_tendsto.large_sieve_cond (fun ν => X (.inl ν)) hU
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, hnum⟩ := k₂ tendsto_to_zero_transverse_tendsto R (le_trans (le_max_right _ _) hx)
  have box_extension_bound := k₁ tendsto_to_zero_transverse_tendsto R (le_trans (le_max_left _ _) hx) (fun ν => X (.inl ν)) hU
  refine ⟨y, ⟨hy.fin, hy.mean, hy.range.mono one_point_weighted_sum_probabilistic_independence_bounds, hy.ht⟩, ?_⟩
  have height_product_bound_height_invariance_and_dependence : dist (tendsto_to_zero_transverse_tendsto.w.product_over_indexed_galois_families tendsto_to_zero_transverse_tendsto.J fun ν => X (.inl ν)) (primary_component_vector R X) ≤
      tendsto_to_zero_transverse_tendsto.N * (R.sc'.e * R.sc'.T ^ 2) := by
    calc dist (tendsto_to_zero_transverse_tendsto.w.product_over_indexed_galois_families tendsto_to_zero_transverse_tendsto.J fun ν => X (.inl ν)) (primary_component_vector R X)
        ≤ ∑ ν : Fin tendsto_to_zero_transverse_tendsto.N, dist (tendsto_to_zero_transverse_tendsto.w.product_over_galois_family (tendsto_to_zero_transverse_tendsto.J ν) (X (.inl ν)))
            (R.ℛ.sieve_map_definition (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inl ν))) tendsto_to_zero_transverse_tendsto.q (X (.inl ν))) :=
          distance_triangle_fiberwise_injectivity.finset_sum_distance_triangle_inequality _ _ _
      _ ≤ ∑ w_sum_index : Fin tendsto_to_zero_transverse_tendsto.N, R.sc'.e * R.sc'.T ^ 2 := Finset.sum_le_sum fun ν _ => box_extension_bound ν
      _ = tendsto_to_zero_transverse_tendsto.N * (R.sc'.e * R.sc'.T ^ 2) := by simp
  have hcard : Real.sqrt (Fintype.card (Fin tendsto_to_zero_transverse_tendsto.N)) = Real.sqrt tendsto_to_zero_transverse_tendsto.N := by simp
  calc dist y (primary_component_vector R X)
      ≤ dist y (tendsto_to_zero_transverse_tendsto.w.product_over_indexed_galois_families tendsto_to_zero_transverse_tendsto.J fun ν => X (.inl ν)) + dist (tendsto_to_zero_transverse_tendsto.w.product_over_indexed_galois_families tendsto_to_zero_transverse_tendsto.J fun ν => X (.inl ν)) (primary_component_vector R X) :=
        dist_triangle _ _ _
    _ ≤ tendsto_to_zero_transverse_tendsto.x ^ (-A) * Real.sqrt tendsto_to_zero_transverse_tendsto.N + tendsto_to_zero_transverse_tendsto.N * (R.sc'.e * R.sc'.T ^ 2) :=
        add_le_add (by rw [← hcard]; exact hdy) height_product_bound_height_invariance_and_dependence
    _ ≤ 2 * tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) * Real.sqrt (tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.I) := hnum

end rational_approximation_existence_2

end spectral_character_approximation
