module

public import Proofs.component_vector_construction
public import Proofs.shear_matrix_equidistribution

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace distance_triangle_fiberwise_injectivity

theorem foldr_distance_triangle_inequality_distance_triangle_fiberwise_injectivity {X σ : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (u v : σ → X) (l : List σ) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun k => dist (u k) (v k)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (op_lipschitz _ _ _ _).trans (add_le_add le_rfl ih)

theorem finset_sum_distance_triangle_inequality {X σ : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (s : Finset σ) (u v : σ → X) :
    dist (span_of_finset_pairwise s u) (span_of_finset_pairwise s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  exact foldr_distance_triangle_inequality_distance_triangle_fiberwise_injectivity u v s.toList

theorem projection_preserves_structured_property {α β Γ Φ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype Γ]
    [Fintype Φ] (Z : product_finite_type → (α ⊕ β → Γ) × Φ) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) : uniform_random_variable fun o a => (Z o).1 (Sum.inl a) := by
  have h₁ := spectral_character_approximation.matrix_word_data.composition_preserves_property_predicate_height_bounds spectral_character_approximation.matrix_word_data.prod_fst_is_valid Z one_point_weighted_sum_probabilistic_independence_bounds
  have h₂ := spectral_character_approximation.matrix_word_data.composition_preserves_property_predicate_height_bounds (spectral_character_approximation.matrix_word_data.equiv_is_valid (Equiv.sumArrowEquivProdArrow α β Γ)) _ h₁
  exact spectral_character_approximation.matrix_word_data.composition_preserves_property_predicate_height_bounds spectral_character_approximation.matrix_word_data.prod_fst_is_valid _ h₂

end distance_triangle_fiberwise_injectivity

end spectral_character_approximation
