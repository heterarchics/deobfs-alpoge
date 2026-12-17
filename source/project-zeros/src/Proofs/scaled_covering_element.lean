module

public import Proofs.height_function_structure
public import Proofs.field_isometry_condition
public import Proofs.bilinear_form_lipschitz_bounds
public import Proofs.isometry_predicate_property

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.dense_embedding_data.scaled_covering_element
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {c : ext_group_action_structure h.toExt} {p : place_type_measure_minkowski_constructions L}
  (S : dense_embedding_data h c p)

theorem complement_pair_existence {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable (shifted_pair Z Z'))
    (t : ℝ≥0) : ∃ u' : h.W.M.F, field_galois_approximation.field_surj_onto h u' ∧ step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (t • kernel_quotient_path_construction h.W Z) u' ∧
      (∀ y : h.W.M.F, stabilizer_of_coloring Z y → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (t • kernel_quotient_path_construction h.W Z) u' y) ∧
      ∀ y : h.W.M.F, is_nonpositive_on_special_set y → stabilizer_of_coloring Z' y → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (t • kernel_quotient_path_construction h.W Z) u' y := by
  haveI : h.W.IsDense := h.is_dense_field_ext
  obtain ⟨matrix_block_diagonal_support, hIs, eval_linear_fiber_at_infinity⟩ := uniform_random_variable.indep_implies_exists_basis one_point_weighted_sum_probabilistic_independence_bounds.fst_2 one_point_weighted_sum_probabilistic_independence_bounds.indep_2
  have htop : matrix_block_diagonal_support.top h.W = kernel_quotient_path_construction h.W Z := partition_block.Is.top (W := h.W) hIs
  have h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (kernel_quotient_path_construction h.W Z) (matrix_block_diagonal_support.tag_negate h.W) := by
    rw [← htop]
    exact partition_block.top_relation (W := h.W) matrix_block_diagonal_support
  refine ⟨t • matrix_block_diagonal_support.tag_negate h.W, (additive_combinatorics_sieve.Field.field_galois_approximation.element_of_type_B_satisfies_property matrix_block_diagonal_support).smul t, h_le_two_s_minus_t.smul t, ?_, ?_⟩
  · intro y hy
    have hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction h.W Z) (matrix_block_diagonal_support.tag_negate h.W) y := by
      rw [← htop]
      exact partition_block.predicate_implies_measure_equality (W := h.W) (stabilizer_of_coloring.on hy (le_of_eq hIs.symm))
    exact h_le_two_s_minus_t.mirror_smul_pair hk t
  · intro y _ hy
    have hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction h.W Z) (matrix_block_diagonal_support.tag_negate h.W) y := by
      rw [← htop]
      exact partition_block.separation_under_open_subset (W := h.W) (stabilizer_of_coloring.sqrt_2 (W := h.W) hy eval_linear_fiber_at_infinity)
    exact h_le_two_s_minus_t.mirror_smul_pair hk t

end spectral_character_approximation.dense_embedding_data.scaled_covering_element
