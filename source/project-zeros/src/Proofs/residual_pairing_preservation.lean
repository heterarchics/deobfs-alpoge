module
public import Proofs.projection_contraction_props
public import Proofs.field_isometry_condition
public import Proofs.lattice_eval_orthogonal
public import Proofs.rat_integral_functional
public import Proofs.coordinate_dependence_reindex
public import Proofs.reduction_map_commutes
public import Proofs.frobenius_map_structure
public import Proofs.nonneg_scaling_support

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L) (p : place_type_measure_minkowski_constructions L)

theorem map_preserves_kernel_and_addition {u u' y : h.W.M.F} (hu : field_surj_onto h u) (hu' : field_surj_onto h u')
    (h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair u u') (h0 : u ⊞₂ u' = 0) (hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' y)
    (hr : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (h.field_map p u) (h.field_map p u')) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (h.field_map p u) (h.field_map p u') (h.field_map p y) ∧ inner_product_form (h.field_map p y) (h.field_map p u) = inner_product_form y u ∧
      h.field_map p (y ⊞₂ u) = h.field_map p y ⊞₂ h.field_map p u :=
  pairing_frobenius_structure.map_preserves_kernel_and_addition h p hu hu' h_le_two_s_minus_t h0 hk hr

theorem indexed_family_pairing {ι : Type} (s : Finset ι) (g : equiv_relabeling_as_monodromy_matrix) (I : ι → Finset pair_index_type_entropy_decomposition_determinant)
    (hI : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j)) (c : ι → ℝ≥0) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (h.field_map p (span_of_finset_pairwise s fun i => c i • (partition_block.mk g (I i)).top h.W))
      (h.field_map p (span_of_finset_pairwise s fun i => c i • (partition_block.mk g (I i)).tag_negate h.W)) :=
  pairing_frobenius_structure.indexed_family_pairing h p s g I hI c

theorem projection_commutes_with_local_section {Γ : Type} {Z : product_finite_type → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) : h.field_map p (kernel_quotient_path_construction h.W Z) = kernel_quotient_path_construction (h.A.res p.1.P) Z := by
  unfold kernel_quotient_path_construction
  exact masking_structure.res_map_compatibility h p _ (kernel_quotient_valid one_point_weighted_sum_probabilistic_independence_bounds)

theorem residual_preserves_top (B : partition_block) : h.field_map p (B.top h.W) = B.top (h.A.res p.1.P) := by
  rw [partition_block.top_eq_g_smul (W := h.W), partition_block.top_eq_g_smul (W := h.A.res p.1.P), admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def,
    masking_structure.restriction_commutes_with_map, projection_commutes_with_local_section h p (independent_family_measure.reindex_is_local _)]

theorem residual_preserves_bottom (B : partition_block) : h.field_map p (B.tag_negate h.W) = B.tag_negate (h.A.res p.1.P) := by
  unfold partition_block.tag_negate indexed_module_construction
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, masking_structure.restriction_commutes_with_map, masking_structure.res_map_compatibility h p _ (top_level_finset_satisfies_property _)]

theorem scaled_top_bottom_pairing (B : partition_block) (c : ℝ≥0) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (h.field_map p (c • B.top h.W)) (h.field_map p (c • B.tag_negate h.W)) := by
  rw [masking_structure.field_map, masking_structure.field_map, reduction_data_field_valuation_galois.commutes_with_smul, reduction_data_field_valuation_galois.commutes_with_smul, ← masking_structure.field_map, ← masking_structure.field_map, residual_preserves_top, residual_preserves_bottom]
  exact (partition_block.top_relation (W := h.A.res p.1.P) B).smul c

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
