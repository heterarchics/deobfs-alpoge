module
public import Proofs.projection_module_properties
public import Proofs.field_isometry_surjection
public import Proofs.lattice_eval_orthogonal
public import Proofs.vojta_integral_functional
public import Proofs.coordinate_dependence_reindex
public import Proofs.reduction_map_commutes
public import Proofs.frobenius_pairing_preserve
public import Proofs.scale_nonneg_orthogonal

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L) (p : transcendental_witness L)

theorem frobenius_map_preserves_structure {u u' y : h.W.M.F} (hu : field_surj_onto h u) (hu' : field_surj_onto h u')
    (h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair u u') (h0 : u ⊞₂ u' = 0) (hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' y)
    (hr : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (h.field_map p u) (h.field_map p u')) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (h.field_map p u) (h.field_map p u') (h.field_map p y) ∧ fin_sum_inclusion (h.field_map p y) (h.field_map p u) = fin_sum_inclusion y u ∧
      h.field_map p (y ⊞₂ u) = h.field_map p y ⊞₂ h.field_map p u :=
  pairing_frobenius_structure.frobenius_map_preserves_structure h p hu hu' h_le_two_s_minus_t h0 hk hr

theorem pairing_of_scaled_components {ι : Type} (s : Finset ι) (g : equiv_relabeling_as_monodromy_matrix) (I : ι → Finset pair_index_type_entropy_decomposition_determinant)
    (hI : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j)) (c : ι → ℝ≥0) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (h.field_map p (span_of_finset_pairwise s fun i => c i • (partition_block.mk g (I i)).top h.W))
      (h.field_map p (span_of_finset_pairwise s fun i => c i • (partition_block.mk g (I i)).neg_2 h.W)) :=
  pairing_frobenius_structure.pairing_of_scaled_components h p s g I hI c

theorem projection_commutes_with_local_section {Γ : Type} {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) : h.field_map p (gamma_condition h.W Z) = gamma_condition (h.A.res p.1.P) Z := by
  unfold gamma_condition
  exact masking_structure.res_map_compatibility h p _ (kernel_quotient_valid one_point_weighted_sum_probabilistic_independence_bounds)

theorem residual_preserves_top (B : partition_block) : h.field_map p (B.top h.W) = B.top (h.A.res p.1.P) := by
  rw [partition_block.top_eq_g_smul (W := h.W), partition_block.top_eq_g_smul (W := h.A.res p.1.P), admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def,
    masking_structure.restriction_commutes_with_map, projection_commutes_with_local_section h p (independent_family_measure.reindex_is_local _)]

theorem residual_preserves_bottom (B : partition_block) : h.field_map p (B.neg_2 h.W) = B.neg_2 (h.A.res p.1.P) := by
  unfold partition_block.neg_2 indexed_module_construction
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, masking_structure.restriction_commutes_with_map, masking_structure.res_map_compatibility h p _ (top_level_finset_satisfies_property _)]

theorem residual_preserves_pairing_of_scaled_components (B : partition_block) (c : ℝ≥0) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (h.field_map p (c • B.top h.W)) (h.field_map p (c • B.neg_2 h.W)) := by
  rw [masking_structure.field_map, masking_structure.field_map, reduction_data_field_valuation_galois.proj_smul_x, reduction_data_field_valuation_galois.proj_smul_x, ← masking_structure.field_map, ← masking_structure.field_map, residual_preserves_top, residual_preserves_bottom]
  exact (partition_block.weight_inverse_exists (W := h.A.res p.1.P) B).smul c

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
