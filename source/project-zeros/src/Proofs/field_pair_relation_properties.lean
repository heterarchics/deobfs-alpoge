module
public import Proofs.projection_contraction_props
public import Proofs.lattice_eval_orthogonal
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.finset_sum_pair_ops
public import Proofs.rat_approximation_structure

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem field_pair_satisfies_condition (B : partition_block) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (B.top h.W) (B.tag_negate h.W) :=
  partition_block.top_relation (W := h.W) B

theorem field_pair_implies_relation (B : partition_block) {y : h.W.M.F} (hy : B.is_pull_family y) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top h.W) (B.tag_negate h.W) y := by
  haveI := h.toExt.is_dense_field_ext
  exact ((field_pair_satisfies_condition h B).witness_equivalence_under_condition).2 (modular_pair_constructions.top_apply_eq (W := h.W) hy)

theorem admissibility_of (B : partition_block) {y : h.W.M.F} (hy : is_nonpositive_on_special_set y) (hoff : B.twisted_all_steps_in_complement h.W y) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top h.W) (B.tag_negate h.W) y ∧ inner_product_form (B.top h.W) y = 0 ∧ inner_product_form (B.tag_negate h.W) y = 0 := by
  haveI := h.toExt.is_dense_field_ext
  exact orthogonal_in_cone_inner_product_zero (field_pair_satisfies_condition h B) ⟨(partition_block.apply_satisfies (W := h.W) B).1, (partition_block.top_tree_pullback_submodule (W := h.W) B).1⟩
    ⟨(partition_block.apply_satisfies (W := h.W) B).2, (partition_block.top_tree_pullback_submodule (W := h.W) B).2⟩ hoff

theorem field_pair_closed_under_addition (B : partition_block) {y y' : h.W.M.F} (hy : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top h.W) (B.tag_negate h.W) y)
    (hy' : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top h.W) (B.tag_negate h.W) y') : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top h.W) (B.tag_negate h.W) (y ⊞₂ y') :=
  (field_pair_satisfies_condition h B).between_add_closed hy hy'

theorem field_pair_scaling_preservation (B : partition_block) {c : ℝ≥0} (hc : c ≠ 0) {y : h.W.M.F}
    (hy : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top h.W) (B.tag_negate h.W) y) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (c • B.top h.W) (c • B.tag_negate h.W) ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (c • B.top h.W) (c • B.tag_negate h.W) y :=
  ⟨(field_pair_satisfies_condition h B).smul c, (field_pair_satisfies_condition h B).mirror_smul_pair hy c⟩

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
