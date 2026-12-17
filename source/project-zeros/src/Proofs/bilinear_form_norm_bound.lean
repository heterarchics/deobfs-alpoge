module

public import Proofs.bounded_admissible_set
public import Proofs.normed_cone_structure
public import Proofs.convex_cone_partial_sums
public import Proofs.projection_norm_lipschitz
public import Proofs.field_ext_coprime_decomposition

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension.analytic_inequality_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension spectral_character_approximation.matroid_extension.ring_like_structure_on_relation
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem bilinear_form_bound_analytic_inequality_bounds (h : Ext L) {I J : Finset pair_index_type_entropy_decomposition_determinant} {y z : h.W.M.F} (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y)
    (left_kernel_of_one_minus_eps : support_function_maximizer_membership J) (hz : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J z) : |inner_product_form ((construct_from_ext h).φ y) z| ≤ norm_from_origin (proj_onto_set y) * norm_from_origin z := by
  haveI := h.is_dense_field_ext
  obtain ⟨g, hg⟩ := exists_group_element_for_finset (ext_implies_approximation_and_galois_module_lifting h) I
  have hc : (construct_from_ext h).φ y = g • y := hg y hy
  have w_mem : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift 0)) ((construct_from_ext h).φ y) := span_image_preservation (ext_implies_approximation_and_galois_module_lifting h) hy
  have hd : Disjoint (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift 0)) J := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    exact left_kernel_of_one_minus_eps _ hn' m rfl
  have hip := (h.field_ext_cross_interaction _ _ hd _ _ _ _ w_mem w_mem hz hz).2.1
  rw [hip, hc, (projection_idempotent_invariant g y).1]
  calc |inner_product_form (proj_onto_set y) (proj_onto_set z)| ≤ norm_from_origin (proj_onto_set y) * norm_from_origin (proj_onto_set z) := normed_smul_metric_space.inner_le_norm_mul_norm_normed_cone_structure_3 _ _
    _ ≤ norm_from_origin (proj_onto_set y) * norm_from_origin z :=
      mul_le_mul_of_nonneg_left (field_lifting_and_implicit_function.proj_norm_monotone (special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := h.W.M.F)).1 (special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := h.W.M.F)).2 z)
        dist_nonneg

theorem norm_of_zero_is_zero_analytic_inequality_bounds (h : Ext L) : norm_from_origin (proj_onto_set (0 : h.W.M.F)) = 0 :=
  le_antisymm ((field_lifting_and_implicit_function.proj_norm_monotone (special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := h.W.M.F)).1 (special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := h.W.M.F)).2 0).trans
    (le_of_eq (dist_self _))) dist_nonneg

end spectral_character_approximation.matroid_extension.analytic_inequality_bounds
