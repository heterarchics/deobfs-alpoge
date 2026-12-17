module

public import Proofs.ext_galois_module_lifting
public import Proofs.permutation_renaming_unpair
public import Proofs.field_ext_coprime_decomposition
public import Proofs.span_dense_approximation

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension.bilinear_form_projection_lower_bound

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem norm_of_projection_le_self (h : Ext L) (z : h.W.M.F) : norm_from_origin (proj_onto_set z) ≤ norm_from_origin z := by
  obtain ⟨-, hip, -⟩ := projection_properties_probabilistic_independence_bounds_3 (special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := h.W.M.F)).1 (special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := h.W.M.F)).2 z
  have h_triple_bound_2 : inner_product_form z (proj_onto_set z) = norm_from_origin (proj_onto_set z) ^ 2 := hip
  have h1 := (abs_le.1 (inner_le_norm_mul_norm_normed_cone_structure_3 z (proj_onto_set z))).2
  have ha : 0 ≤ norm_from_origin (proj_onto_set z) := dist_nonneg
  have hb : 0 ≤ norm_from_origin z := dist_nonneg
  nlinarith

theorem disjoint_shifted_image {I J : Finset pair_index_type_entropy_decomposition_determinant} (left_kernel_of_one_minus_eps : support_function_maximizer_membership J) : Disjoint (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift 0)) J := by
  rw [Finset.disjoint_left]
  intro n hn disjoint_not_mem
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  exact left_kernel_of_one_minus_eps _ disjoint_not_mem m rfl

theorem bilinear_form_projection_identity (h : Ext L) {I J : Finset pair_index_type_entropy_decomposition_determinant} (left_kernel_of_one_minus_eps : support_function_maximizer_membership J) {y z : h.W.M.F}
    (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y) (hz : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J z) :
    inner_product_form ((construct_from_ext h).φ y) z = inner_product_form (proj_onto_set y) (proj_onto_set z) := by
  obtain ⟨g, hg⟩ := (construct_from_ext h).spec I
  have hc : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift 0)) ((construct_from_ext h).φ y) := span_image_preservation (ext_implies_approximation_and_galois_module_lifting h) hy
  rw [(h.field_ext_cross_interaction _ J (disjoint_shifted_image left_kernel_of_one_minus_eps) _ _ z z hc hc hz hz).2.1, hg y hy, (projection_idempotent_invariant g y).1]

theorem dense_subset_membership (h : Ext L) (y : h.W.M.F) : y ∈ closure {y : h.W.M.F | exists_renaming_stabilizer_probabilistic_independence_bounds_3 y} := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨I, y', hd, -, hw⟩ := galois_sum_pairing_approximation.dense_approximation_with_step h y hε
  exact ⟨y', ⟨I, step_in_sub_implies_predicate fun t => finite_strict_complete_distance.cover_membership_implies_cover_op (hw t)⟩, hd⟩

theorem bilinear_form_lower_bound_bilinear_form_projection_lower_bound_3 (h : Ext L) {z : h.W.M.F} {J : Finset pair_index_type_entropy_decomposition_determinant} (left_kernel_of_one_minus_eps : support_function_maximizer_membership J) (hzJ : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J z)
    (y : h.W.M.F) : -(norm_from_origin (proj_onto_set y) * norm_from_origin z) ≤ inner_product_form ((construct_from_ext h).φ y) z := by
  have h1 : Continuous (construct_from_ext h).φ := (finite_strict_complete_distance.map_is_isometry_matroid_filtration_valuation (chosen_homomorphism (ext_implies_approximation_and_galois_module_lifting h))
    (fun A => chosen_hom_is_special (ext_implies_approximation_and_galois_module_lifting h) Unit A)).continuous
  have h2 : Continuous (proj_onto_set : h.W.M.F → h.W.M.F) :=
    (katet_metric_space.proj_is_lipschitz_one ((special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := h.W.M.F)).1.closed_convex_cone_implies_closed_convex_nonempty (special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := h.W.M.F)).2)).continuous
  have hcont : Continuous fun y : h.W.M.F => inner_product_form ((construct_from_ext h).φ y) z + norm_from_origin (proj_onto_set y) * norm_from_origin z :=
    (continuous_inner_product_identities_2.comp (h1.prodMk continuous_const)).add
      ((continuous_dist.comp (h2.prodMk continuous_const)).mul continuous_const)
  have hclosed : IsClosed {y : h.W.M.F | 0 ≤ inner_product_form ((construct_from_ext h).φ y) z + norm_from_origin (proj_onto_set y) * norm_from_origin z} :=
    isClosed_le continuous_const hcont
  have hsub : {y : h.W.M.F | exists_renaming_stabilizer_probabilistic_independence_bounds_3 y} ⊆
      {y : h.W.M.F | 0 ≤ inner_product_form ((construct_from_ext h).φ y) z + norm_from_origin (proj_onto_set y) * norm_from_origin z} := by
    rintro y ⟨I, hI⟩
    simp only [Set.mem_ofPred_eq]
    rw [bilinear_form_projection_identity h left_kernel_of_one_minus_eps hI hzJ]
    have e1 := (abs_le.1 (inner_le_norm_mul_norm_normed_cone_structure_3 (proj_onto_set y) (proj_onto_set z))).1
    have e2 := norm_of_projection_le_self h z
    have eval_rename_sum_inr_eq_aeval_map : 0 ≤ norm_from_origin (proj_onto_set y) := dist_nonneg
    nlinarith
  have := closure_minimal hsub hclosed (dense_subset_membership h y)
  simp only [Set.mem_ofPred_eq] at this
  linarith

end spectral_character_approximation.matroid_extension.bilinear_form_projection_lower_bound
