module
public import Proofs.quotient_seminorm_projection
public import Proofs.witt_vector_rat_approx
public import Proofs.probabilistic_independence_bounds_5

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem field_ext_coprime_element_is_unit {p : h.W.M.F} (hp : global_stabilizer p) (I : Finset pair_index_type_entropy_decomposition_determinant) : (partition_block.image_finset_under_embedding_dense_module_evaluation I).bounded_prime_predicate h.W p := by
  haveI := h.is_dense_field_ext
  have h0 : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (∅ : Finset pair_index_type_entropy_decomposition_determinant) p := fun g _ _ _ => hp g
  have := h0.identity_lift_in_equivalence_class (W := h.W) (Finset.disjoint_empty_right I)
  simpa [partition_block.bounded_prime_predicate, partition_block.image_finset_under_embedding_dense_module_evaluation] using this

theorem field_ext_coprime_disjoint_unit {I J : Finset pair_index_type_entropy_decomposition_determinant} (hIJ : Disjoint I J) {u : h.W.M.F} (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J u) :
    (partition_block.image_finset_under_embedding_dense_module_evaluation I).bounded_prime_predicate h.W u := by
  haveI := h.is_dense_field_ext
  have := hu.identity_lift_in_equivalence_class (W := h.W) hIJ
  simpa [partition_block.bounded_prime_predicate, partition_block.image_finset_under_embedding_dense_module_evaluation] using this

theorem field_ext_coprime_divisibility {I : Finset pair_index_type_entropy_decomposition_determinant} {u : h.W.M.F} (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I u) : (partition_block.image_finset_under_embedding_dense_module_evaluation I).is_pull_family u := by
  simpa [partition_block.is_pull_family, partition_block.image_finset_under_embedding_dense_module_evaluation] using hu

theorem field_ext_coprime_set_nonempty (I : Finset pair_index_type_entropy_decomposition_determinant) :
    convex_cone_with_addition {y : h.W.M.F | is_nonpositive_on_special_set y ∧ (partition_block.image_finset_under_embedding_dense_module_evaluation I).is_pull_family y} := by
  have hc := (bounded_fixed_set_nonempty_closed (X := h.W.M.F) (partition_block.image_finset_under_embedding_dense_module_evaluation I)).1
  obtain ⟨_, hb, hs⟩ := h.norm_add_nonneg_smul
  refine ⟨?_, ?_, ?_⟩
  · simp only [Set.mem_setOf_eq]
    exact ⟨fun p _ => by simp, hc.zero⟩
  · intro c x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    exact ⟨hs c x hx.1, hc.smul c x hx.2⟩
  · intro x hx y hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    exact ⟨hb x y hx.1 hy.1, hc.box x hx.2 y hy.2⟩

theorem field_extension_subset_nonempty : convex_hull_like_set {y : h.W.M.F | global_stabilizer y} := by
  have hc := (special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := h.W.M.F)).1
  refine ⟨hc.zero, hc.smul, hc.box, fun x _ y _ z hz => ?_⟩
  rw [hermitian_trace_form_symmetric, (h.bilinear_additivity_and_isometry z hz x y).1, hermitian_trace_form_symmetric x z, hermitian_trace_form_symmetric y z]

theorem field_ext_decomposition {I : Finset pair_index_type_entropy_decomposition_determinant} {x : h.W.M.F} (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x) :
    h.real_cast_bound_at_level x ∈ {y : h.W.M.F | is_nonpositive_on_special_set y ∧ (partition_block.image_finset_under_embedding_dense_module_evaluation I).is_pull_family y} ∧ global_stabilizer (proj_onto_set x) ∧ x = h.real_cast_bound_at_level x ⊞₂ proj_onto_set x :=
  ⟨⟨(h.orthogonal_decomposition_properties_field_ext_galois_submodule x).1, h.field_ext_coprime_divisibility ((h.projection_preserves_membership x I (fun _ => (0 : ℕ))).1 hx)⟩,
    (h.quotient_map_is_additive_and_homogeneous x x 0 1).1, (h.orthogonal_decomposition_properties_field_ext_galois_submodule x).2.1⟩

theorem field_ext_cross_interaction (I J : Finset pair_index_type_entropy_decomposition_determinant) (hIJ : Disjoint I J) (x x' u u' : h.W.M.F) (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x)
    (hx' : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x') (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J u) (hu' : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J u') :
    (x ⊞₂ u) ⊞₂ (x' ⊞₂ u') = (x ⊞₂ x') ⊞₂ (u ⊞₂ u') ∧ fin_sum_inclusion x u = fin_sum_inclusion (proj_onto_set x) (proj_onto_set u) ∧
      fin_sum_inclusion (x ⊞₂ u) (x' ⊞₂ u') = fin_sum_inclusion x x' + fin_sum_inclusion u u' + fin_sum_inclusion (proj_onto_set x) (proj_onto_set u') + fin_sum_inclusion (proj_onto_set x') (proj_onto_set u) := by
  haveI := h.is_dense_field_ext
  have hJI : Disjoint J I := hIJ.symm
  set index_range_bounded_height_finiteness := {y : h.W.M.F | is_nonpositive_on_special_set y ∧ (partition_block.image_finset_under_embedding_dense_module_evaluation I).is_pull_family y}
  set mul_nonneg_eisenstein := {y : h.W.M.F | is_nonpositive_on_special_set y ∧ (partition_block.image_finset_under_embedding_dense_module_evaluation J).is_pull_family y}
  have nat_seq_to_real_seq : convex_cone_with_addition index_range_bounded_height_finiteness := h.field_ext_coprime_set_nonempty I
  have vec_to_int : convex_cone_with_addition mul_nonneg_eisenstein := h.field_ext_coprime_set_nonempty J
  have neg_I_squared : ∀ y ∈ index_range_bounded_height_finiteness, is_nonpositive_on_special_set y ∧ (partition_block.image_finset_under_embedding_dense_module_evaluation I).is_pull_family y := fun y hy => hy
  have neg_ones_matrix : ∀ y ∈ mul_nonneg_eisenstein, is_nonpositive_on_special_set y ∧ (partition_block.image_finset_under_embedding_dense_module_evaluation J).is_pull_family y := fun y hy => hy
  obtain ⟨field_ext_decomposition_2, h_field_ext_6, ex⟩ := h.field_ext_decomposition hx
  obtain ⟨h_filtration_component, h_field_ext_3, ex'⟩ := h.field_ext_decomposition hx'
  obtain ⟨h_field_ext_5, h_field_ext, exists_derivative_operator⟩ := h.field_ext_decomposition hu
  obtain ⟨field_ext_decomp, h_field_ext_4, derivative_witness⟩ := h.field_ext_decomposition hu'
  set submatrix_reindex := h.real_cast_bound_at_level x
  set frobenius_apply_2 := h.real_cast_bound_at_level x'
  set uniform_exponent_for_power_equality_in_number_fields := h.real_cast_bound_at_level u
  set frobenius_apply_x := h.real_cast_bound_at_level u'
  set one_point_to_k := proj_onto_set x
  set x_proj_special := proj_onto_set x'
  set pu := proj_onto_set u
  set pu' := proj_onto_set u'
  have is_pull_family_2 := fun {p : h.W.M.F} (hp : global_stabilizer p) => h.field_ext_coprime_element_is_unit hp I
  have epsilon_param := fun {p : h.W.M.F} (hp : global_stabilizer p) => h.field_ext_coprime_element_is_unit hp J
  have h_nonempty := (indexed_set_is_open_and_closed (W := h.W) (partition_block.image_finset_under_embedding_dense_module_evaluation I).I).1
  have h_finset_nonempty := (indexed_set_is_open_and_closed (W := h.W) (partition_block.image_finset_under_embedding_dense_module_evaluation J).I).1
  have twisted_steps_unique : ∀ y y' : h.W.M.F, (partition_block.image_finset_under_embedding_dense_module_evaluation I).bounded_prime_predicate h.W y → (partition_block.image_finset_under_embedding_dense_module_evaluation I).bounded_prime_predicate h.W y' →
      (partition_block.image_finset_under_embedding_dense_module_evaluation I).bounded_prime_predicate h.W (y ⊞₂ y') := by
    intro y y' hy hy'
    simp only [partition_block.bounded_prime_predicate, partition_block.image_finset_under_embedding_dense_module_evaluation, inv_one, one_smul] at hy hy' ⊢
    exact h_nonempty.box y hy y' hy'
  have h_twisted_unique : ∀ y y' : h.W.M.F, (partition_block.image_finset_under_embedding_dense_module_evaluation J).bounded_prime_predicate h.W y → (partition_block.image_finset_under_embedding_dense_module_evaluation J).bounded_prime_predicate h.W y' →
      (partition_block.image_finset_under_embedding_dense_module_evaluation J).bounded_prime_predicate h.W (y ⊞₂ y') := by
    intro y y' hy hy'
    simp only [partition_block.bounded_prime_predicate, partition_block.image_finset_under_embedding_dense_module_evaluation, inv_one, one_smul] at hy hy' ⊢
    exact h_finset_nonempty.box y hy y' hy'
  have index_embedding_2 := h.field_ext_coprime_disjoint_unit hIJ hu
  have h_field_ext_coprime := h.field_ext_coprime_disjoint_unit hIJ hu'
  have F := h.field_extension_subset_nonempty
  have h_stabilizer_closed : ∀ a b : h.W.M.F, global_stabilizer a → global_stabilizer b → global_stabilizer (a ⊞₂ b) := fun a b ha hb =>
    (special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := h.W.M.F)).1.box a ha b hb
  have A1 : x ⊞₂ u = submatrix_reindex ⊞₂ (one_point_to_k ⊞₂ u) := by
    rw [(dist_add_complement_eq field_ext_decomposition_2.1 field_ext_decomposition_2.2 (is_pull_family_2 h_field_ext_6) index_embedding_2).2, ← ex]
  have A2 : x' ⊞₂ u' = frobenius_apply_2 ⊞₂ (x_proj_special ⊞₂ u') := by
    rw [(dist_add_complement_eq h_filtration_component.1 h_filtration_component.2 (is_pull_family_2 h_field_ext_3) h_field_ext_coprime).2, ← ex']
  have B := pythagorean_set_decomposition nat_seq_to_real_seq neg_I_squared field_ext_decomposition_2 h_filtration_component (twisted_steps_unique _ _ (is_pull_family_2 h_field_ext_6) index_embedding_2) (twisted_steps_unique _ _ (is_pull_family_2 h_field_ext_3) h_field_ext_coprime)
  rw [← A1, ← A2] at B
  have C := pythagorean_set_decomposition nat_seq_to_real_seq neg_I_squared field_ext_decomposition_2 h_filtration_component (is_pull_family_2 h_field_ext_6) (is_pull_family_2 h_field_ext_3)
  rw [← ex, ← ex'] at C
  have D1 : one_point_to_k ⊞₂ u = uniform_exponent_for_power_equality_in_number_fields ⊞₂ (pu ⊞₂ one_point_to_k) := by
    rw [(dist_add_complement_eq h_field_ext_5.1 h_field_ext_5.2 (epsilon_param h_field_ext) (epsilon_param h_field_ext_6)).2, ← exists_derivative_operator, op_commutativity]
  have D2 : x_proj_special ⊞₂ u' = frobenius_apply_x ⊞₂ (pu' ⊞₂ x_proj_special) := by
    rw [(dist_add_complement_eq field_ext_decomp.1 field_ext_decomp.2 (epsilon_param h_field_ext_4) (epsilon_param h_field_ext_3)).2, ← derivative_witness, op_commutativity]
  have D := pythagorean_set_decomposition vec_to_int neg_ones_matrix h_field_ext_5 field_ext_decomp (epsilon_param (h_stabilizer_closed _ _ h_field_ext h_field_ext_6)) (epsilon_param (h_stabilizer_closed _ _ h_field_ext_4 h_field_ext_3))
  rw [← D1, ← D2] at D
  have E := pythagorean_set_decomposition vec_to_int neg_ones_matrix h_field_ext_5 field_ext_decomp (epsilon_param h_field_ext) (epsilon_param h_field_ext_4)
  rw [← exists_derivative_operator, ← derivative_witness] at E
  have h_inner_product_expand : fin_sum_inclusion (pu ⊞₂ one_point_to_k) (pu' ⊞₂ x_proj_special) = fin_sum_inclusion pu pu' + fin_sum_inclusion pu x_proj_special + (fin_sum_inclusion one_point_to_k pu' + fin_sum_inclusion one_point_to_k x_proj_special) := by
    rw [F.add _ h_field_ext_4 _ h_field_ext_3 _ (h_stabilizer_closed _ _ h_field_ext h_field_ext_6), hermitian_trace_form_symmetric (pu ⊞₂ one_point_to_k) pu', hermitian_trace_form_symmetric (pu ⊞₂ one_point_to_k) x_proj_special,
      F.add _ h_field_ext _ h_field_ext_6 _ h_field_ext_4, F.add _ h_field_ext _ h_field_ext_6 _ h_field_ext_3, hermitian_trace_form_symmetric pu' pu, hermitian_trace_form_symmetric pu' one_point_to_k,
      hermitian_trace_form_symmetric x_proj_special pu, hermitian_trace_form_symmetric x_proj_special one_point_to_k]
    ring
  have assoc_swap_sum : (pu ⊞₂ one_point_to_k) ⊞₂ (pu' ⊞₂ x_proj_special) = (pu ⊞₂ pu') ⊞₂ (one_point_to_k ⊞₂ x_proj_special) := by
    rw [convex_hull_like_set.shift_associativity F h_field_ext h_field_ext_6 (h_stabilizer_closed _ _ h_field_ext_4 h_field_ext_3), ← convex_hull_like_set.shift_associativity F h_field_ext_6 h_field_ext_4 h_field_ext_3,
      op_commutativity one_point_to_k pu', convex_hull_like_set.shift_associativity F h_field_ext_4 h_field_ext_6 h_field_ext_3, ← convex_hull_like_set.shift_associativity F h_field_ext h_field_ext_4 (h_stabilizer_closed _ _ h_field_ext_6 h_field_ext_3)]
  refine ⟨?_, ?_, ?_⟩
  ·
    have h_box_2 := nat_seq_to_real_seq.box _ field_ext_decomposition_2 _ h_filtration_component
    have h_box_instance := vec_to_int.box _ h_field_ext_5 _ field_ext_decomp
    rw [B.2.2, C.2.2, (dist_add_complement_eq h_box_2.1 h_box_2.2 (is_pull_family_2 (h_stabilizer_closed _ _ h_field_ext_6 h_field_ext_3))
        (twisted_steps_unique _ _ index_embedding_2 h_field_ext_coprime)).2.symm]
    congr 1
    rw [D.2.2, assoc_swap_sum, op_commutativity (one_point_to_k ⊞₂ x_proj_special), E.2.2,
      (dist_add_complement_eq h_box_instance.1 h_box_instance.2 (epsilon_param (h_stabilizer_closed _ _ h_field_ext h_field_ext_4)) (epsilon_param (h_stabilizer_closed _ _ h_field_ext_6 h_field_ext_3))).2]
  ·
    have bound_iterated := (pythagorean_set_decomposition nat_seq_to_real_seq neg_I_squared field_ext_decomposition_2 nat_seq_to_real_seq.zero (is_pull_family_2 h_field_ext_6) index_embedding_2).2.1
    rw [← ex, midpoint_zero_left, inner_zero_right_normed_cone_structure_3, zero_add] at bound_iterated
    have k_leq_R_bound := (pythagorean_set_decomposition vec_to_int neg_ones_matrix h_field_ext_5 vec_to_int.zero (epsilon_param h_field_ext) (epsilon_param h_field_ext_6)).2.1
    rw [← exists_derivative_operator, midpoint_zero_left, inner_zero_right_normed_cone_structure_3, zero_add] at k_leq_R_bound
    rw [bound_iterated, hermitian_trace_form_symmetric one_point_to_k u, k_leq_R_bound, hermitian_trace_form_symmetric pu one_point_to_k]
  ·
    rw [B.2.1, D.2.1, h_inner_product_expand, C.2.1, E.2.1, hermitian_trace_form_symmetric x_proj_special pu]
    ring

end Ext

end additive_combinatorics_sieve.Field
