module

public import Proofs.bounded_admissible_set
public import Proofs.group_action_isometry
public import Proofs.lattice_bilinear_reduction
public import Proofs.support_decomposition_orth
public import Proofs.submodule_measure_validity
public import Proofs.lattice_projection_approximation
public import Proofs.step_function_norm_bounds
public import Proofs.ball_truncation_lattice
public import Proofs.projection_orth_decomp

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension.uniform_exponent_and_approximation_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension.ring_like_structure_on_relation
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {p : place_type_measure_minkowski_constructions L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

private theorem step_preserves_finset_membership {J : Finset pair_index_type_entropy_decomposition_determinant} {x : h.W.M.F} (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J x) (a : ℝ) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J (step_function_structure_entropy_decomposition_determinant.of_submodule (x.step a)) := by
  intro g I' hg hd
  have e : h.W.cyclic_permutation g x = x := hx g I' hg hd
  show h.W.cyclic_permutation g (step_function_structure_entropy_decomposition_determinant.of_submodule (x.step a)) = step_function_structure_entropy_decomposition_determinant.of_submodule (x.step a)
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun b => ?_)
  rw [admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, step_function_structure_entropy_decomposition_determinant.indicator_step_value]
  split_ifs
  · simp
  · rw [← admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, e]
  · simp

private theorem preserves_finset_membership {J : Finset pair_index_type_entropy_decomposition_determinant} {w : h.W.M.F} (hw : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J w) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J w.is_rat_of := by
  intro g I' hg hd
  have e : h.W.cyclic_permutation g w = w := hw g I' hg hd
  show h.W.cyclic_permutation g w.is_rat_of = w.is_rat_of
  unfold step_function_structure_entropy_decomposition_determinant.is_rat_of
  rw [admissible_structure_entropy_decomposition_determinant.commutes_with_group_action, e]

private theorem invariant_under_step_finset_membership_invariance (n : (h.block_diagonal_matrix_house_bound_infrastructure p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) (z : h.W.M.F) :
    upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) n z.is_rat_of = upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) n z := by
  unfold upper_set
  split_ifs with hb
  · simp only [theory_with_continuous_lub.base_point, step_function_structure_entropy_decomposition_determinant.valuation_idempotent (additive_combinatorics_sieve.Field.submodule_measure_validity.sub_unit_trivial h.toExt)]
  · rfl

private theorem uniform_finset_for_list (l : List h.W.M.F) (hl : ∀ x ∈ l, ∃ I : Finset pair_index_type_entropy_decomposition_determinant, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x) :
    ∃ J₀ : Finset pair_index_type_entropy_decomposition_determinant, ∀ x ∈ l, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J₀ x := by
  classical
  induction l with
  | nil => exact ⟨∅, by simp⟩
  | cons a l ih =>
    obtain ⟨I, hI⟩ := hl a (by simp)
    obtain ⟨J, left_kernel_of_one_minus_eps⟩ := ih (fun x hx => hl x (by simp [hx]))
    refine ⟨I ∪ J, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hI.mono Finset.subset_union_left
    · exact (left_kernel_of_one_minus_eps x hx).mono Finset.subset_union_right

theorem step_composition_bounded_by_e (U : mirror_pair_structure h p ℓ A ρ o) (i : ι) {J : Finset pair_index_type_entropy_decomposition_determinant} (left_kernel_of_one_minus_eps : Disjoint U.I₀ J)
    {x : h.W.M.F} (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J x) (a : ℝ) :
    inner_product_form (U.s.constructed_extension_data.residual_map (U.mirror_pair_fn i).1).is_rat_of (step_function_structure_entropy_decomposition_determinant.of_submodule (U.s.constructed_extension_data.res.red (x.step a))).is_rat_of ≤ U.e := by
  have hm1 := additive_combinatorics_sieve.Field.submodule_measure_validity.sub_unit_trivial h.toExt
  rw [← spectral_character_approximation.dense_embedding_data.bilinear_form_reduction_general U.s.constructed_extension_data.res (U.mirror_pair_fn i).1 (x.step a)]
  have boolean_component_weight : U.s.constructed_extension_data.lub_value (U.s.constructed_extension_data.base_point (step_function_structure_entropy_decomposition_determinant.of_submodule (x.step a))) = 0 := additive_combinatorics_sieve.Field.field_galois_approximation.lattice_point_approximation.projection_kills_element _ _
  change U.s.constructed_extension_data.b (U.mirror_pair_fn i).1 (U.s.constructed_extension_data.base_point (step_function_structure_entropy_decomposition_determinant.of_submodule (x.step a))) ≤ U.e
  rw [U.s.extension_bilinear_form_formula (U.mirror_pair_fn i).1 boolean_component_weight, U.s.embedding_compatibility_equivariant_reduction_and_bilinear_forms]
  obtain ⟨J₀, hJ₀⟩ := uniform_finset_for_list U.s.node_field_element (fun z hz => let ⟨I', _, hI'⟩ := U.s.tail_span z hz; ⟨I', hI'⟩)
  obtain ⟨σ, h_sigma_fixes, h_cov_result, h_approx_field, h_integrable_15, -, half_kj_le_sig⟩ := sigma_fixes_and_maps U.s J₀ hJ₀ left_kernel_of_one_minus_eps
  have hind : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J (step_function_structure_entropy_decomposition_determinant.of_submodule (x.step a)) := step_preserves_finset_membership hx a
  have e1 := spectral_character_approximation.matroid_extension.bilinear_lipschitz_and_group_action.fixed_point_action_commutes_with_bilinear_form U.s σ h_sigma_fixes ((construct_from_ext h.toExt).φ (U.mirror_pair_fn i).1) ((construct_from_ext h.toExt).φ (step_function_structure_entropy_decomposition_determinant.of_submodule (x.step a)))
  rw [h_cov_result _ (U.line_condition i).1] at e1
  obtain ⟨g_at_base, hg0⟩ := (construct_from_ext h.toExt).spec J
  have hφ : (construct_from_ext h.toExt).φ (step_function_structure_entropy_decomposition_determinant.of_submodule (x.step a)) = g_at_base • step_function_structure_entropy_decomposition_determinant.of_submodule (x.step a) := hg0 _ hind
  have hI1 : step_function_threshold_probabilistic_independence_bounds (step_function_structure_entropy_decomposition_determinant.of_submodule (x.step a)) 1 := by
    refine ⟨by rw [step_function_structure_entropy_decomposition_determinant.indicator_step_value, if_pos (by norm_num)], fun b hb => ?_⟩
    rw [step_function_structure_entropy_decomposition_determinant.indicator_step_value, if_neg (by linarith), if_neg (by linarith)]
  have noetherian_implies_local_constancy : step_function_threshold_probabilistic_independence_bounds (σ • (construct_from_ext h.toExt).φ (step_function_structure_entropy_decomposition_determinant.of_submodule (x.step a))) 1 := by
    rw [hφ, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
    exact additive_combinatorics_sieve.Field.submodule_measure_validity.action_preserves_rat_bound h.toExt σ (additive_combinatorics_sieve.Field.submodule_measure_validity.action_preserves_rat_bound h.toExt g_at_base hI1)
  have h_w_none_eq : norm_from_origin (σ • (construct_from_ext h.toExt).φ (step_function_structure_entropy_decomposition_determinant.of_submodule (x.step a))) ≤ 1 := by
    rw [hφ, spectral_character_approximation.dense_embedding_data.support_decomposition_orthogonality.group_action_preserves_norm_group_action_properties_3, spectral_character_approximation.dense_embedding_data.support_decomposition_orthogonality.group_action_preserves_norm_group_action_properties_3]
    exact entropy_decomposition_determinant.probabilistic_independence_bounds.lattice_element_bounds_and_evaluations.unit_norm_leq_one hm1 _
  have hA : (σ • (construct_from_ext h.toExt).φ (step_function_structure_entropy_decomposition_determinant.of_submodule (x.step a))).is_rat_of ∈ bounded_admissible_set h.toExt U.r' := by
    refine ⟨step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm1 _, ⟨_, noetherian_implies_local_constancy.translate_step _⟩, ?_, h_approx_field, h_integrable_15, preserves_finset_membership (half_kj_le_sig _ hind)⟩
    exact (step_function_structure_entropy_decomposition_determinant.le_R hm1 _).trans (h_w_none_eq.trans U.one_le)
  have hμ : (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).R U.s.def_height_bounds_and_constructions_3 (σ • (construct_from_ext h.toExt).φ (step_function_structure_entropy_decomposition_determinant.of_submodule (x.step a))).is_rat_of ∈
      (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).reachable_set_iterate (bounded_admissible_set h.toExt U.r') U.s.def_height_bounds_and_constructions_3 2 :=
    Or.inl (Or.inr ⟨U.s.def_height_bounds_and_constructions_3, Set.mem_singleton _, _, hA, rfl⟩)
  have key := U.u_range_countable.degree_difference_bound _ hμ _ (U.mem i).1
  have h_transform_set : (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).R U.s.def_height_bounds_and_constructions_3 (σ • (construct_from_ext h.toExt).φ (step_function_structure_entropy_decomposition_determinant.of_submodule (x.step a))).is_rat_of =
      (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).R U.s.def_height_bounds_and_constructions_3 (σ • (construct_from_ext h.toExt).φ (step_function_structure_entropy_decomposition_determinant.of_submodule (x.step a))) :=
    invariant_under_step_finset_membership_invariance _ _
  rw [h_transform_set, e1] at key
  exact key

theorem is_zero_step_finset_membership_invariance (U : mirror_pair_structure h p ℓ A ρ o) (i : ι) : (U.mirror_pair_fn i).1.step_mean = 0 := by
  have hc : ((construct_from_ext h.toExt).φ (U.mirror_pair_fn i).1).step_mean = 0 := (U.tree_weight_function.1 _ (U.mem i).1).1
  obtain ⟨g_at_base, hg0⟩ := (construct_from_ext h.toExt).spec U.I₀
  rw [hg0 _ (U.line_condition i).1, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_2] at hc
  exact hc

end spectral_character_approximation.matroid_extension.uniform_exponent_and_approximation_bounds
