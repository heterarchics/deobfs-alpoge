module

public import Proofs.kernel_equivariance_local

public import Proofs.setoid_kernel_lattice

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ Δ : Type}

section permutation_encoding_structure

variable {I J : Finset pair_index_type_entropy_decomposition_determinant}

private theorem W_F_composition_identity (I : Finset pair_index_type_entropy_decomposition_determinant) : gamma_condition W (coordinate_projection_probabilistic_independence_bounds I) = W.F (path_x.F (submodule_family_from_aux I)) := by
  rw [gamma_condition, ker_indicator_eq_partition]

private theorem disjoint_relation_preservation {I D : Finset pair_index_type_entropy_decomposition_determinant} {x : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_valid_path I)
    (h : Disjoint I D) : valid_params_probabilistic_independence_bounds (gamma_condition W (coordinate_projection_probabilistic_independence_bounds D)) (indexed_module_construction W D) (W.F x) := by
  rw [W_F_composition_identity]
  show fin_sum_inclusion (W.F x) (W.F (path_x.F (submodule_family_from_aux D))) + fin_sum_inclusion (W.F x) (W.F (path_x.transcendence_degree ⊤ D)) = 0
  rw [W.F_orthogonal_disjoint_support hx (path_x.map_F_preserves_support le_rfl) h, W.F_orthogonal_disjoint_support hx (path_x.map_preserves_support_admissible_path_inner_product le_top) h, add_zero]

private theorem top_apply_eq {I D : Finset pair_index_type_entropy_decomposition_determinant} (h : Disjoint I D) :
    valid_params_probabilistic_independence_bounds (gamma_condition W (coordinate_projection_probabilistic_independence_bounds D)) (indexed_module_construction W D) (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I)) :=
  W_F_composition_identity (W := W) I ▸ disjoint_relation_preservation (path_x.map_F_preserves_support le_rfl) h

theorem W_union_decomposition (hd : Disjoint I J) : gamma_condition W (coordinate_projection_probabilistic_independence_bounds (I ∪ J)) = gamma_condition W (coordinate_projection_probabilistic_independence_bounds I) ⊞₂ gamma_condition W (coordinate_projection_probabilistic_independence_bounds J) := by
  rw [← (indep_pair_map_add_and_orthogonal (indep_of_disjoint_index_sets (independent_family_measure.depends_on_projection I)
    (independent_family_measure.depends_on_projection J) hd)).1, gamma_condition, gamma_condition, ker_pair_eq_inf, ker_indicator_eq_partition, ker_indicator_eq_partition, ker_indicator_eq_partition, union_eq_inf]

theorem union_decomposition (hd : Disjoint I J) : indexed_module_construction W (I ∪ J) = indexed_module_construction W I ⊞₂ indexed_module_construction W J := by
  refine (congrArg W.F (funext fun t => ?_)).trans <|
    W.add I J _ _ (path_x.map_preserves_support_admissible_path_inner_product le_top) (path_x.map_preserves_support_admissible_path_inner_product le_top) hd
  simp only [path_x.transcendence_degree, path_x.add, union_eq_sup]; split_ifs <;> first | rfl | simp

theorem pairing_holds (I : Finset pair_index_type_entropy_decomposition_determinant) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I)) (indexed_module_construction W I) :=
  W_F_composition_identity (W := W) I ▸ W.F_partition_orthogonality I

theorem I_decomposition (hd : Disjoint I J) : indexed_module_construction W I = gamma_condition W (coordinate_projection_probabilistic_independence_bounds J) ⊞₂ indexed_module_construction W (I ∪ J) := by
  rw [union_decomposition hd, op_commutativity]
  exact (valid_params_probabilistic_independence_bounds.of_stab ((op_commutativity _ _).trans (pairing_holds J))
    (disjoint_relation_preservation (path_x.map_preserves_support_admissible_path_inner_product le_top) hd).symm).symm

theorem top_eq_g_smul (hd : Disjoint I J) : gamma_condition W (coordinate_projection_probabilistic_independence_bounds I) = gamma_condition W (coordinate_projection_probabilistic_independence_bounds (I ∪ J)) ⊞₂ indexed_module_construction W J := by
  rw [W_union_decomposition hd]; exact (valid_params_probabilistic_independence_bounds.of_stab (pairing_holds J) (top_apply_eq hd)).symm

theorem membership_implies_pairing {S : W.M.Sub Unit} (h : S ∈ W.M.compatible_subring_structure (step_function_set path_x.exact_normal_structure W.F I) Unit) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I)) (indexed_module_construction W I) S := by
  rw [W_F_composition_identity]
  refine finite_strict_complete_distance.relation_closed_under_generated_sub (W.F_partition_orthogonality I) (W.F_d_vanishes ⟨I, path_x.map_F_preserves_support le_rfl⟩).1 ?_ h
  rintro U ⟨x, a, -, hx, rfl⟩
  simpa only [path_x.add_zero_eq] using
    W.F_triple_orthogonality hx (path_x.monotone_on_empty (I := ∅)) (Finset.disjoint_empty_right I) a

theorem condition_implies_pairing {S : W.M.Sub Unit} (h : is_disjoint_from W I S) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I)) (indexed_module_construction W I) S := by
  rw [W_F_composition_identity]
  refine finite_strict_complete_distance.relation_closed_under_generated_sub (W.F_partition_orthogonality I) (W.F_d_vanishes ⟨I, path_x.map_F_preserves_support le_rfl⟩).1 ?_ h
  rintro U ⟨I', hd, x, a, -, hx, rfl⟩
  simpa only [path_x.add_comm', path_x.add_zero_eq] using W.F_triple_orthogonality (path_x.monotone_on_empty (I := I)) hx hd a

theorem renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.transitive_via [W.IsDense] {y : W.M.F} (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I)) (indexed_module_construction W I) y := by
  obtain ⟨α, α₀, α₁⟩ := admissible_structure_entropy_decomposition_determinant.IsDense.tower_one_lower_bound W
  rw [(pairing_holds I).witness_equivalence_under_condition]
  refine (relation_set_is_closed _ _).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨J, z, hz, -, feasible_set_def⟩ := finite_step_approximation_probabilistic_independence_bounds_3 y (half_pos hε)
  have hID : Disjoint I (J \ I) := Finset.disjoint_sdiff
  have h_gamma_bound_8 := pairing_holds (W := W) (J \ I)
  have h_alg_transfer : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (indexed_module_construction W (J \ I)) (gamma_condition W (coordinate_projection_probabilistic_independence_bounds (J \ I))) := (op_commutativity _ _).trans h_gamma_bound_8
  have h_outer_measure := pairing_holds (W := W) (I ∪ J \ I)
  have pm := W_union_decomposition (W := W) hID ▸ valid_params_probabilistic_independence_bounds.box h_gamma_bound_8 (top_apply_eq hID) (zero_mem_congruence_set_proved h_gamma_bound_8)
  have pm' := union_decomposition (W := W) hID ▸
    valid_params_probabilistic_independence_bounds.box h_gamma_bound_8 (disjoint_relation_preservation (path_x.map_preserves_support_admissible_path_inner_product le_top) hID) (zero_mem_congruence_set_proved h_alg_transfer).symm
  have h_proj_preserves_relation := finite_strict_complete_distance.proj_preserves_relation α₀ α₁ h_gamma_bound_8
    (W_F_composition_identity (W := W) _ ▸ (W.F_d_vanishes ⟨_, path_x.map_F_preserves_support le_rfl⟩).1) h_outer_measure
    (h_gamma_bound_8.witness_equivalence_under_condition.2 pm) (h_gamma_bound_8.witness_equivalence_under_condition.2 pm') (condition_implies_pairing <| renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.identity_lift_in_equivalence_class h hID.symm ·)
  have galois_span := normed_smul_metric_space.relation_pair_compatibility h_alg_transfer h_outer_measure pm.symm pm'.symm
  have transitive_via := (show step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair _ _ from galois_span.1).witness_equivalence_under_condition.2
    (galois_span.2 _ (h_gamma_bound_8.witness_equivalence_under_condition.1 h_proj_preserves_relation).symm (katet_metric_space.proj_mem (relation_set_is_compact h_outer_measure) y))
  rw [← top_eq_g_smul hID, op_commutativity, ← I_decomposition hID] at transitive_via
  refine ⟨_, (pairing_holds I).witness_equivalence_under_condition.1 transitive_via, (katet_metric_space.proj_minimizes_distance_convex_geometry_busemann (relation_set_is_compact h_outer_measure) y
    (h_outer_measure.witness_equivalence_under_condition.1 fun t => membership_implies_pairing (finite_strict_complete_distance.mulSet_mono (membership_monotone_in_index_probabilistic_independence_bounds ?_)
      (finite_strict_complete_distance.generated_submodule_in_closure_matroid_filtration_valuation_3 (feasible_set_def t))))).trans_lt (hz.trans_lt (half_lt_self hε))⟩
  rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right

end permutation_encoding_structure

namespace partition_block

private theorem map_preserves_bot_module_map_teichmuller (g : equiv_relabeling_as_monodromy_matrix) : (⊥ : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant).move g.1 = ⊥ :=
  Setoid.ext fun a b => by rw [tree_node_tree_pullback_submodule.move]; simp

private theorem top_move_eq_top_block_move_decomposition (g : equiv_relabeling_as_monodromy_matrix) : (⊤ : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant).move g.1 = ⊤ :=
  Setoid.ext fun a b => by rw [tree_node_tree_pullback_submodule.move]

theorem Is.top {B : partition_block} {Z : saturation_set → Γ} (h : B.Is Z) : B.top W = gamma_condition W Z := by
  simp only [partition_block.top, gamma_condition, show Setoid.ker Z = B.projection_2 from h]

theorem top_eq_g_smul (B : partition_block) : B.top W = B.g • gamma_condition W (coordinate_projection_probabilistic_independence_bounds B.I) := by
  rw [W_equivariance B.g (independent_family_measure.reindex_is_local B.I)]
  simp only [partition_block.top, gamma_condition, ker_action_eq_move, ker_indicator_eq_partition, partition_block.projection_2]

theorem weight_inverse_exists (B : partition_block) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (B.top W) (B.neg_2 W) :=
  (partition_block.top_eq_g_smul (W := W) B) ▸ invariant_under_group_action B.g (pairing_holds B.I)

theorem move_top_equivariance (g : equiv_relabeling_as_monodromy_matrix) (B : partition_block) :
    (B.move g).top W = g • B.top W ∧ (B.move g).neg_2 W = g • B.neg_2 W := by
  simp [partition_block.top_eq_g_smul, partition_block.neg_2, partition_block.move, mul_smul]

theorem congr_block_move_decomposition_3 {B B' : partition_block} (h : B.block_to_move_alt = B'.block_to_move_alt) : B.neg_2 W = B'.neg_2 W := by
  simp only [partition_block.neg_2, indexed_module_construction]; repeat rw [smul_F_eq_F_move _ ⟨_, path_x.map_preserves_support_admissible_path_inner_product le_top⟩]
  congr 1; funext t; simp only [path_x.move, path_x.transcendence_degree, top_inf_eq]
  split_ifs <;> first | exact h | rw [map_preserves_bot_module_map_teichmuller, map_preserves_bot_module_map_teichmuller] | rw [top_move_eq_top_block_move_decomposition, top_move_eq_top_block_move_decomposition]

theorem congr_block_move_decomposition_4 {B B' : partition_block} (h : B.projection_2 = B'.projection_2) (h' : B.block_to_move_alt = B'.block_to_move_alt) (y : W.M.F) :
    B.bounded_prime_predicate W y ↔ B'.bounded_prime_predicate W y := by
  suffices ∀ {B B' : partition_block}, B.projection_2 = B'.projection_2 → B.block_to_move_alt = B'.block_to_move_alt → partition_block.bounded_prime_predicate W B y → partition_block.bounded_prime_predicate W B' y from
    ⟨this h h', this h.symm h'.symm⟩
  intro B B' boolean_component_weight hc hy
  have back {V U} (e : tree_node_tree_pullback_submodule.move B.g.1 V = tree_node_tree_pullback_submodule.move B'.g.1 U) : tree_node_tree_pullback_submodule.move (B'.g⁻¹ * B.g).1 V = U :=
    (congrArg (tree_node_tree_pullback_submodule.move (B'.g⁻¹).1) e).trans (congrArg (tree_node_tree_pullback_submodule.move ·.1 U) (inv_mul_cancel B'.g))
  simpa only [partition_block.bounded_prime_predicate, smul_smul, mul_assoc, mul_inv_cancel, mul_one] using
    all_steps_in_complement_family.move (back boolean_component_weight) (back hc) hy

theorem top_tree_pullback_submodule (B : partition_block) : B.is_pull_family (B.top W) ∧ B.is_pull_family (B.neg_2 W) := by
  simp only [partition_block.is_pull_family, partition_block.top_eq_g_smul, partition_block.neg_2, inv_smul_smul, gamma_condition, ker_indicator_eq_partition, indexed_module_construction]
  exact ⟨lifted_element_satisfies_predicate (path_x.map_F_preserves_support le_rfl), lifted_element_satisfies_predicate (path_x.map_preserves_support_admissible_path_inner_product le_top)⟩

theorem matrix_split_data.symm {B B₁ B₂ : partition_block} (h : B.matrix_split_data B₁ B₂) : B.matrix_split_data B₂ B₁ := by
  obtain ⟨g, I, J, hd, a, b, c, d, e, f⟩ := h
  exact ⟨g, J, I, hd.symm, c, d, a, b, by rwa [Finset.union_comm], by rwa [Finset.union_comm]⟩

theorem matrix_split_data.two_element_finset {B B₁ B₂ : partition_block} (h : B.matrix_split_data B₁ B₂) : B.top W = B₁.top W ⊞₂ B₂.top W ∧
    B.neg_2 W = B₁.neg_2 W ⊞₂ B₂.neg_2 W ∧ B₁.neg_2 W = B₂.top W ⊞₂ B.neg_2 W := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  have top {C : partition_block} {I : Finset pair_index_type_entropy_decomposition_determinant} (boolean_component_weight : C.projection_2 = ({ g := g, I := I } : partition_block).projection_2) :
      C.top W = g • gamma_condition W (coordinate_projection_probabilistic_independence_bounds I) := by simp only [partition_block.top, boolean_component_weight]; exact partition_block.top_eq_g_smul _
  have neg {C : partition_block} {I : Finset pair_index_type_entropy_decomposition_determinant} (hc : C.block_to_move_alt = ({ g := g, I := I } : partition_block).block_to_move_alt) :
      C.neg_2 W = g • indexed_module_construction W I := partition_block.congr_block_move_decomposition_3 hc
  refine ⟨?_, ?_, ?_⟩
  · rw [top h, top h₁, top h₂, probabilistic_independence_bounds.W_union_decomposition hd, smul_add_distributive]
  · rw [neg h', neg h₁', neg h₂', probabilistic_independence_bounds.union_decomposition hd, smul_add_distributive]
  · rw [neg h₁', top h₂, neg h', probabilistic_independence_bounds.I_decomposition hd, smul_add_distributive]

theorem matrix_split_data.on {B B₁ B₂ : partition_block} (h : B.matrix_split_data B₁ B₂) {y : W.M.F} (hy : B₁.is_pull_family y) : B.is_pull_family y := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  exact (boundary_relation_iff h h' y).2 fun k I' hr hdis =>
    (boundary_relation_iff h₁ h₁' y).1 hy k I' hr (hdis.mono_left Finset.subset_union_left)

theorem matrix_split_data.identity_lift_in_equivalence_class {B B₁ B₂ : partition_block} (h : B.matrix_split_data B₁ B₂) {y : W.M.F} (hy : B.bounded_prime_predicate W y) :
    B₁.bounded_prime_predicate W y := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  exact (partition_block.congr_block_move_decomposition_4 h₁ h₁' y).2
    (all_steps_in_complement_family.mono ((partition_block.congr_block_move_decomposition_4 h h' y).1 hy) Finset.subset_union_left)

theorem set_properties (B : partition_block) : convex_cone_with_addition {y | B.bounded_prime_predicate W y} ∧ IsClosed {y | B.bounded_prime_predicate W y} := by
  obtain ⟨cone, closed⟩ := indexed_set_is_open_and_closed (W := W) B.I
  refine ⟨⟨?_, fun c x hx => ?_, fun x hx y hy => ?_⟩,
    closed.preimage (isometry_smul W.M.F B.g⁻¹).continuous⟩
  · exact (smul_zero_eq_zero_indexed_family_kernel_3 (X := W.M.F) B.g⁻¹ ▸ cone.zero :)
  · exact (scalar_mul_commute_probabilistic_independence_bounds W B.g⁻¹ c x ▸ cone.smul c _ hx :)
  · exact (smul_add_distributive B.g⁻¹ x y ▸ cone.box _ hx _ hy :)

private theorem from_scaled {B : partition_block} {y : W.M.F}
    (h : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (gamma_condition W (coordinate_projection_probabilistic_independence_bounds B.I)) (indexed_module_construction W B.I) (B.g⁻¹ • y)) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top W) (B.neg_2 W) y := by
  have exists_structure_with_range_property := relation_invariant_under_group_action_probabilistic_independence_bounds B.g h
  rwa [smul_inv_smul, ← partition_block.top_eq_g_smul] at exists_structure_with_range_property

theorem implies_block_move_decomposition {B : partition_block} {y : W.M.F} (h : B.bounded_prime_predicate W y) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top W) (B.neg_2 W) y :=
  from_scaled fun a => condition_implies_pairing (h a)

end partition_block

variable [W.IsDense]

theorem partition_block.matrix_split_data.split_component_satisfies_predicate {B B₁ B₂ : partition_block} (h : B.matrix_split_data B₁ B₂) {y : W.M.F} (hy : B₂.is_pull_family y) :
    B₁.bounded_prime_predicate W y := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  exact (partition_block.congr_block_move_decomposition_4 h₁ h₁' y).2 (renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.identity_lift_in_equivalence_class ((partition_block.boundary_relation_iff h₂ h₂' y).1 hy) hd)

theorem stabilizer_of_coloring.identity_lift_in_equivalence_class {Z : saturation_set → Γ} {y : W.M.F} (h : stabilizer_of_coloring Z y) {B : partition_block} (one_point_weighted_sum_probabilistic_independence_bounds : B.is_compatible_with Z) : B.bounded_prime_predicate W y := by
  obtain ⟨⟨J, left_kernel_of_one_minus_eps⟩, hle⟩ := independent_family_measure.move_inverse_eq_default B ▸ independent_family_measure.preserved_under_move_independent_family_measure_3 one_point_weighted_sum_probabilistic_independence_bounds B.g⁻¹
  have dep : DependsOn (loc_action B.g⁻¹ Z) ((J \ B.I : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
    depends_on_iff_ker_partition.2 (show submodule_family_from_aux (J \ B.I) ≤ _ from
      sdiff_eq_sup J B.I ▸ sup_le (depends_on_iff_ker_partition.1 left_kernel_of_one_minus_eps) hle)
  exact renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.identity_lift_in_equivalence_class (fun k I' hr hdis =>
    stabilizer_of_coloring.smul h B.g⁻¹ k (Renaming.renaming_fixes_independent_probabilistic_independence_bounds hr hdis.symm dep))
    (Finset.disjoint_sdiff : Disjoint B.I (J \ B.I))

theorem partition_block.predicate_implies_measure_equality {B : partition_block} {y : W.M.F} (h : B.is_pull_family y) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top W) (B.neg_2 W) y :=
  partition_block.from_scaled (renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.transitive_via h)

theorem partition_block.measure_additive_on_valuation {B : partition_block} {x y : W.M.F} (hx : B.is_pull_family x) (hy : B.is_pull_family y) :
    fin_sum_inclusion (B.top W) (x ⊞₂ y) = fin_sum_inclusion (B.top W) x + fin_sum_inclusion (B.top W) y :=
  step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.bilinear_addition_formula (partition_block.weight_inverse_exists B) (partition_block.predicate_implies_measure_equality hx) (partition_block.predicate_implies_measure_equality hy)

theorem measure_additive_on_valuation [Fintype Γ] {E : saturation_set → Γ} (hE : proper_analytic_action_data E) {x y : W.M.F} (hx : stabilizer_of_coloring E x)
    (hy : stabilizer_of_coloring E y) :
    fin_sum_inclusion (gamma_condition W E) (x ⊞₂ y) = fin_sum_inclusion (gamma_condition W E) x + fin_sum_inclusion (gamma_condition W E) y := by
  obtain ⟨I, hI⟩ := hE.1
  obtain ⟨B, hB, -⟩ := proper_analytic_action_data.dep_surjective_index hE <| indep_of_disjoint_index_sets
    (Z' := fun _ => ()) (I' := ∅) hI (fun _ _ _ => rfl) I.disjoint_empty_right
  rw [← partition_block.Is.top hB]
  exact partition_block.measure_additive_on_valuation (stabilizer_of_coloring.on hx hB.ge) (stabilizer_of_coloring.on hy hB.ge)

end entropy_decomposition_determinant.probabilistic_independence_bounds
