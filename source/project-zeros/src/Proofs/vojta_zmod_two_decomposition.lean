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

private theorem W_F_composition_identity (I : Finset pair_index_type_entropy_decomposition_determinant) : kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I) = W.F (path_x.F (rescaled_eta I)) := by
  rw [kernel_quotient_path_construction, ker_indicator_eq_partition]

private theorem disjoint_relation_preservation {I D : Finset pair_index_type_entropy_decomposition_determinant} {x : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_valid_path I)
    (h : Disjoint I D) : valid_params_probabilistic_independence_bounds (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds D)) (indexed_module_construction W D) (W.F x) := by
  rw [W_F_composition_identity]
  show inner_product_form (W.F x) (W.F (path_x.F (rescaled_eta D))) + inner_product_form (W.F x) (W.F (path_x.transcendence_degree ⊤ D)) = 0
  rw [W.F_orthogonal_disjoint_support hx (path_x.map_F_preserves_support le_rfl) h, W.F_orthogonal_disjoint_support hx (path_x.map_preserves_support_admissible_path_inner_product le_top) h, add_zero]

private theorem top_apply_eq {I D : Finset pair_index_type_entropy_decomposition_determinant} (h : Disjoint I D) :
    valid_params_probabilistic_independence_bounds (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds D)) (indexed_module_construction W D) (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I)) :=
  W_F_composition_identity (W := W) I ▸ disjoint_relation_preservation (path_x.map_F_preserves_support le_rfl) h

theorem W_union_decomposition (hd : Disjoint I J) : kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (I ∪ J)) = kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I) ⊞₂ kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds J) := by
  rw [← (indep_pair_map_add_and_orthogonal (indep_of_disjoint_index_sets (independent_family_measure.depends_on_projection I)
    (independent_family_measure.depends_on_projection J) hd)).1, kernel_quotient_path_construction, kernel_quotient_path_construction, ker_pair_eq_inf, ker_indicator_eq_partition, ker_indicator_eq_partition, ker_indicator_eq_partition, union_eq_inf]

theorem union_decomposition (hd : Disjoint I J) : indexed_module_construction W (I ∪ J) = indexed_module_construction W I ⊞₂ indexed_module_construction W J := by
  refine (congrArg W.F (funext fun t => ?_)).trans <|
    W.add I J _ _ (path_x.map_preserves_support_admissible_path_inner_product le_top) (path_x.map_preserves_support_admissible_path_inner_product le_top) hd
  simp only [path_x.transcendence_degree, path_x.add, union_eq_sup]; split_ifs <;> first | rfl | simp

theorem pairing_holds (I : Finset pair_index_type_entropy_decomposition_determinant) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I)) (indexed_module_construction W I) :=
  W_F_composition_identity (W := W) I ▸ W.F_partition_orthogonality I

theorem I_decomposition (hd : Disjoint I J) : indexed_module_construction W I = kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds J) ⊞₂ indexed_module_construction W (I ∪ J) := by
  rw [union_decomposition hd, op_commutativity]
  exact (valid_params_probabilistic_independence_bounds.of_stab ((op_commutativity _ _).trans (pairing_holds J))
    (disjoint_relation_preservation (path_x.map_preserves_support_admissible_path_inner_product le_top) hd).symm).symm

theorem top_eq_g_smul (hd : Disjoint I J) : kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I) = kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (I ∪ J)) ⊞₂ indexed_module_construction W J := by
  rw [W_union_decomposition hd]; exact (valid_params_probabilistic_independence_bounds.of_stab (pairing_holds J) (top_apply_eq hd)).symm

theorem membership_implies_pairing {S : W.M.Sub Unit} (h : S ∈ W.M.sub_approximation_closure (step_function_set path_x.is_admissible_path_admissible_path_inner_product W.F I) Unit) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I)) (indexed_module_construction W I) S := by
  rw [W_F_composition_identity]
  refine finite_strict_complete_distance.relation_closed_under_generated_sub (W.F_partition_orthogonality I) (W.F_d_vanishes ⟨I, path_x.map_F_preserves_support le_rfl⟩).1 ?_ h
  rintro U ⟨x, a, -, hx, rfl⟩
  simpa only [path_x.add_zero_eq] using
    W.F_triple_orthogonality hx (path_x.monotone_on_empty (I := ∅)) (Finset.disjoint_empty_right I) a

theorem condition_implies_pairing {S : W.M.Sub Unit} (h : is_disjoint_from W I S) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I)) (indexed_module_construction W I) S := by
  rw [W_F_composition_identity]
  refine finite_strict_complete_distance.relation_closed_under_generated_sub (W.F_partition_orthogonality I) (W.F_d_vanishes ⟨I, path_x.map_F_preserves_support le_rfl⟩).1 ?_ h
  rintro U ⟨I', hd, x, a, -, hx, rfl⟩
  simpa only [path_x.add_comm', path_x.add_zero_eq] using W.F_triple_orthogonality (path_x.monotone_on_empty (I := I)) hx hd a

theorem renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.transitive_via [W.IsDense] {y : W.M.F} (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I)) (indexed_module_construction W I) y := by
  obtain ⟨α, α₀, α₁⟩ := admissible_structure_entropy_decomposition_determinant.IsDense.lambda_at_least_100 W
  rw [(pairing_holds I).witness_equivalence_under_condition]
  refine (relation_set_is_closed _ _).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨J, z, hz, -, feasible_set_def⟩ := finite_step_approximation_probabilistic_independence_bounds_3 y (half_pos hε)
  have hID : Disjoint I (J \ I) := Finset.disjoint_sdiff
  have h_gamma_bound_6 := pairing_holds (W := W) (J \ I)
  have h_alg_transfer : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (indexed_module_construction W (J \ I)) (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (J \ I))) := (op_commutativity _ _).trans h_gamma_bound_6
  have h_outer_measure := pairing_holds (W := W) (I ∪ J \ I)
  have pm := W_union_decomposition (W := W) hID ▸ valid_params_probabilistic_independence_bounds.box h_gamma_bound_6 (top_apply_eq hID) (xor_zero_implies_opposite_elements h_gamma_bound_6)
  have pm' := union_decomposition (W := W) hID ▸
    valid_params_probabilistic_independence_bounds.box h_gamma_bound_6 (disjoint_relation_preservation (path_x.map_preserves_support_admissible_path_inner_product le_top) hID) (xor_zero_implies_opposite_elements h_alg_transfer).symm
  have h_proj_preserves_relation := finite_strict_complete_distance.proj_preserves_relation α₀ α₁ h_gamma_bound_6
    (W_F_composition_identity (W := W) _ ▸ (W.F_d_vanishes ⟨_, path_x.map_F_preserves_support le_rfl⟩).1) h_outer_measure
    (h_gamma_bound_6.witness_equivalence_under_condition.2 pm) (h_gamma_bound_6.witness_equivalence_under_condition.2 pm') (condition_implies_pairing <| renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.sqrt_2 h hID.symm ·)
  have open_ball := normed_smul_metric_space.relation_pair_compatibility h_alg_transfer h_outer_measure pm.symm pm'.symm
  have transitive_via := (show step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair _ _ from open_ball.1).witness_equivalence_under_condition.2
    (open_ball.2 _ (h_gamma_bound_6.witness_equivalence_under_condition.1 h_proj_preserves_relation).symm (katet_metric_space.proj_mem (relation_set_is_compact h_outer_measure) y))
  rw [← top_eq_g_smul hID, op_commutativity, ← I_decomposition hID] at transitive_via
  refine ⟨_, (pairing_holds I).witness_equivalence_under_condition.1 transitive_via, (katet_metric_space.proj_minimizes_distance_convex_geometry_busemann (relation_set_is_compact h_outer_measure) y
    (h_outer_measure.witness_equivalence_under_condition.1 fun t => membership_implies_pairing (finite_strict_complete_distance.monotone_in_subring (membership_monotone_in_index_probabilistic_independence_bounds ?_)
      (finite_strict_complete_distance.generated_submodule_in_closure_matroid_filtration_valuation_3 (feasible_set_def t))))).trans_lt (hz.trans_lt (half_lt_self hε))⟩
  rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right

end permutation_encoding_structure

namespace partition_block

private theorem map_preserves_bot_module_map_teichmuller (g : equiv_relabeling_as_monodromy_matrix) : (⊥ : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant).move g.1 = ⊥ :=
  Setoid.ext fun a b => by rw [tree_node_tree_pullback_submodule.move]; simp

private theorem top_move_eq_top_block_move_decomposition (g : equiv_relabeling_as_monodromy_matrix) : (⊤ : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant).move g.1 = ⊤ :=
  Setoid.ext fun a b => by rw [tree_node_tree_pullback_submodule.move]

theorem Is.top {B : partition_block} {Z : product_finite_type → Γ} (h : B.Is Z) : B.top W = kernel_quotient_path_construction W Z := by
  simp only [partition_block.top, kernel_quotient_path_construction, show Setoid.ker Z = B.block_to_move from h]

theorem top_eq_g_smul (B : partition_block) : B.top W = B.g • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds B.I) := by
  rw [W_equivariance B.g (independent_family_measure.reindex_is_local B.I)]
  simp only [partition_block.top, kernel_quotient_path_construction, ker_action_eq_move, ker_indicator_eq_partition, partition_block.block_to_move]

theorem top_relation (B : partition_block) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (B.top W) (B.tag_negate W) :=
  (partition_block.top_eq_g_smul (W := W) B) ▸ invariant_under_group_action B.g (pairing_holds B.I)

theorem move_top_equivariance (g : equiv_relabeling_as_monodromy_matrix) (B : partition_block) :
    (B.move g).top W = g • B.top W ∧ (B.move g).tag_negate W = g • B.tag_negate W := by
  simp [partition_block.top_eq_g_smul, partition_block.tag_negate, partition_block.move, mul_smul]

theorem congr_block_move_decomposition_3 {B B' : partition_block} (h : B.block_to_move_alt = B'.block_to_move_alt) : B.tag_negate W = B'.tag_negate W := by
  simp only [partition_block.tag_negate, indexed_module_construction]; repeat rw [smul_F_eq_F_move _ ⟨_, path_x.map_preserves_support_admissible_path_inner_product le_top⟩]
  congr 1; funext t; simp only [path_x.move, path_x.transcendence_degree, top_inf_eq]
  split_ifs <;> first | exact h | rw [map_preserves_bot_module_map_teichmuller, map_preserves_bot_module_map_teichmuller] | rw [top_move_eq_top_block_move_decomposition, top_move_eq_top_block_move_decomposition]

theorem congr_block_move_decomposition_4 {B B' : partition_block} (h : B.block_to_move = B'.block_to_move) (h' : B.block_to_move_alt = B'.block_to_move_alt) (y : W.M.F) :
    B.twisted_all_steps_in_complement W y ↔ B'.twisted_all_steps_in_complement W y := by
  suffices ∀ {B B' : partition_block}, B.block_to_move = B'.block_to_move → B.block_to_move_alt = B'.block_to_move_alt → partition_block.twisted_all_steps_in_complement W B y → partition_block.twisted_all_steps_in_complement W B' y from
    ⟨this h h', this h.symm h'.symm⟩
  intro B B' boolean_component_weight hc hy
  have back {V U} (e : tree_node_tree_pullback_submodule.move B.g.1 V = tree_node_tree_pullback_submodule.move B'.g.1 U) : tree_node_tree_pullback_submodule.move (B'.g⁻¹ * B.g).1 V = U :=
    (congrArg (tree_node_tree_pullback_submodule.move (B'.g⁻¹).1) e).trans (congrArg (tree_node_tree_pullback_submodule.move ·.1 U) (inv_mul_cancel B'.g))
  simpa only [partition_block.twisted_all_steps_in_complement, smul_smul, mul_assoc, mul_inv_cancel, mul_one] using
    all_steps_in_complement_family.move (back boolean_component_weight) (back hc) hy

theorem top_tree_pullback_submodule (B : partition_block) : B.is_pull_family (B.top W) ∧ B.is_pull_family (B.tag_negate W) := by
  simp only [partition_block.is_pull_family, partition_block.top_eq_g_smul, partition_block.tag_negate, inv_smul_smul, kernel_quotient_path_construction, ker_indicator_eq_partition, indexed_module_construction]
  exact ⟨lifted_element_satisfies_predicate (path_x.map_F_preserves_support le_rfl), lifted_element_satisfies_predicate (path_x.map_preserves_support_admissible_path_inner_product le_top)⟩

theorem matrix_split_data.symm {B B₁ B₂ : partition_block} (h : B.matrix_split_data B₁ B₂) : B.matrix_split_data B₂ B₁ := by
  obtain ⟨g, I, J, hd, a, b, c, d, e, f⟩ := h
  exact ⟨g, J, I, hd.symm, c, d, a, b, by rwa [Finset.union_comm], by rwa [Finset.union_comm]⟩

theorem matrix_split_data.two_element_finset {B B₁ B₂ : partition_block} (h : B.matrix_split_data B₁ B₂) : B.top W = B₁.top W ⊞₂ B₂.top W ∧
    B.tag_negate W = B₁.tag_negate W ⊞₂ B₂.tag_negate W ∧ B₁.tag_negate W = B₂.top W ⊞₂ B.tag_negate W := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  have top {C : partition_block} {I : Finset pair_index_type_entropy_decomposition_determinant} (boolean_component_weight : C.block_to_move = ({ g := g, I := I } : partition_block).block_to_move) :
      C.top W = g • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I) := by simp only [partition_block.top, boolean_component_weight]; exact partition_block.top_eq_g_smul _
  have neg {C : partition_block} {I : Finset pair_index_type_entropy_decomposition_determinant} (hc : C.block_to_move_alt = ({ g := g, I := I } : partition_block).block_to_move_alt) :
      C.tag_negate W = g • indexed_module_construction W I := partition_block.congr_block_move_decomposition_3 hc
  refine ⟨?_, ?_, ?_⟩
  · rw [top h, top h₁, top h₂, probabilistic_independence_bounds.W_union_decomposition hd, smul_add_distributive]
  · rw [neg h', neg h₁', neg h₂', probabilistic_independence_bounds.union_decomposition hd, smul_add_distributive]
  · rw [neg h₁', top h₂, neg h', probabilistic_independence_bounds.I_decomposition hd, smul_add_distributive]

theorem matrix_split_data.on {B B₁ B₂ : partition_block} (h : B.matrix_split_data B₁ B₂) {y : W.M.F} (hy : B₁.is_pull_family y) : B.is_pull_family y := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  exact (boundary_relation_iff h h' y).2 fun k I' hr hdis =>
    (boundary_relation_iff h₁ h₁' y).1 hy k I' hr (hdis.mono_left Finset.subset_union_left)

theorem matrix_split_data.sqrt_2 {B B₁ B₂ : partition_block} (h : B.matrix_split_data B₁ B₂) {y : W.M.F} (hy : B.twisted_all_steps_in_complement W y) :
    B₁.twisted_all_steps_in_complement W y := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  exact (partition_block.congr_block_move_decomposition_4 h₁ h₁' y).2
    (all_steps_in_complement_family.mono ((partition_block.congr_block_move_decomposition_4 h h' y).1 hy) Finset.subset_union_left)

theorem set_properties (B : partition_block) : convex_cone_with_addition {y | B.twisted_all_steps_in_complement W y} ∧ IsClosed {y | B.twisted_all_steps_in_complement W y} := by
  obtain ⟨cone, closed⟩ := indexed_set_is_open_and_closed (W := W) B.I
  refine ⟨⟨?_, fun c x hx => ?_, fun x hx y hy => ?_⟩,
    closed.preimage (isometry_smul W.M.F B.g⁻¹).continuous⟩
  · exact (smul_zero_eq_zero_indexed_family_kernel_3 (X := W.M.F) B.g⁻¹ ▸ cone.zero :)
  · exact (scalar_mul_commute_probabilistic_independence_bounds W B.g⁻¹ c x ▸ cone.smul c _ hx :)
  · exact (smul_add_distributive B.g⁻¹ x y ▸ cone.box _ hx _ hy :)

private theorem from_scaled {B : partition_block} {y : W.M.F}
    (h : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds B.I)) (indexed_module_construction W B.I) (B.g⁻¹ • y)) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top W) (B.tag_negate W) y := by
  have quotient_shifted_product := relation_invariant_under_group_action_probabilistic_independence_bounds B.g h
  rwa [smul_inv_smul, ← partition_block.top_eq_g_smul] at quotient_shifted_product

theorem separation_under_open_subset {B : partition_block} {y : W.M.F} (h : B.twisted_all_steps_in_complement W y) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top W) (B.tag_negate W) y :=
  from_scaled fun a => condition_implies_pairing (h a)

end partition_block

variable [W.IsDense]

theorem partition_block.matrix_split_data.split_component_satisfies_predicate {B B₁ B₂ : partition_block} (h : B.matrix_split_data B₁ B₂) {y : W.M.F} (hy : B₂.is_pull_family y) :
    B₁.twisted_all_steps_in_complement W y := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  exact (partition_block.congr_block_move_decomposition_4 h₁ h₁' y).2 (renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.sqrt_2 ((partition_block.boundary_relation_iff h₂ h₂' y).1 hy) hd)

theorem stabilizer_of_coloring.sqrt_2 {Z : product_finite_type → Γ} {y : W.M.F} (h : stabilizer_of_coloring Z y) {B : partition_block} (one_point_weighted_sum_probabilistic_independence_bounds : B.is_compatible_with Z) : B.twisted_all_steps_in_complement W y := by
  obtain ⟨⟨J, left_kernel_of_one_minus_eps⟩, hle⟩ := independent_family_measure.move_inverse_eq_default B ▸ independent_family_measure.preserved_under_move_independent_family_measure_3 one_point_weighted_sum_probabilistic_independence_bounds B.g⁻¹
  have dep : DependsOn (loc_action B.g⁻¹ Z) ((J \ B.I : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
    depends_on_iff_ker_partition.2 (show rescaled_eta (J \ B.I) ≤ _ from
      sdiff_eq_sup J B.I ▸ sup_le (depends_on_iff_ker_partition.1 left_kernel_of_one_minus_eps) hle)
  exact renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.sqrt_2 (fun k I' hr hdis =>
    stabilizer_of_coloring.smul h B.g⁻¹ k (Renaming.renaming_fixes_independent_probabilistic_independence_bounds hr hdis.symm dep))
    (Finset.disjoint_sdiff : Disjoint B.I (J \ B.I))

theorem partition_block.predicate_implies_measure_equality {B : partition_block} {y : W.M.F} (h : B.is_pull_family y) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top W) (B.tag_negate W) y :=
  partition_block.from_scaled (renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.transitive_via h)

theorem partition_block.measure_additive_on_valuation {B : partition_block} {x y : W.M.F} (hx : B.is_pull_family x) (hy : B.is_pull_family y) :
    inner_product_form (B.top W) (x ⊞₂ y) = inner_product_form (B.top W) x + inner_product_form (B.top W) y :=
  step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.weight_self_box_sum (partition_block.top_relation B) (partition_block.predicate_implies_measure_equality hx) (partition_block.predicate_implies_measure_equality hy)

theorem measure_additive_on_valuation [Fintype Γ] {E : product_finite_type → Γ} (hE : uniform_random_variable E) {x y : W.M.F} (hx : stabilizer_of_coloring E x)
    (hy : stabilizer_of_coloring E y) :
    inner_product_form (kernel_quotient_path_construction W E) (x ⊞₂ y) = inner_product_form (kernel_quotient_path_construction W E) x + inner_product_form (kernel_quotient_path_construction W E) y := by
  obtain ⟨I, hI⟩ := hE.1
  obtain ⟨B, hB, -⟩ := uniform_random_variable.indep_implies_exists_basis hE <| indep_of_disjoint_index_sets
    (Z' := fun _ => ()) (I' := ∅) hI (fun _ _ _ => rfl) I.disjoint_empty_right
  rw [← partition_block.Is.top hB]
  exact partition_block.measure_additive_on_valuation (stabilizer_of_coloring.on hx hB.ge) (stabilizer_of_coloring.on hy hB.ge)

end entropy_decomposition_determinant.probabilistic_independence_bounds
