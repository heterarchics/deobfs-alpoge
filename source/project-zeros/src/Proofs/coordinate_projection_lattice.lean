module

public import Proofs.probabilistic_independence_bounds_5

import Proofs.projection_renaming_subgroup

@[expose] public section

open scoped NNReal

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.coordinate_projection_support

open normed_smul_metric_space katet_metric_space

section Cone

variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {n n' m m' u x y : X}

theorem bilinear_form_shift_identity_coordinate_projection_support (h : n ⊞₂ n' = 0) (hu : valid_params_probabilistic_independence_bounds n n' u) (hx : valid_params_probabilistic_independence_bounds n n' x) (θ : ℝ≥0) :
    inner_product_form (u ⊞₂ θ • n') x = inner_product_form u x - θ * inner_product_form n x := by
  have hx' : inner_product_form x n + inner_product_form x n' = 0 := hx
  have h2 : box (θ • n') (θ • n) = 0 := by rw [op_commutativity]; exact antipodal_smul h θ
  rw [inner_symm_normed_cone_structure, valid_params_probabilistic_independence_bounds.additive_pairing h2 (hu.symm.relation_smul_left θ) (hx.symm.relation_smul_left θ), inner_smul_right_normed_cone_structure,
    inner_symm_normed_cone_structure x u, inner_symm_normed_cone_structure n x]
  linear_combination (θ : ℝ) * hx'

theorem cross_pairing_exchange (h : n ⊞₂ n' = 0) (h' : m ⊞₂ m' = 0) (hx : valid_params_probabilistic_independence_bounds n n' x) (hy : valid_params_probabilistic_independence_bounds n n' y)
    (hx' : valid_params_probabilistic_independence_bounds m m' x) (hy' : valid_params_probabilistic_independence_bounds m m' y) (hn : valid_params_probabilistic_independence_bounds m m' n) :
    (x ⊞₂ y) ⊞₂ (n ⊞₂ m) = (x ⊞₂ n) ⊞₂ (y ⊞₂ m) := by
  have e : box (box x y) n = box (box x n) y := by rw [op_commutativity x y, valid_params_probabilistic_independence_bounds.associativity_x h hy hx, op_commutativity]
  rw [← valid_params_probabilistic_independence_bounds.associativity_x h' (valid_params_probabilistic_independence_bounds.box h' hx' hy') hn, e, valid_params_probabilistic_independence_bounds.associativity_x h' (valid_params_probabilistic_independence_bounds.box h' hx' hn) hy']

end Cone

variable {I J : Finset pair_index_type_entropy_decomposition_determinant}

theorem depends_on_projection (I : Finset pair_index_type_entropy_decomposition_determinant) : DependsOn (coordinate_projection_probabilistic_independence_bounds I) (I : Set pair_index_type_entropy_decomposition_determinant) :=
  independent_family_measure.depends_on_projection I

theorem box_x_y_mutual_relation (h : I ⊆ J) : measurable_wrt (coordinate_projection_probabilistic_independence_bounds I) (coordinate_projection_probabilistic_independence_bounds J) :=
  fun _ _ e => funext fun n => congrFun e ⟨n.1, h n.2⟩

theorem union_projection_le_pair (I J : Finset pair_index_type_entropy_decomposition_determinant) : measurable_wrt (coordinate_projection_probabilistic_independence_bounds (I ∪ J)) (shifted_pair (coordinate_projection_probabilistic_independence_bounds I) (coordinate_projection_probabilistic_independence_bounds J)) :=
  fun _ _ h => funext fun n => (Finset.mem_union.mp n.2).elim
    (fun hn => congrFun (congrArg Prod.fst h) ⟨n, hn⟩)
    fun hn => congrFun (congrArg Prod.snd h) ⟨n, hn⟩

theorem weak_dependence_of_pair (I J : Finset pair_index_type_entropy_decomposition_determinant) : measurable_wrt (shifted_pair (coordinate_projection_probabilistic_independence_bounds I) (coordinate_projection_probabilistic_independence_bounds J)) (coordinate_projection_probabilistic_independence_bounds (I ∪ J)) :=
  fun _ _ h => Prod.ext (funext fun n => congrFun h ⟨n, Finset.mem_union_left J n.2⟩)
    (funext fun n => congrFun h ⟨n, Finset.mem_union_right I n.2⟩)

theorem depends_on_implies_order {Γ : Type} {Z : product_finite_type → Γ} (h : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) :
    measurable_wrt Z (coordinate_projection_probabilistic_independence_bounds I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K}

private theorem top_element_coordinate_projection_support (I : Finset pair_index_type_entropy_decomposition_determinant) : (path_x.transcendence_degree (⊤ : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant) I).is_valid_path I := by
  classical exact path_x.map_preserves_support_admissible_path_inner_product le_top

theorem indexed_family_in_target_set (I : Finset pair_index_type_entropy_decomposition_determinant) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (indexed_module_construction W I) := lifted_element_satisfies_predicate (top_element_coordinate_projection_support I)

theorem indexed_family_is_closed (I : Finset pair_index_type_entropy_decomposition_determinant) : is_nonpositive_on_special_set (indexed_module_construction W I) := implies_probabilistic_independence_bounds_5 ⟨I, top_element_coordinate_projection_support I⟩

theorem renaming_fixes_coordinate_projection_support {g : equiv_relabeling_as_monodromy_matrix} (hg : Renaming g.1 I) : g • indexed_module_construction W I = indexed_module_construction W I := by
  classical
  rw [indexed_module_construction, smul_F_eq_F_move g ⟨I, top_element_coordinate_projection_support I⟩]
  congr 1; funext t; simp only [path_x.move, path_x.transcendence_degree]; split_ifs
  exacts [by ext a b; unfold tree_node_tree_pullback_submodule.move; simp, by rw [top_inf_eq]; exact hg.renaming_fixes_support_sets.2,
    by ext; simp only [Setoid.top_def]; trivial]

variable [W.IsDense] {u x : W.M.F}

theorem complement_in_top (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x) : valid_params_probabilistic_independence_bounds (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I)) (indexed_module_construction W I) x :=
  (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.witness_equivalence_under_condition (pairing_holds I)).mp (renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.transitive_via h)

theorem mem_support_of_mem_I_disjoint (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J x) (hd : Disjoint I J) : valid_params_probabilistic_independence_bounds (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I)) (indexed_module_construction W I) x :=
  (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.witness_equivalence_under_condition (pairing_holds I)).mp fun a => condition_implies_pairing (renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.sqrt_2 h hd a)

omit [W.IsDense] in
private theorem support_of_mem_projection {x : W.M.F} (hx : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I) x) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x :=
  fun g _ hg hd' => hx g (Renaming.renaming_fixes_independent_probabilistic_independence_bounds hg hd'.symm (depends_on_projection _))

private theorem box_norm_monotone_union (hd : Disjoint I J) {u x : W.M.F} (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I u)
    (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I x) (θ : ℝ≥0) :
    inner_product_form (box u (θ • indexed_module_construction W I)) x ≤ inner_product_form (box u (θ • indexed_module_construction W (I ∪ J))) x := by
  have e := bilinear_form_shift_identity_coordinate_projection_support (pairing_holds I) (complement_in_top hu) (complement_in_top hx) θ
  have left_kernel_of_one_minus_eps : inner_product_form x (indexed_module_construction W J) = 0 := by
    rw [inner_symm_normed_cone_structure]; exact inner_disjoint_support_zero hd.symm (indexed_family_is_closed J) (indexed_family_in_target_set J) hx
  have embed_extended_into_augmented : inner_product_form x (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I)) + inner_product_form x (indexed_module_construction W I) = 0 := complement_in_top hx
  have choice_2_aI1_n1_le_k0_2T := additive_pairing x u (θ • indexed_module_construction W (I ∪ J))
  have choice_a_n1_bound := mul_le_mul_of_nonneg_left (additive_pairing x (indexed_module_construction W I) (indexed_module_construction W J)) θ.coe_nonneg
  rw [union_decomposition hd, inner_smul_right_normed_cone_structure] at choice_2_aI1_n1_le_k0_2T
  rw [union_decomposition hd, e, inner_symm_normed_cone_structure (box _ _), inner_symm_normed_cone_structure u, inner_symm_normed_cone_structure (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I))]
  nlinarith

private theorem box_norm_anti_mono_union (hd : Disjoint I J) {u x : W.M.F} (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I u)
    (hx : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (I ∪ J)) x) (θ : ℝ≥0) :
    inner_product_form (box u (θ • indexed_module_construction W (I ∪ J))) x ≤ inner_product_form (box u (θ • indexed_module_construction W I)) x := by
  have hxo : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I ∪ J) x := support_of_mem_projection hx
  have e := bilinear_form_shift_identity_coordinate_projection_support (pairing_holds (I ∪ J))
    (complement_in_top fun g I' hg hd' => hu g I' hg (hd'.mono_left Finset.subset_union_left)) (complement_in_top hxo) θ
  have embed_extended_into_augmented : inner_product_form x (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (I ∪ J))) + inner_product_form x (indexed_module_construction W (I ∪ J)) = 0 := complement_in_top hxo
  have hpos : 0 ≤ inner_product_form (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds J)) x :=
    nonneg_pairing_probabilistic_independence_bounds_3 constant_map_is_equimeasurable le_constant_map (indep_finset_family J) (stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hx (independent_family_measure.reindex_is_local _))
  have choice_2_aI1_n1_le_k0_2T := additive_pairing x u (θ • indexed_module_construction W I)
  have choice_a_n1_bound := additive_pairing x (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds J)) (indexed_module_construction W (I ∪ J))
  rw [← I_decomposition hd] at choice_a_n1_bound
  rw [inner_smul_right_normed_cone_structure] at choice_2_aI1_n1_le_k0_2T
  have card_le_two_pow_T := mul_le_mul_of_nonneg_left choice_a_n1_bound θ.coe_nonneg
  have choice_complex_product_le : 0 ≤ (θ : ℝ) * inner_product_form x (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds J)) := mul_nonneg θ.coe_nonneg (by rwa [inner_symm_normed_cone_structure])
  rw [e, inner_symm_normed_cone_structure (box _ _), inner_symm_normed_cone_structure u, inner_symm_normed_cone_structure (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (I ∪ J)))]
  nlinarith

theorem rounding_additive_disjoint (hd : Disjoint I J) (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I u) (θ : ℝ≥0) :
    preserves_truncation (coordinate_projection_probabilistic_independence_bounds (I ∪ J)) (u ⊞₂ θ • indexed_module_construction W (I ∪ J)) = preserves_truncation (coordinate_projection_probabilistic_independence_bounds I) (u ⊞₂ θ • indexed_module_construction W I) := by
  obtain ⟨c₁, k₁⟩ : convex_cone_with_addition {y : W.M.F | stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I) y} ∧ IsClosed _ := common_fixed_set_nonempty_closed _
  obtain ⟨c₂, k₂⟩ : convex_cone_with_addition {y : W.M.F | stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (I ∪ J)) y} ∧ IsClosed _ := common_fixed_set_nonempty_closed _
  obtain ⟨supported_by_K_only, lqlam_eq_j⟩ := indexed_fixed_set_nonempty_closed (X := W.M.F) I
  set zero_mem_I := box u (θ • indexed_module_construction W I)
  have pc := projection_properties_probabilistic_independence_bounds_3 c₂ k₂ (box u (θ • indexed_module_construction W (I ∪ J)))
  have pc₁ := projection_properties_probabilistic_independence_bounds_3 c₁ k₁ zero_mem_I
  change proj {y : W.M.F | stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (I ∪ J)) y} _ = proj {y | stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I) y} zero_mem_I
  set p := proj {y : W.M.F | stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (I ∪ J)) y} _
  set p₁ := proj {y | stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I) y} zero_mem_I
  have hp₁ : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (I ∪ J)) p₁ := stabilizer_of_coloring.mono pc₁.1 (box_x_y_mutual_relation Finset.subset_union_left)
  have hq : proj {y | renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y} p = proj {y | stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I) y} p :=
    proj_disjoint_decomposition_eq_averaging hd (depends_on_projection I) (depends_on_projection J) (stabilizer_of_coloring.mono pc.1 (union_projection_le_pair I J))
  have graph_subalgebra := projection_properties_probabilistic_independence_bounds_3 supported_by_K_only lqlam_eq_j p
  have hsq := renaming_stabilizer_and_projections.projection_pythagorean supported_by_K_only lqlam_eq_j p
  rw [hq] at graph_subalgebra hsq
  set q := proj {y | stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I) y} p
  have s1 := box_norm_anti_mono_union hd hu pc.1 θ
  rw [pc.2.1] at s1
  have s2 := graph_subalgebra.2.2.1 zero_mem_I (supported_by_K_only.box _ hu _ (supported_by_K_only.smul θ _ (indexed_family_in_target_set I)))
  have main_theorem_chain_2_main_implication_chains := pc₁.2.2.1 q (projection_properties_probabilistic_independence_bounds_3 c₁ k₁ p).1
  have main_theorem_chain_3_main_implication_chains := inner_mixed_difference_bound p₁ 0 q 0
  simp only [zero_cone_shift_subtraction_properties, inner_zero_right_normed_cone_structure_3, sub_zero, add_zero] at main_theorem_chain_3_main_implication_chains
  change inner_product_form p₁ q ≤ norm_from_origin p₁ * norm_from_origin q at main_theorem_chain_3_main_implication_chains
  have independence_bounds : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I p₁ := averaging_satisfies_support (depends_on_projection I) zero_mem_I
  have t1 := box_norm_monotone_union hd hu independence_bounds θ
  rw [pc₁.2.1] at t1
  have t2 := pc.2.2.1 p₁ hp₁
  rw [inner_symm_normed_cone_structure p zero_mem_I, inner_symm_normed_cone_structure q zero_mem_I] at s2
  have hqp : norm_from_origin q ≤ norm_from_origin p := by nlinarith [sq_nonneg (dist p q), norm_nonneg_normed_cone_structure_3 q, norm_nonneg_normed_cone_structure_3 p]
  have hpp : norm_from_origin p ≤ norm_from_origin p₁ := by
    nlinarith [mul_le_mul_of_nonneg_left hqp (norm_nonneg_normed_cone_structure_3 p₁), norm_nonneg_normed_cone_structure_3 p, norm_nonneg_normed_cone_structure_3 p₁]
  have modular_difference_expression_derivative : dist p p₁ ^ 2 ≤ 0 := by
    nlinarith [dist_sq_expansion_normed_cone_structure p p₁, mul_le_mul hpp hpp (norm_nonneg_normed_cone_structure_3 p) (norm_nonneg_normed_cone_structure_3 p₁)]
  exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm modular_difference_expression_derivative (sq_nonneg _)))

theorem rounding_subset_invariant (h : I ⊆ J) (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I u) (θ : ℝ≥0) :
    preserves_truncation (coordinate_projection_probabilistic_independence_bounds J) (u ⊞₂ θ • indexed_module_construction W J) = preserves_truncation (coordinate_projection_probabilistic_independence_bounds I) (u ⊞₂ θ • indexed_module_construction W I) := by
  have e := rounding_additive_disjoint (W := W) (J := J \ I) Finset.disjoint_sdiff hu θ
  rwa [Finset.union_sdiff_of_subset h] at e

theorem projection_independent_of_index_set (hI : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I u) (left_kernel_of_one_minus_eps : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J u) (θ : ℝ≥0) :
    preserves_truncation (coordinate_projection_probabilistic_independence_bounds I) (u ⊞₂ θ • indexed_module_construction W I) = preserves_truncation (coordinate_projection_probabilistic_independence_bounds J) (u ⊞₂ θ • indexed_module_construction W J) :=
  (rounding_subset_invariant Finset.subset_union_left hI θ).symm.trans (rounding_subset_invariant Finset.subset_union_right left_kernel_of_one_minus_eps θ)

theorem rounding_additive_split (hd : Disjoint I J) {u₁ sum_problem_instance_parameters : W.M.F} (h₁ : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I u₁) (h₂ : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J sum_problem_instance_parameters)
    (θ : ℝ≥0) :
    (u₁ ⊞₂ sum_problem_instance_parameters) ⊞₂ θ • indexed_module_construction W (I ∪ J) = (u₁ ⊞₂ θ • indexed_module_construction W I) ⊞₂ (sum_problem_instance_parameters ⊞₂ θ • indexed_module_construction W J) := by
  have o (I : Finset pair_index_type_entropy_decomposition_determinant) : box (θ • indexed_module_construction W I) (θ • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I)) = 0 := by
    rw [op_commutativity]; exact antipodal_smul (pairing_holds I) θ
  have hn := (mem_support_of_mem_I_disjoint (indexed_family_in_target_set (W := W) I) hd.symm).smul θ
  rw [union_decomposition hd, smul_dist_add]
  exact cross_pairing_exchange (o I) (o J) ((complement_in_top h₁).symm.relation_smul_left θ) ((mem_support_of_mem_I_disjoint h₂ hd).symm.relation_smul_left θ)
    ((mem_support_of_mem_I_disjoint h₁ hd.symm).symm.relation_smul_left θ) ((complement_in_top h₂).symm.relation_smul_left θ) (hn.symm.relation_smul_left θ)

theorem rounding_split_error_bound (hd : Disjoint I J) {u₁ sum_problem_instance_parameters : W.M.F} (h₁ : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I u₁) (h₂ : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J sum_problem_instance_parameters)
    (θ : ℝ≥0) (n₁ : is_nonpositive_on_special_set u₁) (n₁' : is_nonpositive_on_special_set (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I) (u₁ ⊞₂ θ • indexed_module_construction W I))) :
    dist (preserves_truncation (coordinate_projection_probabilistic_independence_bounds (I ∪ J)) ((u₁ ⊞₂ sum_problem_instance_parameters) ⊞₂ θ • indexed_module_construction W (I ∪ J)))
        (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I) (u₁ ⊞₂ θ • indexed_module_construction W I) ⊞₂ preserves_truncation (coordinate_projection_probabilistic_independence_bounds J) (sum_problem_instance_parameters ⊞₂ θ • indexed_module_construction W J)) ^ 2 ≤
      2 * dist (u₁ ⊞₂ θ • indexed_module_construction W I) (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I) (u₁ ⊞₂ θ • indexed_module_construction W I)) *
        norm_from_origin (proj_onto_set (preserves_truncation (coordinate_projection_probabilistic_independence_bounds J) (sum_problem_instance_parameters ⊞₂ θ • indexed_module_construction W J))) := by
  have hloc := independent_family_measure.reindex_is_local I
  rw [rounding_additive_split hd h₁ h₂ θ, barycenter_eq_of_equivalent (union_projection_le_pair I J) (weak_dependence_of_pair I J)]
  exact projection_convolution_bound hd (depends_on_projection I) (depends_on_projection J)
    ((indexed_fixed_set_nonempty_closed I).1.box _ h₁ _ ((indexed_fixed_set_nonempty_closed I).1.smul θ _ (indexed_family_in_target_set I)))
    ((indexed_fixed_set_nonempty_closed J).1.box _ h₂ _ ((indexed_fixed_set_nonempty_closed J).1.smul θ _ (indexed_family_in_target_set J)))
    (normed_add_smul_orthogonal_both (pairing_holds I) ⟨loc_implies_of_construction hloc, I, support_of_mem_projection (W_Z_satisfies_predicate hloc)⟩
      ⟨indexed_family_is_closed I, I, indexed_family_in_target_set I⟩ n₁ (renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.transitive_via h₁) θ).2 n₁'

end entropy_decomposition_determinant.probabilistic_independence_bounds.coordinate_projection_support
