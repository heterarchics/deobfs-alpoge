module

public import Proofs.approximate_independence
import Proofs.projection_stabilizer

@[expose] public section

open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.coordinate_projection_support
open normed_smul_metric_space katet_metric_space

section Cone
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {n n' m m' u x y : X}

theorem bilinear_sub_scalar_linearity (h : n ⊞₂ n' = 0) (hu : sieve_parameter_conditions n n' u) (hx : sieve_parameter_conditions n n' x) (θ : ℝ≥0) :
    inner_product_form (u ⊞₂ θ • n') x = inner_product_form u x - θ * inner_product_form n x := by
  have e : inner_product_form x n + inner_product_form x n' = 0 := hx
  rw [dist_symm_normed_cone_structure, sieve_parameter_conditions.inner_add_le_right (dist_zero_scalar_mul ((add2_comm n' n).trans h) θ) (hu.symm.subrelation_scalar_mult θ) (hx.symm.subrelation_scalar_mult θ),
    bregman_smul_right, dist_symm_normed_cone_structure u, dist_symm_normed_cone_structure n, eq_neg_of_add_eq_zero_right e]
  ring

theorem bilinear_cross_swap (h : n ⊞₂ n' = 0) (h' : m ⊞₂ m' = 0) (hx : sieve_parameter_conditions n n' x) (hy : sieve_parameter_conditions n n' y) (hx' : sieve_parameter_conditions m m' x)
    (hy' : sieve_parameter_conditions m m' y) (hn : sieve_parameter_conditions m m' n) : (x ⊞₂ y) ⊞₂ (n ⊞₂ m) = (x ⊞₂ n) ⊞₂ (y ⊞₂ m) := by
  rw [← sieve_parameter_conditions.shift_assoc h' (hx'.box h' hy') hn, ← sieve_parameter_conditions.shift_assoc h' (hx'.box h' hn) hy', add2_comm x y, sieve_parameter_conditions.shift_assoc h hy hx,
    add2_comm y]
end Cone

variable {I J : Finset pair_index_type_entropy_decomposition_determinant}

theorem reindex_depends_on (I : Finset pair_index_type_entropy_decomposition_determinant) : DependsOn (coordinate_projection_probabilistic_independence_bounds I) (I : Set pair_index_type_entropy_decomposition_determinant) := depends_on_iff_ker_containment.2 le_rfl
theorem depends_on_subset (h : I ⊆ J) : measurable_wrt (coordinate_projection_probabilistic_independence_bounds I) (coordinate_projection_probabilistic_independence_bounds J) := fun _ _ e =>
  funext fun n => congrFun e ⟨n, h n.2⟩
theorem measurable_coordinate_projection_union_leq_combine (I J : Finset pair_index_type_entropy_decomposition_determinant) : measurable_wrt (coordinate_projection_probabilistic_independence_bounds (I ∪ J)) (computable_pair_computable_function_closure_5_2 (coordinate_projection_probabilistic_independence_bounds I) (coordinate_projection_probabilistic_independence_bounds J)) := fun _ _ e =>
  (complement_of_union I J).ge (show (setoid_ker_on_subset I ⊓ setoid_ker_on_subset J) _ _ from Prod.ext_iff.1 e)
theorem indep_pair_projection (I J : Finset pair_index_type_entropy_decomposition_determinant) : measurable_wrt (computable_pair_computable_function_closure_5_2 (coordinate_projection_probabilistic_independence_bounds I) (coordinate_projection_probabilistic_independence_bounds J)) (coordinate_projection_probabilistic_independence_bounds (I ∪ J)) := fun _ _ e =>
  Prod.ext (depends_on_subset Finset.subset_union_left _ _ e) (depends_on_subset Finset.subset_union_right _ _ e)
theorem depends_on_implies_support_subset {Γ : Type} {Z : product_finite_type → Γ} (h : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) : measurable_wrt Z (coordinate_projection_probabilistic_independence_bounds I) :=
  fun _ _ e => depends_on_iff_ker_containment.1 h e

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K}

theorem finite_set_is_measurable (I : Finset pair_index_type_entropy_decomposition_determinant) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I (indexed_module_construction W I) := lifted_step_condition (path_x.renaming_preserves_support_admissible_path_inner_product le_top)
theorem constructed_element_is_normal (I : Finset pair_index_type_entropy_decomposition_determinant) : is_nonpositive_on_special_set (indexed_module_construction W I) := implies_probabilistic_independence_bounds_2 ⟨I, path_x.renaming_preserves_support_admissible_path_inner_product le_top⟩
theorem renaming_fixes_construction {g : equiv_relabeling_as_monodromy_matrix} (hg : Renaming g.1 I) : g • indexed_module_construction W I = indexed_module_construction W I :=
  (partition_block.depends_on_block_move_decomposition (B := ⟨g, I⟩) (B' := partition_block.identity_basis I) hg.perm_moves_index_set.2).trans (one_smul _ _)

variable [W.IsDense] {u x : W.M.F}

theorem complement_mem_iff (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I x) : sieve_parameter_conditions (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I)) (indexed_module_construction W I) x := (measure_outer_measure_finset_relation I).mirror_eq_alternate_char.1 h.step_bound_transfer
theorem disjoint_support_in_closure (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J x) (hd : Disjoint I J) : sieve_parameter_conditions (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I)) (indexed_module_construction W I) x :=
  (measure_outer_measure_finset_relation I).mirror_eq_alternate_char.1 fun t => pred_implies_mem_range (h.sqrt_2 hd t)

private theorem norm_inequality_union_vs_subset (hd : Disjoint I J) (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I u) (hx : stabilizer_of_fixed_point (coordinate_projection_probabilistic_independence_bounds (I ∪ J)) x) (θ : ℝ≥0) :
    inner_product_form (u ⊞₂ θ • indexed_module_construction W (I ∪ J)) x ≤ inner_product_form (u ⊞₂ θ • indexed_module_construction W I) x := by
  have one_point_to_k := complement_mem_iff (hx.atom_in_empty_support (reindex_depends_on _))
  have level : inner_product_form x (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (I ∪ J))) + inner_product_form x (indexed_module_construction W (I ∪ J)) = 0 := one_point_to_k
  have split := inner_add_le_right x (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds J)) (indexed_module_construction W (I ∪ J))
  have pos := nonneg_pairing_probabilistic_independence_bounds_2 equiv_const_map le_const_map (image_preserves_automorphic_data J) (show exists_coloring_stabilizer_probabilistic_independence_bounds_2 x from ⟨_, hx⟩)
  have low := inner_add_le_right x u (θ • indexed_module_construction W I)
  rw [← outer_measure_decomposition hd, dist_symm_normed_cone_structure x (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds J))] at split
  rw [bregman_smul_right, dist_symm_normed_cone_structure x (_ ⊞₂ _), dist_symm_normed_cone_structure x u] at low
  rw [bilinear_sub_scalar_linearity (measure_outer_measure_finset_relation _) (complement_mem_iff (hu.mono Finset.subset_union_left)) one_point_to_k, dist_symm_normed_cone_structure (kernel_quotient_path_construction W _) x]
  nlinarith [θ.coe_nonneg]

private theorem norm_inequality_subset_vs_union (hd : Disjoint I J) (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I u) (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I x) (θ : ℝ≥0) :
    inner_product_form (u ⊞₂ θ • indexed_module_construction W I) x ≤ inner_product_form (u ⊞₂ θ • indexed_module_construction W (I ∪ J)) x := by
  have one_point_to_k := complement_mem_iff hx
  have level : inner_product_form x (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I)) + inner_product_form x (indexed_module_construction W I) = 0 := one_point_to_k
  have split := inner_add_le_right x (indexed_module_construction W I) (indexed_module_construction W J)
  have low := inner_add_le_right x u (θ • indexed_module_construction W (I ∪ J))
  rw [← outer_measure_additive_disjoint_probabilistic_independence_bounds hd, dist_symm_normed_cone_structure x (indexed_module_construction W J), inner_prod_disjoint_supports hd.symm (constructed_element_is_normal J) (finite_set_is_measurable J) hx] at split
  rw [bregman_smul_right, dist_symm_normed_cone_structure x (_ ⊞₂ _), dist_symm_normed_cone_structure x u] at low
  rw [bilinear_sub_scalar_linearity (measure_outer_measure_finset_relation _) (complement_mem_iff hu) one_point_to_k, dist_symm_normed_cone_structure (kernel_quotient_path_construction W _) x]
  nlinarith [θ.coe_nonneg]

theorem projection_disjoint_union_eq (hd : Disjoint I J) (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I u) (θ : ℝ≥0) :
    proj_onto_config_range (coordinate_projection_probabilistic_independence_bounds (I ∪ J)) (u ⊞₂ θ • indexed_module_construction W (I ∪ J)) = proj_onto_config_range (coordinate_projection_probabilistic_independence_bounds I) (u ⊞₂ θ • indexed_module_construction W I) := by
  obtain ⟨cone, closed⟩ := config_range_nonempty_closed (X := W.M.F) (coordinate_projection_probabilistic_independence_bounds (I ∪ J))
  obtain ⟨h_range_nonempty, h_range_nonempty_2⟩ := config_range_nonempty_closed (X := W.M.F) (coordinate_projection_probabilistic_independence_bounds I)
  obtain ⟨mem, sq, -, -, of_target⟩ := projection_properties_probabilistic_independence_bounds_2 cone closed (u ⊞₂ θ • indexed_module_construction W (I ∪ J))
  obtain ⟨mem₁, sq₁, le₁, -⟩ := projection_properties_probabilistic_independence_bounds_2 h_range_nonempty h_range_nonempty_2 (u ⊞₂ θ • indexed_module_construction W I)
  rw [proj_onto_config_range, proj_onto_config_range]
  set p := proj {y : W.M.F | stabilizer_of_fixed_point (coordinate_projection_probabilistic_independence_bounds (I ∪ J)) y} (u ⊞₂ θ • indexed_module_construction W (I ∪ J))
  set p₁ := proj {y : W.M.F | stabilizer_of_fixed_point (coordinate_projection_probabilistic_independence_bounds I) y} (u ⊞₂ θ • indexed_module_construction W I)
  have component_eval_map : proj_onto_indexed_set_probabilistic_independence_bounds_2 I p = proj_onto_config_range (coordinate_projection_probabilistic_independence_bounds I) p :=
    cond_exp_eq_conditional_on_independent hd (reindex_depends_on I) (reindex_depends_on J) (stabilizer_of_fixed_point.mono mem (measurable_coordinate_projection_union_leq_combine I J))
  have avg : inner_product_form p (u ⊞₂ θ • indexed_module_construction W I) ≤ inner_product_form (proj_onto_indexed_set_probabilistic_independence_bounds_2 I p) (u ⊞₂ θ • indexed_module_construction W I) :=
    (projection_properties_probabilistic_independence_bounds_2 (indexed_set_nonempty_closed I).1 (indexed_set_nonempty_closed I).2 p).2.2.1 _
      ((indexed_set_nonempty_closed I).1.box _ hu _ ((indexed_set_nonempty_closed I).1.smul θ _ (finite_set_is_measurable I)))
  have down := norm_inequality_union_vs_subset hd hu mem θ
  have top := le₁ _ (projection_properties_probabilistic_independence_bounds_2 h_range_nonempty h_range_nonempty_2 p).1
  have cs := (le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_2 p₁ (proj_onto_config_range (coordinate_projection_probabilistic_independence_bounds I) p))
  have short : norm_from_origin (proj_onto_config_range (coordinate_projection_probabilistic_independence_bounds I) p) ≤ norm_from_origin p := by
    have := renaming_stabilizer_and_projections.proj_norm_decomposition h_range_nonempty h_range_nonempty_2 p
    exact le_of_sq_le_sq (by rw [this]; exact le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg_normed_cone_structure_2 _)
  rw [component_eval_map, dist_symm_normed_cone_structure p, dist_symm_normed_cone_structure (proj_onto_config_range _ _)] at avg
  have norm : norm_from_origin p ^ 2 ≤ norm_from_origin p₁ * norm_from_origin p :=
    sq.symm.trans_le (down.trans (avg.trans (top.trans
      (cs.trans (mul_le_mul_of_nonneg_left short (norm_nonneg_normed_cone_structure_2 _))))))
  have up := norm_inequality_subset_vs_union hd hu (stabilizer_of_fixed_point.atom_in_empty_support mem₁ (reindex_depends_on I)) θ
  have close := of_target p₁ (stabilizer_of_fixed_point.mono mem₁ (depends_on_subset Finset.subset_union_left))
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  nlinarith [sq_nonneg (norm_from_origin p - norm_from_origin p₁)]

theorem projection_subset_eq (h : I ⊆ J) (hu : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I u) (θ : ℝ≥0) :
    proj_onto_config_range (coordinate_projection_probabilistic_independence_bounds J) (u ⊞₂ θ • indexed_module_construction W J) = proj_onto_config_range (coordinate_projection_probabilistic_independence_bounds I) (u ⊞₂ θ • indexed_module_construction W I) := by
  rw [← projection_disjoint_union_eq (J := J \ I) Finset.disjoint_sdiff hu θ, Finset.union_sdiff_of_subset h]

theorem projection_independent_of_index_set (hI : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I u) (left_kernel_of_one_minus_eps : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J u) (θ : ℝ≥0) :
    proj_onto_config_range (coordinate_projection_probabilistic_independence_bounds I) (u ⊞₂ θ • indexed_module_construction W I) = proj_onto_config_range (coordinate_projection_probabilistic_independence_bounds J) (u ⊞₂ θ • indexed_module_construction W J) :=
  (projection_subset_eq Finset.subset_union_left hI θ).symm.trans (projection_subset_eq Finset.subset_union_right left_kernel_of_one_minus_eps θ)

theorem distribute_addition_over_construction (hd : Disjoint I J) {u₁ sum_problem_instance_parameters : W.M.F} (h₁ : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I u₁) (h₂ : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J sum_problem_instance_parameters) (θ : ℝ≥0) :
    (u₁ ⊞₂ sum_problem_instance_parameters) ⊞₂ θ • indexed_module_construction W (I ∪ J) = (u₁ ⊞₂ θ • indexed_module_construction W I) ⊞₂ (sum_problem_instance_parameters ⊞₂ θ • indexed_module_construction W J) := by
  rw [outer_measure_additive_disjoint_probabilistic_independence_bounds hd, smul_sup_x]
  exact bilinear_cross_swap (dist_zero_scalar_mul (measure_outer_measure_finset_relation I).symm θ) (dist_zero_scalar_mul (measure_outer_measure_finset_relation J).symm θ)
    ((complement_mem_iff h₁).symm.subrelation_scalar_mult θ) ((disjoint_support_in_closure h₂ hd).symm.subrelation_scalar_mult θ) ((disjoint_support_in_closure h₁ hd.symm).symm.subrelation_scalar_mult θ)
    ((complement_mem_iff h₂).symm.subrelation_scalar_mult θ) (((disjoint_support_in_closure (finite_set_is_measurable I) hd.symm).symm.smul θ).subrelation_scalar_mult θ)

theorem distance_bound_projection_error (hd : Disjoint I J) {u₁ sum_problem_instance_parameters : W.M.F} (h₁ : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I u₁) (h₂ : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J sum_problem_instance_parameters) (θ : ℝ≥0)
    (n₁ : is_nonpositive_on_special_set u₁) (n₁' : is_nonpositive_on_special_set (proj_onto_config_range (coordinate_projection_probabilistic_independence_bounds I) (u₁ ⊞₂ θ • indexed_module_construction W I))) :
    dist (proj_onto_config_range (coordinate_projection_probabilistic_independence_bounds (I ∪ J)) ((u₁ ⊞₂ sum_problem_instance_parameters) ⊞₂ θ • indexed_module_construction W (I ∪ J)))
        (proj_onto_config_range (coordinate_projection_probabilistic_independence_bounds I) (u₁ ⊞₂ θ • indexed_module_construction W I) ⊞₂ proj_onto_config_range (coordinate_projection_probabilistic_independence_bounds J) (sum_problem_instance_parameters ⊞₂ θ • indexed_module_construction W J)) ^ 2 ≤
      2 * dist (u₁ ⊞₂ θ • indexed_module_construction W I) (proj_onto_config_range (coordinate_projection_probabilistic_independence_bounds I) (u₁ ⊞₂ θ • indexed_module_construction W I)) *
        norm_from_origin (proj_onto_special_set (proj_onto_config_range (coordinate_projection_probabilistic_independence_bounds J) (sum_problem_instance_parameters ⊞₂ θ • indexed_module_construction W J))) := by
  have on : ∀ {I : Finset pair_index_type_entropy_decomposition_determinant} {u : W.M.F}, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I u → renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I (u ⊞₂ θ • indexed_module_construction W I) := fun {I _} hu =>
    (indexed_set_nonempty_closed I).1.box _ hu _ ((indexed_set_nonempty_closed I).1.smul θ _ (finite_set_is_measurable I))
  have loc := (image_preserves_automorphic_data I).1
  rw [distribute_addition_over_construction hd h₁ h₂, barycenter_well_defined (measurable_coordinate_projection_union_leq_combine I J) (indep_pair_projection I J)]
  exact conditional_expectation_commutation_bound hd (reindex_depends_on I) (reindex_depends_on J) (on h₁) (on h₂)
    (orthogonal_complement_add_preserves_norm (measure_outer_measure_finset_relation I) ⟨loc_implies_of_map loc, (satisfies_probabilistic_independence_bounds_2 loc).fixes_implies_periodic loc⟩ ⟨constructed_element_is_normal I, I, finite_set_is_measurable I⟩ n₁ h₁.step_bound_transfer θ).2 n₁'

end entropy_decomposition_determinant.probabilistic_independence_bounds.coordinate_projection_support
