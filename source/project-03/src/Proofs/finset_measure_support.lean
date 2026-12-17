module

public import Proofs.setoid_kernel_refinement
public import Proofs.closure_complement_algebra

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ Δ : Type}

section auxiliary_structure_hensel_lift_main_2
variable {I J : Finset pair_index_type_entropy_decomposition_determinant}
private theorem finset_support_membership (I : Finset pair_index_type_entropy_decomposition_determinant) : (path_x.F (setoid_ker_on_subset I)).is_valid_path I := path_x.F_preserves_support le_rfl
private theorem top_indicator_support_membership (I : Finset pair_index_type_entropy_decomposition_determinant) : (path_x.transcendence_degree ⊤ I).is_valid_path I := path_x.renaming_preserves_support_admissible_path_inner_product le_top

private theorem indicator_add_union (I J : Finset pair_index_type_entropy_decomposition_determinant) :
    (path_x.F (setoid_ker_on_subset I)).add (path_x.F (setoid_ker_on_subset J)) = path_x.F (setoid_ker_on_subset (I ∪ J)) := by
  funext t
  simp only [path_x.add, path_x.F, complement_of_union]
  split_ifs <;> simp
private theorem top_indicator_add_union (I J : Finset pair_index_type_entropy_decomposition_determinant) : (path_x.transcendence_degree ⊤ I).add (path_x.transcendence_degree ⊤ J) = path_x.transcendence_degree ⊤ (I ∪ J) := by
  funext t
  simp only [path_x.add, path_x.transcendence_degree, closure_of_union, top_inf_eq]
  split_ifs with h₀ h₁ h₁
  exacts [bot_sup_eq _, rfl, absurd (h₁.trans (by norm_num)) h₀, top_inf_eq _]

theorem measure_additive_disjoint (hd : Disjoint I J) : kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (I ∪ J)) = kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I) ⊞₂ kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds J) :=
  (congrArg W.F (indicator_add_union I J)).symm.trans (W.add I J _ _ (finset_support_membership I) (finset_support_membership J) hd)
theorem outer_measure_additive_disjoint_probabilistic_independence_bounds (hd : Disjoint I J) : indexed_module_construction W (I ∪ J) = indexed_module_construction W I ⊞₂ indexed_module_construction W J :=
  (congrArg W.F (top_indicator_add_union I J)).symm.trans (W.add I J _ _ (top_indicator_support_membership I) (top_indicator_support_membership J) hd)
theorem measure_outer_measure_finset_relation (I : Finset pair_index_type_entropy_decomposition_determinant) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I)) (indexed_module_construction W I) := W.basis_element_orthogonality I
private theorem support_disjoint_independence {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_valid_path I) (hd : Disjoint I J) :
    sieve_parameter_conditions (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds J)) (indexed_module_construction W J) (W.F x) :=
  (congrArg₂ (· + ·) (W.inner_product_disjoint_support_zero h (finset_support_membership J) hd) (W.inner_product_disjoint_support_zero h (top_indicator_support_membership J) hd)).trans (add_zero 0)
theorem outer_measure_decomposition (hd : Disjoint I J) : indexed_module_construction W I = kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds J) ⊞₂ indexed_module_construction W (I ∪ J) := by
  rw [outer_measure_additive_disjoint_probabilistic_independence_bounds hd, add2_comm (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds J))]
  exact (sieve_parameter_conditions.relation_descend ((add2_comm _ _).trans (measure_outer_measure_finset_relation J)) (support_disjoint_independence (top_indicator_support_membership I) hd).symm).symm
theorem top_eq_smul (hd : Disjoint I J) : kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I) = kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (I ∪ J)) ⊞₂ indexed_module_construction W J := by
  rw [measure_additive_disjoint hd]
  exact (sieve_parameter_conditions.relation_descend (measure_outer_measure_finset_relation J) (support_disjoint_independence (finset_support_membership I) hd)).symm

private theorem measure_of_indicator_vanishes (I : Finset pair_index_type_entropy_decomposition_determinant) : (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I)).step_mean = 0 := (W.f_d_valuation_zero ⟨I, finset_support_membership I⟩).1

theorem unit_sub_mem_range {S : W.M.Sub Unit} (h : S ∈ W.M.approximable_set_matroid_filtration_valuation (step_function_set path_x.exact_normal_structure W.F I) Unit) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I)) (indexed_module_construction W I) S := by
  refine finite_strict_complete_distance.equivalence_preserved_in_closure (measure_outer_measure_finset_relation I) (measure_of_indicator_vanishes I) ?_ h
  rintro _ ⟨x, a, -, on, rfl⟩
  have := W.add_orthogonality_decomposition on (path_x.is_mono (I := ∅)) (Finset.disjoint_empty_right I) a
  rwa [path_x.add_zero_right] at this
theorem pred_implies_mem_range {S : W.M.Sub Unit} (h : in_complement_family W I S) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I)) (indexed_module_construction W I) S := by
  refine finite_strict_complete_distance.equivalence_preserved_in_closure (measure_outer_measure_finset_relation I) (measure_of_indicator_vanishes I) ?_ h
  rintro _ ⟨J, hd, x, a, -, on, rfl⟩
  have := W.add_orthogonality_decomposition path_x.is_mono on hd a
  rwa [path_x.add_comm', path_x.add_zero_right] at this

theorem renaming_disjoint_stabilizer_probabilistic_independence_bounds_2.step_bound_transfer [W.IsDense] {y : W.M.F} (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I y) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I)) (indexed_module_construction W I) y := by
  obtain ⟨α, h₀, h₁⟩ := admissible_structure_entropy_decomposition_determinant.IsDense.sigma_tendsto_at_top (W := W)
  refine ((measure_outer_measure_finset_relation I).step_decomposition_iff y).2 ((congruence_set_is_closed _ _).closure_subset
    (Metric.mem_closure_iff.2 fun ε hε => ?_))
  obtain ⟨J, z, of_target, -, feasible_set_def⟩ := finite_step_approximation_probabilistic_independence_bounds_2 y (half_pos hε)
  obtain ⟨D, hd, left_kernel_of_one_minus_eps⟩ : ∃ D, Disjoint I D ∧ J ⊆ I ∪ D := ⟨J \ I, Finset.disjoint_sdiff, by grind⟩
  have H_dominates_image := measure_outer_measure_finset_relation (W := W) (I ∪ D)
  have cc := congruence_set_compact H_dominates_image
  have hz : sieve_parameter_conditions (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (I ∪ D))) (indexed_module_construction W (I ∪ D)) z := (H_dominates_image.step_decomposition_iff z).1 fun t =>
    unit_sub_mem_range (finite_strict_complete_distance.val_mono_of_divides (membership_monotone_in_finite_set left_kernel_of_one_minus_eps) (finite_strict_complete_distance.generated_submodule_in_closure_matroid_filtration_valuation_2 (feasible_set_def t)))
  have top : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds D)) (indexed_module_construction W D) (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (I ∪ D))) := by
    have := W.add_orthogonality_decomposition (finset_support_membership D) (finset_support_membership I) hd.symm
    rwa [indicator_add_union, Finset.union_comm] at this
  have neg : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds D)) (indexed_module_construction W D) (indexed_module_construction W (I ∪ D)) := by
    have := W.add_orthogonality_decomposition (top_indicator_support_membership D) (top_indicator_support_membership I) hd.symm
    rwa [top_indicator_add_union, Finset.union_comm] at this
  have eval_with_bound := finite_strict_complete_distance.projection_preserves_relation_matroid_filtration_valuation h₀ h₁ (measure_outer_measure_finset_relation D) (measure_of_indicator_vanishes D) H_dominates_image top neg fun t => pred_implies_mem_range (h.sqrt_2 hd.symm t)
  rw [(measure_outer_measure_finset_relation D).step_decomposition_iff] at top neg eval_with_bound
  refine ⟨proj _ y, ?_, ((proj_le_any_point_in_set cc y hz).trans of_target).trans_lt (half_lt_self hε)⟩
  rw [Set.mem_ofPred_eq, top_eq_smul hd, outer_measure_decomposition hd, add2_comm (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds D))]
  exact (box_product_relation ((add2_comm _ _).trans (measure_outer_measure_finset_relation D)) H_dominates_image (sieve_parameter_conditions.symm top) (sieve_parameter_conditions.symm neg)).2 _ (sieve_parameter_conditions.symm eval_with_bound)
    (proj_mem cc y)
end auxiliary_structure_hensel_lift_main_2

namespace partition_block
theorem Is.top {B : partition_block} {Z : product_finite_type → Γ} (h : B.Is Z) : B.top W = kernel_quotient_path_construction W Z := by rw [partition_block.top, ← h]; rfl
theorem top_eq_smul (B : partition_block) : B.top W = B.g • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds B.I) := by
  rw [kernel_quotient_path_construction, perm_kernel_eq, group_action_commutes_with_F B.g ⟨_, finset_support_membership B.I⟩, path_x.move_f_eq_smul]
  rfl
theorem H_dominates_image (B : partition_block) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (B.top W) (B.int_neg_primrec W) := by
  rw [top_eq_smul]
  exact group_action_preserves_relation_probabilistic_independence_bounds_4 B.g (measure_outer_measure_finset_relation B.I)
theorem move_top_smul (g : equiv_relabeling_as_monodromy_matrix) (B : partition_block) : (B.move g).top W = g • B.top W ∧ (B.move g).int_neg_primrec W = g • B.int_neg_primrec W := by
  rw [top_eq_smul, top_eq_smul]
  exact ⟨mul_smul _ _ _, mul_smul _ _ _⟩
private theorem piecewise_formula (B : partition_block) :
    B.int_neg_primrec W = W.F fun t => if t ≤ -1 then ⊥ else if t ≤ 0 then B.block_to_move_alt else ⊤ := by
  rw [partition_block.int_neg_primrec, indexed_module_construction, group_action_commutes_with_F B.g ⟨_, top_indicator_support_membership B.I⟩]
  refine congrArg W.F (funext fun t => ?_)
  rw [path_x.move, path_x.transcendence_degree, top_inf_eq]
  split_ifs
  exacts [Setoid.ext fun _ _ => B.g.1.symm.injective.eq_iff, rfl, rfl]
theorem depends_on_block_move_decomposition {B B' : partition_block} (h : B.block_to_move_alt = B'.block_to_move_alt) : B.int_neg_primrec W = B'.int_neg_primrec W := by rw [piecewise_formula, piecewise_formula, h]
private theorem twisted_all_steps_in_complement.congr {B B' : partition_block} (h : B.block_to_move = B'.block_to_move) (h' : B.block_to_move_alt = B'.block_to_move_alt) {y : W.M.F} (hy : B.twisted_all_steps_in_complement W y) :
    B'.twisted_all_steps_in_complement W y := by
  have back : ∀ {Y Y' : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant}, Y.move B.g.1 = Y'.move B'.g.1 → Y.move (B'.g⁻¹ * B.g).1 = Y' := fun e => by
    rw [Subgroup.coe_mul, tree_node_tree_pullback_submodule.move_mul, e, ← tree_node_tree_pullback_submodule.move_mul, ← Subgroup.coe_mul, inv_mul_cancel]
    rfl
  have := all_steps_in_complement_family.move (back h) (back h') hy
  rwa [smul_smul, mul_inv_cancel_right] at this
theorem iff_block_move_decomposition {B B' : partition_block} (h : B.block_to_move = B'.block_to_move) (h' : B.block_to_move_alt = B'.block_to_move_alt) (y : W.M.F) :
    B.twisted_all_steps_in_complement W y ↔ B'.twisted_all_steps_in_complement W y := ⟨twisted_all_steps_in_complement.congr h h', twisted_all_steps_in_complement.congr h.symm h'.symm⟩
theorem top_and (B : partition_block) : B.is_pull_family (B.top W) ∧ B.is_pull_family (B.int_neg_primrec W) := by
  rw [partition_block.is_pull_family, partition_block.is_pull_family, top_eq_smul, partition_block.int_neg_primrec, inv_smul_smul, inv_smul_smul]
  exact ⟨lifted_step_condition (finset_support_membership B.I), lifted_step_condition (top_indicator_support_membership B.I)⟩
private theorem ker_move_le {g : equiv_relabeling_as_monodromy_matrix} {Y : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant} {Z : product_finite_type → Γ} (h : Y.move g.1 ≤ Setoid.ker Z) :
    Y ≤ Setoid.ker (loc_rename g⁻¹ Z) := by
  rw [← tree_node_tree_pullback_submodule.move_le_iff_le g.1, rename_ker_eq_move, ← tree_node_tree_pullback_submodule.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
  exact h
theorem matrix_split_data.symm {B B₁ B₂ : partition_block} (h : B.matrix_split_data B₁ B₂) : B.matrix_split_data B₂ B₁ := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, v, c⟩ := h
  exact ⟨g, I₂, I₁, hd.symm, v₂, c₂, v₁, c₁, Finset.union_comm I₁ I₂ ▸ v, Finset.union_comm I₁ I₂ ▸ c⟩
theorem matrix_split_data.two_element_finset {B B₁ B₂ : partition_block} (h : B.matrix_split_data B₁ B₂) : B.top W = B₁.top W ⊞₂ B₂.top W ∧
    B.int_neg_primrec W = B₁.int_neg_primrec W ⊞₂ B₂.int_neg_primrec W ∧ B₁.int_neg_primrec W = B₂.top W ⊞₂ B.int_neg_primrec W := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, v, c⟩ := h
  have top : ∀ {B : partition_block} {I}, B.block_to_move = (partition_block.mk g I).block_to_move → B.top W = g • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I) := fun {B I} e => by
    rw [← top_eq_smul ⟨g, I⟩, partition_block.top, partition_block.top, e]
  have neg : ∀ {B : partition_block} {I}, B.block_to_move_alt = (partition_block.mk g I).block_to_move_alt → B.int_neg_primrec W = g • indexed_module_construction W I := depends_on_block_move_decomposition
  rw [top v, top v₁, top v₂, neg c, neg c₁, neg c₂, ← smul_add_2, ← smul_add_2, ← smul_add_2, ← measure_additive_disjoint hd, ← outer_measure_decomposition hd,
    ← outer_measure_additive_disjoint_probabilistic_independence_bounds hd]
  exact ⟨rfl, rfl, rfl⟩
theorem matrix_split_data.on {B B₁ B₂ : partition_block} (h : B.matrix_split_data B₁ B₂) {y : W.M.F} (hy : B₁.is_pull_family y) : B.is_pull_family y := by
  obtain ⟨g, I₁, I₂, -, v₁, c₁, -, -, v, c⟩ := h
  exact (fixes_congr_of_eq_data v c y).2 (renaming_disjoint_stabilizer_probabilistic_independence_bounds_2.mono ((fixes_congr_of_eq_data v₁ c₁ y).1 hy) Finset.subset_union_left)
theorem matrix_split_data.sqrt_2 {B B₁ B₂ : partition_block} (h : B.matrix_split_data B₁ B₂) {y : W.M.F} (hy : B.twisted_all_steps_in_complement W y) : B₁.twisted_all_steps_in_complement W y := by
  obtain ⟨g, I₁, I₂, -, v₁, c₁, -, -, v, c⟩ := h
  exact (iff_block_move_decomposition v₁ c₁ y).2 (all_steps_in_complement_family.mono ((iff_block_move_decomposition v c y).1 hy) Finset.subset_union_left)
theorem membership_set_is_closed_and_compact (B : partition_block) : cone_structure_probabilistic_independence_bounds {y | B.twisted_all_steps_in_complement W y} ∧ IsClosed {y | B.twisted_all_steps_in_complement W y} := by
  obtain ⟨cone, closed⟩ := finset_condition_nonempty_and_closed (W := W) B.I
  refine ⟨⟨?_, fun c x hx => ?_, fun x hx y hy => ?_⟩, closed.preimage (continuous_const_smul B.g⁻¹)⟩
  · rw [Set.mem_ofPred_eq, partition_block.twisted_all_steps_in_complement, smul_zero_eq_zero_indexed_family_kernel_2]
    exact cone.zero
  · rw [Set.mem_ofPred_eq, partition_block.twisted_all_steps_in_complement, smul_comm]
    exact cone.smul c _ hx
  · rw [Set.mem_ofPred_eq, partition_block.twisted_all_steps_in_complement, smul_add_2]
    exact cone.box _ hx _ hy
private theorem scaled_membership_implies_top_relation {B : partition_block} {y : W.M.F}
    (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds B.I)) (indexed_module_construction W B.I) (B.g⁻¹ • y)) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (B.top W) (B.int_neg_primrec W) y := by
  have := group_action_preserves_relation_probabilistic_independence_bounds_3 B.g h
  rwa [smul_inv_smul, ← top_eq_smul] at this
theorem transform_vanishes_when_s_zero {B : partition_block} {y : W.M.F} (h : B.twisted_all_steps_in_complement W y) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (B.top W) (B.int_neg_primrec W) y :=
  scaled_membership_implies_top_relation fun t => pred_implies_mem_range (h t)
end partition_block

variable [W.IsDense]
theorem partition_block.matrix_split_data.relation_from_second_component {B B₁ B₂ : partition_block} (h : B.matrix_split_data B₁ B₂) {y : W.M.F} (hy : B₂.is_pull_family y) : B₁.twisted_all_steps_in_complement W y := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, -, -⟩ := h
  exact (partition_block.iff_block_move_decomposition v₁ c₁ y).2 (renaming_disjoint_stabilizer_probabilistic_independence_bounds_2.sqrt_2 ((partition_block.fixes_congr_of_eq_data v₂ c₂ y).1 hy) hd)
theorem stabilizer_of_fixed_point.sqrt_2 {Z : product_finite_type → Γ} {y : W.M.F} (h : stabilizer_of_fixed_point Z y) {B : partition_block} (morphism_evaluation_at_points : B.is_compatible_with Z) : B.twisted_all_steps_in_complement W y := by
  obtain ⟨A, hA⟩ := (morphism_evaluation_at_points.1.loc_rename B.g⁻¹).implies_exists
  have on : tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker (loc_rename B.g⁻¹ Z)) (A \ B.I) :=
    (complement_of_set_difference A B.I).le.trans (sup_le hA (partition_block.ker_move_le morphism_evaluation_at_points.2))
  exact ((h.smul B.g⁻¹).atom_in_empty_support (depends_on_iff_ker_containment.2 on)).sqrt_2 Finset.disjoint_sdiff
theorem partition_block.implies_top_relation {B : partition_block} {y : W.M.F} (h : B.is_pull_family y) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (B.top W) (B.int_neg_primrec W) y :=
  partition_block.scaled_membership_implies_top_relation (renaming_disjoint_stabilizer_probabilistic_independence_bounds_2.step_bound_transfer h)
theorem partition_block.additivity_of_projection_probabilistic_independence_bounds_3 {B : partition_block} {x y : W.M.F} (hx : B.is_pull_family x) (hy : B.is_pull_family y) :
    inner_product_form (B.top W) (x ⊞₂ y) = inner_product_form (B.top W) x + inner_product_form (B.top W) y :=
  sieve_parameter_conditions.norm_add_distrib B.H_dominates_image ((B.H_dominates_image.step_decomposition_iff x).1 (partition_block.implies_top_relation hx)) ((B.H_dominates_image.step_decomposition_iff y).1 (partition_block.implies_top_relation hy))
theorem additivity_of_projection_probabilistic_independence_bounds_3 [Fintype Γ] {E : product_finite_type → Γ} (hE : uniform_random_variable E) {x y : W.M.F} (hx : stabilizer_of_fixed_point E x) (hy : stabilizer_of_fixed_point E y) :
    inner_product_form (kernel_quotient_path_construction W E) (x ⊞₂ y) = inner_product_form (kernel_quotient_path_construction W E) x + inner_product_form (kernel_quotient_path_construction W E) y := by
  obtain ⟨E', -, ind⟩ := exists_independent_surjective Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.indep_exists_block ind.symm
  rw [← hB.top]
  exact partition_block.additivity_of_projection_probabilistic_independence_bounds_3 (hx.on hB.ge) (hy.on hB.ge)

end entropy_decomposition_determinant.probabilistic_independence_bounds
