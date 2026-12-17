module

public import Proofs.kernel_equivariance_local
public import Proofs.distinguished_subset_steps
public import Proofs.submodule_invariant_endomorphism
import Proofs.agreement_on_index_sets

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ Δ : Type}

private theorem setoid_sup_transitive {r s : Setoid (coordinate_function_space pair_index_type_entropy_decomposition_determinant)} {ω μ ω' : coordinate_function_space pair_index_type_entropy_decomposition_determinant} (h₁ : r ω μ)
    (h₂ : s μ ω') : (r ⊔ s) ω ω' :=
  (r ⊔ s).iseqv.trans (le_sup_left (b := s) h₁) (le_sup_right (a := r) h₂)

theorem sdiff_eq_sup (A I : Finset pair_index_type_entropy_decomposition_determinant) : submodule_family_from_aux (A \ I) = submodule_family_from_aux A ⊔ identity_lift_in_equivalence_class I := by
  refine le_antisymm (fun ω ω' h => ?_)
    (sup_le (nonzero_eval_subtype.subset_reverses_order Finset.sdiff_subset) nonzero_eval_subtype.agree_outside_le_agree_on_complement)
  simp only [nonzero_eval_subtype.agree_on_set_iff, Finset.mem_sdiff] at h
  exact setoid_sup_transitive (μ := fun n => if n ∈ I then ω n else ω' n)
    (nonzero_eval_subtype.agree_on_set_iff.2 fun _ _ => by grind) (nonzero_eval_subtype.mask_eq_zero_iff.2 fun _ _ => by grind)

theorem sdiff_eq_inf (A I : Finset pair_index_type_entropy_decomposition_determinant) : identity_lift_in_equivalence_class (A \ I) = submodule_family_from_aux I ⊓ identity_lift_in_equivalence_class A :=
  Setoid.ext fun _ _ => by
    simp only [Setoid.inf_iff_and, nonzero_eval_subtype.agree_on_set_iff, nonzero_eval_subtype.mask_eq_zero_iff, Finset.mem_sdiff]; grind

theorem union_eq_inf (I J : Finset pair_index_type_entropy_decomposition_determinant) : submodule_family_from_aux (I ∪ J) = submodule_family_from_aux I ⊓ submodule_family_from_aux J :=
  independent_family_measure.union_eq_inf I J

theorem union_eq_sup (I J : Finset pair_index_type_entropy_decomposition_determinant) : identity_lift_in_equivalence_class (I ∪ J) = identity_lift_in_equivalence_class I ⊔ identity_lift_in_equivalence_class J := by
  refine le_antisymm (fun ω ω' h => ?_)
    (sup_le (nonzero_eval_subtype.agree_outside_monotone Finset.subset_union_left) (nonzero_eval_subtype.agree_outside_monotone Finset.subset_union_right))
  simp only [nonzero_eval_subtype.mask_eq_zero_iff, Finset.mem_union, not_or] at h
  exact setoid_sup_transitive (μ := fun n => if n ∈ I then ω' n else ω n)
    (nonzero_eval_subtype.mask_eq_zero_iff.2 fun _ _ => by grind) (nonzero_eval_subtype.mask_eq_zero_iff.2 fun _ _ => by grind)

theorem renaming_fixes_complement_relation {g : equiv_relabeling_as_monodromy_matrix} {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g.1 I')
    (hd : Disjoint I I') : (identity_lift_in_equivalence_class I).move g.1 = identity_lift_in_equivalence_class I := by
  rw [independent_family_measure.sigma_algebra_disjoint_decomposition hd, tree_node_tree_pullback_submodule.move_inf_distributes_entropy_decomposition_determinant_3, hg.shift_moves_on_finset_image_scaled_gamma_and_measure_construction_2.1,
    (hg.mono Finset.subset_union_right).shift_moves_on_finset_image_scaled_gamma_and_measure_construction_2.2]

theorem step_commutes_with_action_probabilistic_independence_bounds (g : equiv_relabeling_as_monodromy_matrix) (y : W.M.F) (t : ℝ) :
    (g • y).step t = (W.act.hom g).app Unit (y.step t) := rfl

theorem membership_preserved_under_move {g : equiv_relabeling_as_monodromy_matrix} {J J' : Finset pair_index_type_entropy_decomposition_determinant} (h₁ : (submodule_family_from_aux J).move g.1 = submodule_family_from_aux J')
    (h₂ : (identity_lift_in_equivalence_class J).move g.1 = identity_lift_in_equivalence_class J') {U : W.M.Sub Unit} (hU : U ∈ step_function_set path_x.exact_normal_structure W.F J) :
    (W.act.hom g).app Unit U ∈ step_function_set path_x.exact_normal_structure W.F J' := by
  obtain ⟨x, a, -, hx, rfl⟩ := hU
  exact ⟨_, a, ⟨_, hx.move h₁ h₂⟩, hx.move h₁ h₂, W.transfer_map_on_scaled_filtration g x a ⟨_, hx⟩⟩

theorem membership_monotone_in_index_probabilistic_independence_bounds {I J : Finset pair_index_type_entropy_decomposition_determinant} (h : I ⊆ J) :
    step_function_set path_x.exact_normal_structure W.F I ⊆ step_function_set path_x.exact_normal_structure W.F J :=
  fun _ ⟨x, a, hp, hx, e⟩ => ⟨x, a, hp, nonzero_eval_subtype.agree_on_subset_monotone hx h, e⟩

theorem act_fixes_disjoint_membership {g : equiv_relabeling_as_monodromy_matrix} {I J : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g.1 I)
    (hd : Disjoint I J)
    {U : W.M.Sub Unit} (hU : U ∈ step_function_set path_x.exact_normal_structure W.F J) : (W.act.hom g).app Unit U = U := by
  obtain ⟨x, a, hx, hxJ, rfl⟩ := hU
  rw [W.transfer_map_on_scaled_filtration g x a hx, hxJ.move_fixes_disjoint_support hg hd]

theorem is_disjoint_from.move {g : equiv_relabeling_as_monodromy_matrix} {I I' : Finset pair_index_type_entropy_decomposition_determinant} (h₁ : (submodule_family_from_aux I').move g.1 = submodule_family_from_aux I)
    (h₂ : (identity_lift_in_equivalence_class I').move g.1 = identity_lift_in_equivalence_class I) {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : is_disjoint_from W I' S) :
    is_disjoint_from W I ((W.act.hom g).app ι S) := by
  refine finite_strict_complete_distance.hom_maps_closure_to_closure (W.log_bound_invariant g ι) (fun U hU => ?_) h
  obtain ⟨J, left_kernel_of_one_minus_eps, hU⟩ := hU
  obtain ⟨A, hA⟩ := g.2
  obtain ⟨hfB, h_lt_pair⟩ := (hA.mono (Finset.subset_union_right (s₁ := J ∪ I'))).shift_moves_on_finset_image_scaled_gamma_and_measure_construction_2
  have hJ' : J ⊆ (J ∪ I' ∪ A) \ I' := Finset.subset_sdiff.2
    ⟨Finset.subset_union_left.trans Finset.subset_union_left, left_kernel_of_one_minus_eps.symm⟩
  refine ⟨(J ∪ I' ∪ A) \ I, Finset.disjoint_sdiff, membership_preserved_under_move ?_ ?_ (membership_monotone_in_index_probabilistic_independence_bounds hJ' hU)⟩
  · rw [sdiff_eq_sup, tree_node_tree_pullback_submodule.move_sup_distributes, hfB, h₂, ← sdiff_eq_sup]
  · rw [sdiff_eq_inf, tree_node_tree_pullback_submodule.move_inf_distributes_entropy_decomposition_determinant_3, h₁, h_lt_pair, ← sdiff_eq_inf]

theorem all_steps_in_complement_family.move {g : equiv_relabeling_as_monodromy_matrix} {I I' : Finset pair_index_type_entropy_decomposition_determinant} (h₁ : (submodule_family_from_aux I').move g.1 = submodule_family_from_aux I)
    (h₂ : (identity_lift_in_equivalence_class I').move g.1 = identity_lift_in_equivalence_class I) {y : W.M.F} (h : all_steps_in_complement_family W I' y) :
    all_steps_in_complement_family W I (g • y) := fun t => is_disjoint_from.move h₁ h₂ (h t)

theorem unit_sub_is_top (𝒰 : Set (W.M.Sub Unit)) : distinguished_subset (W.M.compatible_subring_structure 𝒰 Unit) where
  top := by
    rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_zero_eq_top (ι := Unit) (⊥ : W.M.Sub Unit)]
    exact finite_strict_complete_distance.cover_membership_implies_cover_op (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.comap 0 (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot Unit))
  bot := finite_strict_complete_distance.cover_membership_implies_cover_op (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot Unit)
  sup := (finite_strict_complete_distance.sublattice_via 𝒰).sup
  inf := (finite_strict_complete_distance.sublattice_via 𝒰).inf
  lim := fun _ => finite_strict_complete_distance.approximation_implies_closure_membership

theorem indexed_set_is_open_and_closed (I : Finset pair_index_type_entropy_decomposition_determinant) :
    convex_cone_with_addition {y | all_steps_in_complement_family W I y} ∧ IsClosed {y | all_steps_in_complement_family W I y} :=
  have h := unit_sub_is_top (W := W) (disjoint_complement_family W I)
  ⟨⟨h.zero_step_in_distinguished_subset, fun c _ => h.smul_step_eq_apply c, fun _ hx _ => h.add_step_in_D hx⟩, h.isClosed_D_step_set⟩

theorem all_steps_in_complement_family.mono {I J : Finset pair_index_type_entropy_decomposition_determinant} {y : W.M.F} (h : all_steps_in_complement_family W I y)
    (left_kernel_of_one_minus_eps : J ⊆ I) : all_steps_in_complement_family W J y :=
  fun t => finite_strict_complete_distance.mulSet_mono (𝒰 := disjoint_complement_family W I) (𝒰' := disjoint_complement_family W J)
    (fun _ ⟨I', hd, hU⟩ => ⟨I', hd.mono_left left_kernel_of_one_minus_eps, hU⟩) (h t)

theorem all_steps_in_complement_family.g {I I' : Finset pair_index_type_entropy_decomposition_determinant} {y : W.M.F} (h : all_steps_in_complement_family W I y) {g : equiv_relabeling_as_monodromy_matrix}
    (hg : Renaming g.1 I') (hd : Disjoint I I') : all_steps_in_complement_family W I (g • y) := by
  refine h.move ?_ (renaming_fixes_complement_relation hg hd)
  rw [← Finset.union_sdiff_cancel_right hd, sdiff_eq_sup, tree_node_tree_pullback_submodule.move_sup_distributes,
    (hg.mono Finset.subset_union_right).shift_moves_on_finset_image_scaled_gamma_and_measure_construction_2.1, hg.shift_moves_on_finset_image_scaled_gamma_and_measure_construction_2.2]

theorem step_in_sub_implies_predicate {I : Finset pair_index_type_entropy_decomposition_determinant} {y : W.M.F}
    (h : ∀ t, y.step t ∈ W.M.compatible_subring_structure (step_function_set path_x.exact_normal_structure W.F I) Unit) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y :=
  fun g _ hg hd => step_function_structure_entropy_decomposition_determinant.ext (funext fun t => by
    rw [step_commutes_with_action_probabilistic_independence_bounds]
    exact finite_strict_complete_distance.hom_fixes_closure_element (W.log_bound_invariant g Unit)
        (fun _ => act_fixes_disjoint_membership hg hd.symm) (h t))

theorem lifted_element_satisfies_predicate {I : Finset pair_index_type_entropy_decomposition_determinant} {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_valid_path I) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (W.F x) :=
  step_in_sub_implies_predicate fun t => finite_strict_complete_distance.cover_membership_implies_cover_op (.gen ⟨x, t, ⟨I, h⟩, h, rfl⟩)

theorem exists_finite_index_realization {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive W.step_family ι S) :
    ∃ I, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure W.F I) ι S := by
  induction h with
  | gen hU => obtain ⟨x, a, ⟨I, hI⟩, rfl⟩ := hU; exact ⟨I, .gen ⟨x, a, ⟨I, hI⟩, hI, rfl⟩⟩
  | bot ι => exact ⟨∅, .bot ι⟩
  | inf _ _ hA hB | sup _ _ hA hB =>
    obtain ⟨⟨I, hI⟩, J, left_kernel_of_one_minus_eps⟩ := And.intro hA hB
    exact ⟨I ∪ J, by
      constructor <;> [exact hI.mono fun _ hU => .gen (membership_monotone_in_index_probabilistic_independence_bounds Finset.subset_union_left hU);
        exact left_kernel_of_one_minus_eps.mono fun _ hU => .gen (membership_monotone_in_index_probabilistic_independence_bounds Finset.subset_union_right hU)]⟩
  | map t _ hA => exact hA.imp fun _ => .map t
  | comap t _ hB => exact hB.imp fun _ => .comap t

variable [W.IsDense]

theorem exists_approximate_subcover {ι : Type} [Fintype ι] (S : W.M.Sub ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive W.step_family ι T ∧ valued_lattice.D1_lt_d S T < ε :=
  (show S ∈ W.M.compatible_subring_structure W.step_family ι by rw [admissible_structure_entropy_decomposition_determinant.IsDense.dense]; trivial) ε hε

theorem finite_step_approximation_probabilistic_independence_bounds_3 (y : W.M.F) {ε : ℝ} (hε : 0 < ε) : ∃ (I : Finset pair_index_type_entropy_decomposition_determinant) (y' : W.M.F),
    dist y y' ≤ ε ∧ (Set.range y'.step).Finite ∧
    ∀ t, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure W.F I) Unit (y'.step t) := by
  obtain ⟨z, hz, fin, feasible_set_def⟩ := Metric.dense_iff.1
    (step_function_structure_entropy_decomposition_determinant.finite_step_dense_sublattice_is_dense (𝒟 := {S | matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive W.step_family Unit S}) (.gen W.top_in) (.bot Unit)
      (fun _ ha _ => .sup ha) fun a _ => exists_approximate_subcover a) y ε hε
  have := fin.fintype
  choose names h_matrix_eq_2 using fun S : Set.range z.step => exists_finite_index_realization (S.2.choose_spec ▸ feasible_set_def _)
  exact ⟨Finset.univ.sup names, z, (Metric.mem_ball'.1 hz).le, fin, fun t =>
    (h_matrix_eq_2 ⟨_, t, rfl⟩).mono fun _ hU =>
      .gen (membership_monotone_in_index_probabilistic_independence_bounds (Finset.le_sup (Finset.mem_univ ⟨_, t, rfl⟩)) hU)⟩

private theorem involution_move_on_image {τ : ℕ → Equiv.Perm ℕ} (inv : Function.Involutive (apply_perm_at_index τ))
    (A : Finset pair_index_type_entropy_decomposition_determinant) : tree_node_tree_pullback_submodule.move (perm_of_family_perms τ) (submodule_family_from_aux (A.image (apply_perm_at_index τ))) = submodule_family_from_aux A ∧
      tree_node_tree_pullback_submodule.move (perm_of_family_perms τ) (identity_lift_in_equivalence_class (A.image (apply_perm_at_index τ))) = identity_lift_in_equivalence_class A := by
  have point (ω : saturation_set) (m : pair_index_type_entropy_decomposition_determinant) : perm_of_family_perms τ ω (apply_perm_at_index τ m) = ω m := by
    simp only [perm_of_family_perms, apply_perm_at_index, Equiv.coe_fn_mk]; rw [Equiv.symm_apply_apply]; rfl
  simp only [tree_node_tree_pullback_submodule.move, independent_family_measure.perm_self_inverse_independent_family_measure_3 inv]
  refine ⟨Setoid.ext fun ω ω' => ?_, Setoid.ext fun ω ω' => ?_⟩ <;>
    simp only [Setoid.comap_rel, nonzero_eval_subtype.agree_on_set_iff, nonzero_eval_subtype.mask_eq_zero_iff]
  · rw [Finset.forall_mem_image]; simp only [point]; rfl
  · rw [inv.surjective.forall]; simp only [inv.injective.mem_finset_image, point]; rfl

theorem renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.identity_lift_in_equivalence_class {I I' : Finset pair_index_type_entropy_decomposition_determinant} {y : W.M.F} (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y) (hd : Disjoint I' I) :
    all_steps_in_complement_family W I' y := by
  refine (indexed_set_is_open_and_closed I').2.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨J, z, hz, -, feasible_set_def⟩ := finite_step_approximation_probabilistic_independence_bounds_3 y (half_pos hε)
  obtain ⟨g, I'', entropy_dual_neg, ex⟩ := exists_disjoint_extension I' (I ∪ J)
  simp only [Finset.disjoint_union_right] at entropy_dual_neg
  have fix : g • y = y := h g _ (related_by_perm_on_finset.renaming ex).1
      (Finset.disjoint_union_right.2 ⟨hd.symm, entropy_dual_neg.2.1.symm⟩)
  obtain ⟨τ, hg, inv, g_S_bound, -⟩ := ex
  obtain ⟨involution_image_2, involution_image⟩ := involution_move_on_image inv I'
  rw [← hg, g_S_bound] at involution_image_2 involution_image
  refine ⟨g • z, all_steps_in_complement_family.move involution_image_2 involution_image fun t => finite_strict_complete_distance.cover_membership_implies_cover_op
    (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.mono (𝒱 := disjoint_complement_family W I'') (fun _ hU => .gen ⟨J, entropy_dual_neg.2.2, hU⟩) (feasible_set_def t)),
    by rw [← fix, _root_.dist_smul]; linarith⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
