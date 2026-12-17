module

public import Proofs.setoid_kernel_refinement
public import Proofs.distinguished_subset
public import Proofs.submodule_invariance
import Proofs.index_agreement_congruence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ Δ : Type}

theorem complement_of_set_difference (A I : Finset pair_index_type_entropy_decomposition_determinant) : setoid_ker_on_subset (A \ I) = setoid_ker_on_subset A ⊔ sqrt_2 I := by
  refine le_antisymm (fun a b e => ?_) (sup_le (nonzero_eval_subtype.support_antitone_subset Finset.sdiff_subset) nonzero_eval_subtype.agree_off_I_le_agree_on_complement)
  refine (setoid_ker_on_subset A ⊔ sqrt_2 I).trans' (y := fun n => if n ∈ A then a n else b n)
    (le_sup_left (a := setoid_ker_on_subset A) (nonzero_eval_subtype.agrees_on_finset_iff.2 fun n hn => (ite_eq_left hn).symm))
    (le_sup_right (b := sqrt_2 I) (nonzero_eval_subtype.agree_off_iff.2 fun n hn => ?_))
  split_ifs with h
  exacts [nonzero_eval_subtype.agrees_on_finset_iff.1 e n (Finset.mem_sdiff.2 ⟨h, hn⟩), rfl]
theorem closure_of_set_difference (A I : Finset pair_index_type_entropy_decomposition_determinant) : sqrt_2 (A \ I) = setoid_ker_on_subset I ⊓ sqrt_2 A := by
  refine le_antisymm (le_inf (fun a b e => nonzero_eval_subtype.agrees_on_finset_iff.2 fun n hn => nonzero_eval_subtype.agree_off_iff.1 e n (by simp [hn]))
    (nonzero_eval_subtype.agree_off_monotone Finset.sdiff_subset)) fun a b e => nonzero_eval_subtype.agree_off_iff.2 fun n hn => ?_
  by_cases hI : n ∈ I
  exacts [nonzero_eval_subtype.agrees_on_finset_iff.1 e.1 n hI, nonzero_eval_subtype.agree_off_iff.1 e.2 n fun hA => hn (Finset.mem_sdiff.2 ⟨hA, hI⟩)]
theorem complement_of_union (I J : Finset pair_index_type_entropy_decomposition_determinant) : setoid_ker_on_subset (I ∪ J) = setoid_ker_on_subset I ⊓ setoid_ker_on_subset J :=
  Setoid.ext fun _ _ => nonzero_eval_subtype.agrees_on_finset_iff.trans (Finset.forall_mem_union.trans (and_congr nonzero_eval_subtype.agrees_on_finset_iff nonzero_eval_subtype.agrees_on_finset_iff).symm)
theorem closure_of_union (I J : Finset pair_index_type_entropy_decomposition_determinant) : sqrt_2 (I ∪ J) = sqrt_2 I ⊔ sqrt_2 J := by
  refine le_antisymm (fun a b e => ?_)
    (sup_le (nonzero_eval_subtype.agree_off_monotone Finset.subset_union_left) (nonzero_eval_subtype.agree_off_monotone Finset.subset_union_right))
  refine (sqrt_2 I ⊔ sqrt_2 J).trans' (y := fun n => if n ∈ I then b n else a n)
    (le_sup_left (a := sqrt_2 I) (nonzero_eval_subtype.agree_off_iff.2 fun n hn => (ite_eq_right hn).symm))
    (le_sup_right (b := sqrt_2 J) (nonzero_eval_subtype.agree_off_iff.2 fun n hn => ?_))
  split_ifs with h
  exacts [rfl, nonzero_eval_subtype.agree_off_iff.1 e n (by simp [h, hn])]
theorem rename_move_disjoint_invariant {g : equiv_relabeling_as_monodromy_matrix} {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g.1 I') (hd : Disjoint I I') :
    (sqrt_2 I).move g.1 = sqrt_2 I := by
  have split : sqrt_2 I = setoid_ker_on_subset I' ⊓ sqrt_2 (I ∪ I') := by
    rw [← closure_of_set_difference, Finset.union_sdiff_cancel_right hd]
  rw [split, tree_node_tree_pullback_submodule.move_inf_distributes_entropy_decomposition_determinant_2, hg.perm_moves_index_set.1, (hg.mono Finset.subset_union_right).perm_moves_index_set.2]

theorem step_commutes_with_group_action_probabilistic_independence_bounds (g : equiv_relabeling_as_monodromy_matrix) (y : W.M.F) (t : ℝ) : (g • y).step t = (W.act.hom g).app Unit (y.step t) := rfl

theorem group_action_preserves_membership {g : equiv_relabeling_as_monodromy_matrix} {J J' : Finset pair_index_type_entropy_decomposition_determinant} (h₁ : (setoid_ker_on_subset J).move g.1 = setoid_ker_on_subset J')
    (h₂ : (sqrt_2 J).move g.1 = sqrt_2 J') {U : W.M.Sub Unit} (hU : U ∈ step_function_set path_x.is_admissible_path_admissible_path_inner_product W.F J) :
    (W.act.hom g).app Unit U ∈ step_function_set path_x.is_admissible_path_admissible_path_inner_product W.F J' := by
  obtain ⟨x, a, hx, on, rfl⟩ := hU
  exact ⟨_, a, hx.move g.2, on.move h₁ h₂, W.action_step_commute g x a hx⟩

theorem membership_monotone_in_finite_set {I J : Finset pair_index_type_entropy_decomposition_determinant} (h : I ⊆ J) : step_function_set path_x.is_admissible_path_admissible_path_inner_product W.F I ⊆ step_function_set path_x.is_admissible_path_admissible_path_inner_product W.F J :=
  fun _ ⟨x, a, hx, on, e⟩ => ⟨x, a, hx, on.support_monotone_admissible_path_inner_product h, e⟩

theorem group_action_fixes_disjoint_elements {g : equiv_relabeling_as_monodromy_matrix} {I J : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g.1 I) (hd : Disjoint I J)
    {U : W.M.Sub Unit} (hU : U ∈ step_function_set path_x.is_admissible_path_admissible_path_inner_product W.F J) : (W.act.hom g).app Unit U = U := by
  obtain ⟨x, a, hx, on, rfl⟩ := hU
  rw [W.action_step_commute g x a hx, on.move_disjoint_support_trivial hg hd]

theorem in_complement_family.move {g : equiv_relabeling_as_monodromy_matrix} {I I' : Finset pair_index_type_entropy_decomposition_determinant} (h₁ : (setoid_ker_on_subset I').move g.1 = setoid_ker_on_subset I)
    (h₂ : (sqrt_2 I').move g.1 = sqrt_2 I) {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : in_complement_family W I' S) :
    in_complement_family W I ((W.act.hom g).app ι S) := by
  refine finite_strict_complete_distance.app_maps_closure_into_closure (W.log_bound_invariant g ι) (𝒰 := complement_family W I') (fun U ⟨J, hd, hU⟩ => ?_) h
  obtain ⟨A, hg⟩ := g.2
  have keep := (hg.mono (Finset.subset_union_left (s₂ := J))).perm_moves_index_set
  refine ⟨(A ∪ J) \ I, Finset.disjoint_sdiff, group_action_preserves_membership (J := (A ∪ J) \ I') ?_ ?_
    (membership_monotone_in_finite_set (Finset.subset_sdiff.2 ⟨Finset.subset_union_right, hd.symm⟩) hU)⟩
  · rw [complement_of_set_difference, complement_of_set_difference, tree_node_tree_pullback_submodule.move_sup_distributes, keep.1, h₂]
  · rw [closure_of_set_difference, closure_of_set_difference, tree_node_tree_pullback_submodule.move_inf_distributes_entropy_decomposition_determinant_2, keep.2, h₁]

theorem all_steps_in_complement_family.move {g : equiv_relabeling_as_monodromy_matrix} {I I' : Finset pair_index_type_entropy_decomposition_determinant} (h₁ : (setoid_ker_on_subset I').move g.1 = setoid_ker_on_subset I)
    (h₂ : (sqrt_2 I').move g.1 = sqrt_2 I) {y : W.M.F} (h : all_steps_in_complement_family W I' y) : all_steps_in_complement_family W I (g • y) :=
  fun t => (h t).move h₁ h₂

theorem unit_sub_witness_exists (𝒰 : Set (W.M.Sub Unit)) : distinguished_subset (W.M.approximable_set_matroid_filtration_valuation 𝒰 Unit) :=
  ⟨finite_strict_complete_distance.generated_submodule_in_closure_matroid_filtration_valuation_2 (.top _), finite_strict_complete_distance.generated_submodule_in_closure_matroid_filtration_valuation_2 (.bot _), (finite_strict_complete_distance.closure_system_from_set_alt 𝒰).sup, (finite_strict_complete_distance.closure_system_from_set_alt 𝒰).inf,
    fun _ => finite_strict_complete_distance.approximation_in_closure⟩

theorem finset_condition_nonempty_and_closed (I : Finset pair_index_type_entropy_decomposition_determinant) : cone_structure_probabilistic_independence_bounds {y | all_steps_in_complement_family W I y} ∧ IsClosed {y | all_steps_in_complement_family W I y} :=
  have h := unit_sub_witness_exists (complement_family W I)
  ⟨⟨h.zero_step_eq_ite, fun c _ => h.smul_step_eq_step_div c, fun _ hx _ hy => h.add_step hx hy⟩, h.is_closed_step_in_domain⟩
theorem all_steps_in_complement_family.mono {I J : Finset pair_index_type_entropy_decomposition_determinant} {y : W.M.F} (h : all_steps_in_complement_family W I y) (left_kernel_of_one_minus_eps : J ⊆ I) : all_steps_in_complement_family W J y :=
  fun t => finite_strict_complete_distance.val_mono_of_divides (𝒰 := complement_family W I) (fun _ hU => hU.imp fun _ hU => ⟨hU.1.mono_left left_kernel_of_one_minus_eps, hU.2⟩) (h t)
theorem all_steps_in_complement_family.g {I I' : Finset pair_index_type_entropy_decomposition_determinant} {y : W.M.F} (h : all_steps_in_complement_family W I y) {g : equiv_relabeling_as_monodromy_matrix} (hg : Renaming g.1 I')
    (hd : Disjoint I I') : all_steps_in_complement_family W I (g • y) :=
  h.move (hg.move_disjoint_support_trivial hd.symm le_rfl) (rename_move_disjoint_invariant hg hd)
theorem step_in_subobject_implies_condition {I : Finset pair_index_type_entropy_decomposition_determinant} {y : W.M.F}
    (h : ∀ t, y.step t ∈ W.M.approximable_set_matroid_filtration_valuation (step_function_set path_x.is_admissible_path_admissible_path_inner_product W.F I) Unit) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I y := fun g _ hg hd =>
  step_function_structure_entropy_decomposition_determinant.ext (funext fun t =>
    finite_strict_complete_distance.app_identity_on_closure (W.log_bound_invariant g Unit) (fun _ hU => group_action_fixes_disjoint_elements hg hd.symm hU) (h t))
theorem lifted_step_condition {I : Finset pair_index_type_entropy_decomposition_determinant} {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_valid_path I) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I (W.F x) := fun g _ hg hd => by
  rw [group_action_commutes_with_F g ⟨I, h⟩, h.move_disjoint_support_trivial hg hd.symm]

theorem subobject_factorization_exists {ι : Type} [Fintype ι] {S : W.M.Sub ι} (h : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive W.step_family ι S) :
    ∃ I, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product W.F I) ι S := by
  have mono : ∀ {ι : Type} [Fintype ι] {S : W.M.Sub ι} {I J : Finset pair_index_type_entropy_decomposition_determinant}, I ⊆ J →
      matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product W.F I) ι S → matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product W.F J) ι S :=
    fun hIJ => matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.mono fun _ hU => .gen (membership_monotone_in_finite_set hIJ hU)
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b =>
    exact a.elim fun I a => b.elim fun J b =>
      ⟨I ∪ J, (mono Finset.subset_union_left a).inf (mono Finset.subset_union_right b)⟩
  | sup _ _ a b =>
    exact a.elim fun I a => b.elim fun J b =>
      ⟨I ∪ J, (mono Finset.subset_union_left a).sup (mono Finset.subset_union_right b)⟩
  | map t _ a => exact a.imp fun _ a => a.map t
  | comap t _ a => exact a.imp fun _ a => a.comap t

variable [W.IsDense]
theorem approximation_by_indexed_subobject {ι : Type} [Fintype ι] (S : W.M.Sub ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive W.step_family ι T ∧ valued_lattice.join_meet_val_diff S T < ε :=
  (admissible_structure_entropy_decomposition_determinant.IsDense.dense (W := W) ι).ge (Set.mem_univ S) ε hε
theorem finite_step_approximation_probabilistic_independence_bounds_2 (y : W.M.F) {ε : ℝ} (hε : 0 < ε) : ∃ (I : Finset pair_index_type_entropy_decomposition_determinant) (y' : W.M.F), dist y y' ≤ ε ∧
    (Set.range y'.step).Finite ∧ ∀ t, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product W.F I) Unit (y'.step t) := by
  obtain ⟨z, hd, fin, feasible_set_def⟩ := Metric.dense_iff.1 (step_function_structure_entropy_decomposition_determinant.finite_range_in_dense_set_is_dense (𝒟 := {S | matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive W.step_family Unit S})
    (.top _) (.bot _) (fun _ a _ b => a.sup b) fun S _ => approximation_by_indexed_subobject S) y ε hε
  have on : ∀ S ∈ fin.toFinset, ∃ I, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product W.F I) Unit S := fun S hS => by
    obtain ⟨t, rfl⟩ := fin.mem_toFinset.1 hS
    exact subobject_factorization_exists (feasible_set_def t)
  choose! I hI using on
  refine ⟨fin.toFinset.biUnion I, z, (Metric.mem_ball'.1 hd).le, fin, fun t => ?_⟩
  have mem : z.step t ∈ fin.toFinset := fin.mem_toFinset.2 ⟨t, rfl⟩
  exact (hI _ mem).mono fun _ hU => .gen (membership_monotone_in_finite_set (Finset.subset_biUnion_of_mem I mem) hU)
theorem renaming_disjoint_stabilizer_probabilistic_independence_bounds_2.sqrt_2 {I I' : Finset pair_index_type_entropy_decomposition_determinant} {y : W.M.F} (h : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I y) (hd : Disjoint I' I) :
    all_steps_in_complement_family W I' y := by
  intro t ε hε
  obtain ⟨T, hT, of_target⟩ := approximation_by_indexed_subobject (y.step t) hε
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := subobject_factorization_exists hT
  obtain ⟨σ, size, involution_is_involutive_involution_properties, exists_independent_single_family, fix⟩ := exists_perm_disjoint_image I' (I ∪ J)
  obtain ⟨g, hg, -, move⟩ := size_preserving_perm_gives_renaming σ (fun n => congrArg (· + 2) (size n)) _ fix
  let γ : equiv_relabeling_as_monodromy_matrix := ⟨g, _, hg⟩
  have hy : γ • y = y := h γ _ hg (Finset.disjoint_union_right.2 ⟨hd.symm, exists_independent_single_family.symm.mono_left (by grind)⟩)
  have hJ' : Disjoint I' (J.image σ) := Finset.disjoint_left.2 fun n hn hn' => by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn'
    refine Finset.disjoint_left.1 exists_independent_single_family (Finset.mem_image_of_mem σ hn) ?_
    rw [← Equiv.Perm.mul_apply, involution_is_involutive_involution_properties, Equiv.Perm.one_apply]
    grind
  refine ⟨(W.act.hom γ).app Unit T, (W.act.hom γ).product_eval (fun U hU => .gen ?_) left_kernel_of_one_minus_eps, ?_⟩
  · exact ⟨_, hJ', group_action_preserves_membership (move J).1 (move J).2 hU⟩
  · rw [← hy, step_commutes_with_group_action_probabilistic_independence_bounds]
    exact (finite_strict_complete_distance.app_distance_nonincreasing (W.log_bound_invariant γ Unit) _ _).trans_lt of_target

end entropy_decomposition_determinant.probabilistic_independence_bounds
