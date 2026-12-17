module
public import Proofs.renaming_subgroup
public import Proofs.agreement_on_index_sets

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.adapted_process_renaming
open nonzero_eval_subtype
set_option linter.unusedSectionVars false
variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {I I' : Finset N} {Y Y' Z : tree_node_tree_pullback_submodule N}

def convex_combination_probabilistic_independence_bounds_3 (I : Finset N) (a b : coordinate_function_space N) : coordinate_function_space N := fun n => if n ∈ I then b n else a n

theorem update_agrees_with_b_on_I_step_function_integral (a b : coordinate_function_space N) : submodule_family_from_aux I (convex_combination_probabilistic_independence_bounds_3 I a b) b := agree_on_set_iff.2 fun _ hn => ite_eq_left hn
theorem relation_symmetry_adapted_process_renaming (a b : coordinate_function_space N) : identity_lift_in_equivalence_class I a (convex_combination_probabilistic_independence_bounds_3 I a b) := mask_eq_zero_iff.2 fun _ hn => (ite_eq_right
    hn).symm

theorem restriction_of_related_eq_right {a b : coordinate_function_space N} (h : identity_lift_in_equivalence_class I a b) : convex_combination_probabilistic_independence_bounds_3 I a b = b :=
  funext fun n => by by_cases hn : n ∈ I <;> simp [convex_combination_probabilistic_independence_bounds_3, hn, mask_eq_zero_iff.1 h n]

theorem restriction_of_complement_eq (c : coordinate_function_space N) {a b : coordinate_function_space N} (h : submodule_family_from_aux I a b) : convex_combination_probabilistic_independence_bounds_3 I c a = convex_combination_probabilistic_independence_bounds_3 I c b :=
  funext fun n => by by_cases hn : n ∈ I <;> simp [convex_combination_probabilistic_independence_bounds_3, hn, agree_on_set_iff.1 h n]

theorem restriction_transitivity (c a : coordinate_function_space N) : convex_combination_probabilistic_independence_bounds_3 I' c (convex_combination_probabilistic_independence_bounds_3 I c a) = convex_combination_probabilistic_independence_bounds_3 (I ∩ I') c a :=
  funext fun n => by by_cases h₁ : n ∈ I <;> by_cases h₂ : n ∈ I' <;> simp [convex_combination_probabilistic_independence_bounds_3, h₁, h₂]

theorem disjoint_update_order (hd : Disjoint I I') : identity_lift_in_equivalence_class I ≤ submodule_family_from_aux I' :=
  fun _ _ e => agree_on_set_iff.2 fun n hn => mask_eq_zero_iff.1 e n (Finset.disjoint_right.1 hd hn)

theorem inf_complement_eq_bot : submodule_family_from_aux I ⊓ identity_lift_in_equivalence_class I = ⊥ := le_bot_iff.1 fun _ _ e => funext fun n =>
  if hn : n ∈ I then agree_on_set_iff.1 e.1 n hn else mask_eq_zero_iff.1 e.2 n hn

theorem sub_agreement_disjoint_complement (h : Y ≤ submodule_family_from_aux I) : Y ⊓ identity_lift_in_equivalence_class I = ⊥ :=
  le_bot_iff.1 ((inf_le_inf_right _ h).trans inf_complement_eq_bot.le)

theorem holds_monotone (h : Y.is_pull_family I) (le : I ⊆ I') : Y.is_pull_family I' := (subset_reverses_order le).trans h

theorem rename_inf_union (h : Y.is_pull_family I) (h' : Y'.is_pull_family I') : (Y ⊓ Y').is_pull_family (I ∪ I') :=
  le_inf (holds_monotone h Finset.subset_union_left) (holds_monotone h' Finset.subset_union_right)

theorem stable_under_intersection (h : Y.is_pull_family I) (h' : Y.is_pull_family I') : Y.is_pull_family (I ∩ I') := fun a b e =>
  Y.trans (h' (agree_on_set_iff.2 fun n hn => by by_cases hI : n ∈ I <;> simp [convex_combination_probabilistic_independence_bounds_3, hI, hn, agree_on_set_iff.1 e
      n]))
    (h (update_agrees_with_b_on_I_step_function_integral a b))

theorem complement_decomposition (h : Y.is_pull_family I) : Y ⊓ identity_lift_in_equivalence_class I ⊔ submodule_family_from_aux I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  exact (Y ⊓ identity_lift_in_equivalence_class I ⊔ submodule_family_from_aux I).trans
    (le_sup_left (a := Y ⊓ identity_lift_in_equivalence_class I) ⟨Y.trans e (Y.symm (h (update_agrees_with_b_on_I_step_function_integral a b))), relation_symmetry_adapted_process_renaming a b⟩)
    (le_sup_right (b := submodule_family_from_aux I) (update_agrees_with_b_on_I_step_function_integral a b))

theorem stable_disjoint_decomposition (h : Y.is_pull_family I) (h' : Y'.is_pull_family I') (hd : Disjoint I I') :
    Y ⊓ identity_lift_in_equivalence_class I ⊔ Y' ⊓ identity_lift_in_equivalence_class I' = Y ⊓ Y' ⊓ identity_lift_in_equivalence_class (I ∪ I') := by
  refine le_antisymm (sup_le (le_inf (le_inf inf_le_left (inf_le_right.trans ((disjoint_update_order
      hd).trans h')))
    (inf_le_right.trans (agree_outside_monotone Finset.subset_union_left))) (le_inf (le_inf (inf_le_right.trans
    ((disjoint_update_order hd.symm).trans
        h)) inf_le_left) (inf_le_right.trans (agree_outside_monotone Finset.subset_union_right))))
    fun a b e => ?_
  obtain ⟨⟨teichmuller_lift_one_teichmuller_lift_aggregation, eY'⟩, shift_odd_indexed_linear_map⟩ := e
  have h_nat_seq_bound : submodule_family_from_aux I' (convex_combination_probabilistic_independence_bounds_3 I a b) a := agree_on_set_iff.2 fun n hn => ite_eq_right (Finset.disjoint_right.1
      hd hn)
  have hcb : identity_lift_in_equivalence_class I' (convex_combination_probabilistic_independence_bounds_3 I a b) b :=
    mask_eq_zero_iff.2 fun n hn => by by_cases hI : n ∈ I <;> simp [convex_combination_probabilistic_independence_bounds_3, hI, hn, mask_eq_zero_iff.1 shift_odd_indexed_linear_map n]
  exact (Y ⊓ identity_lift_in_equivalence_class I ⊔ Y' ⊓ identity_lift_in_equivalence_class I').trans
    (le_sup_left (a := Y ⊓ identity_lift_in_equivalence_class I) ⟨Y.trans teichmuller_lift_one_teichmuller_lift_aggregation (Y.symm (h (update_agrees_with_b_on_I_step_function_integral a b))), relation_symmetry_adapted_process_renaming a b⟩)
    (le_sup_right (b := Y' ⊓ identity_lift_in_equivalence_class I') ⟨Y'.trans (h' h_nat_seq_bound) eY', hcb⟩)

def stable_under_renaming (I : Finset N) (Z : tree_node_tree_pullback_submodule N) : Prop := ∀ c a b, Z a b → Z (convex_combination_probabilistic_independence_bounds_3 I c a) (convex_combination_probabilistic_independence_bounds_3 I c b)

theorem stable_implies_restriction_property (h : Y.is_pull_family I) : stable_under_renaming I (Y ⊓ identity_lift_in_equivalence_class I) := fun c a b e =>
  ⟨Y.trans (h (update_agrees_with_b_on_I_step_function_integral c a)) (Y.trans e.1 (Y.symm (h (update_agrees_with_b_on_I_step_function_integral c b)))),
    mask_eq_zero_iff.2 fun _ hn => (ite_eq_right hn).trans (ite_eq_right hn).symm⟩

theorem stable_under_renaming.convex_inter (h : stable_under_renaming I Z) (h' : stable_under_renaming I' Z) : stable_under_renaming (I ∩ I') Z := fun c a b e => by
  rw [← restriction_transitivity, ← restriction_transitivity]
  exact h' c _ _ (h c a b e)

theorem stable_under_renaming.restriction_property_decomposition (h : stable_under_renaming I Z) (le : Z ≤ identity_lift_in_equivalence_class I) : Z = (Z ⊔ submodule_family_from_aux I) ⊓ identity_lift_in_equivalence_class I := by
  refine le_antisymm (le_inf le_sup_left le) fun a b e => ?_
  have := sup_le (a := Z) (b := submodule_family_from_aux I) (c := Setoid.comap (convex_combination_probabilistic_independence_bounds_3 I a) Z) (fun x y e' => h a x y e')
    (fun x y e' => by change Z (convex_combination_probabilistic_independence_bounds_3 I a x) (convex_combination_probabilistic_independence_bounds_3 I a y); rw [restriction_of_complement_eq a e']) e.1
  change Z (convex_combination_probabilistic_independence_bounds_3 I a a) (convex_combination_probabilistic_independence_bounds_3 I a b) at this
  rwa [restriction_of_related_eq_right ((identity_lift_in_equivalence_class I).refl' a), restriction_of_related_eq_right e.2] at this

theorem le_complement_intersection (h : Z ≤ identity_lift_in_equivalence_class I) (h' : Z ≤ identity_lift_in_equivalence_class I') : Z ≤ identity_lift_in_equivalence_class (I ∩ I') := fun _ _ e =>
  mask_eq_zero_iff.2 fun n hn => by
    rcases not_and_or.1 (Finset.mem_inter.not.1 hn) with hn | hn
    exacts [mask_eq_zero_iff.1 (h e) n hn, mask_eq_zero_iff.1 (h' e) n hn]

theorem bot_move_eq_bot_adapted_process_renaming (g : Equiv.Perm (coordinate_function_space N)) : (⊥ : tree_node_tree_pullback_submodule N).move g = ⊥ := (move_order_equiv g).map_bot
theorem top_move_eq_top_adapted_process_renaming (g : Equiv.Perm (coordinate_function_space N)) : (⊤ : tree_node_tree_pullback_submodule N).move g = ⊤ := (move_order_equiv g).map_top

private theorem renaming_preserves_relation_outside {g : Equiv.Perm (coordinate_function_space N)} (hg : Renaming g I) (hd : Disjoint I I')
    {x y : coordinate_function_space N} (e : identity_lift_in_equivalence_class I' x y) : identity_lift_in_equivalence_class I' (g x) (g y) := mask_eq_zero_iff.2 fun n hn => by
  by_cases hI : n ∈ I
  · exact agree_on_set_iff.1 (hg.2 x y (agree_on_set_iff.2 fun m hm => mask_eq_zero_iff.1 e m (Finset.disjoint_left.1 hd
      hm))) n hI
  · rw [mask_eq_zero_iff.1 (hg.1 x) n hI, mask_eq_zero_iff.1 (hg.1 y) n hI]
    exact mask_eq_zero_iff.1 e n hn

theorem renaming_fixes_complement_relation {g : Equiv.Perm (coordinate_function_space N)} (hg : Renaming g I) (hd : Disjoint I I') :
    (identity_lift_in_equivalence_class I').move g = identity_lift_in_equivalence_class I' :=
  Setoid.ext fun a b => ⟨fun e => by simpa only [Equiv.apply_symm_apply] using renaming_preserves_relation_outside hg hd e,
    fun e => renaming_preserves_relation_outside hg.action_preserves_membership hd e⟩

theorem conjugate_renaming {g r : Equiv.Perm (coordinate_function_space N)} (hg : Renaming g I) (h₁ : (submodule_family_from_aux I).move r = submodule_family_from_aux
    I')
    (h₂ : (identity_lift_in_equivalence_class I).move r = identity_lift_in_equivalence_class I') : Renaming (r * g * r⁻¹) I' := by
  refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
  · rw [← h₂]; change identity_lift_in_equivalence_class I (r.symm (r _)) _; rw [Equiv.symm_apply_apply]; exact hg.1 _
  · rw [← h₁] at e ⊢; change submodule_family_from_aux I (r.symm (r _)) (r.symm (r _))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hg.2 _ _ e

end entropy_decomposition_determinant.adapted_process_renaming
