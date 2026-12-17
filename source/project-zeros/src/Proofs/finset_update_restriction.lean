module
public import Proofs.renaming_subgroup
public import Proofs.agreement_on_index_sets

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.adapted_process_renaming
open nonzero_eval_subtype
set_option linter.unusedSectionVars false
variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {I I' : Finset N} {Y Y' Z : tree_node_tree_pullback_submodule N}

def matrix_patch (I : Finset N) (a b : coordinate_function_space N) : coordinate_function_space N := fun n => if n ∈ I then b n else a n

theorem update_agrees_with_b_on_I_step_function_integral (a b : coordinate_function_space N) : rescaled_eta I (matrix_patch I a b) b := agree_on_finset.2 fun _ hn => ite_eq_left hn
theorem relation_symmetry_adapted_process_renaming (a b : coordinate_function_space N) : sqrt_2 I a (matrix_patch I a b) := agree_outside_finset.2 fun _ hn => (ite_eq_right
    hn).symm

theorem restriction_of_related_eq_right {a b : coordinate_function_space N} (h : sqrt_2 I a b) : matrix_patch I a b = b :=
  funext fun n => by by_cases hn : n ∈ I <;> simp [matrix_patch, hn, agree_outside_finset.1 h n]

theorem restriction_of_complement_eq (c : coordinate_function_space N) {a b : coordinate_function_space N} (h : rescaled_eta I a b) : matrix_patch I c a = matrix_patch I c b :=
  funext fun n => by by_cases hn : n ∈ I <;> simp [matrix_patch, hn, agree_on_finset.1 h n]

theorem restriction_transitivity (c a : coordinate_function_space N) : matrix_patch I' c (matrix_patch I c a) = matrix_patch (I ∩ I') c a :=
  funext fun n => by by_cases h₁ : n ∈ I <;> by_cases h₂ : n ∈ I' <;> simp [matrix_patch, h₁, h₂]

theorem disjoint_update_order (hd : Disjoint I I') : sqrt_2 I ≤ rescaled_eta I' :=
  fun _ _ e => agree_on_finset.2 fun n hn => agree_outside_finset.1 e n (Finset.disjoint_right.1 hd hn)

theorem inf_eq_bot_2 : rescaled_eta I ⊓ sqrt_2 I = ⊥ := le_bot_iff.1 fun _ _ e => funext fun n =>
  if hn : n ∈ I then agree_on_finset.1 e.1 n hn else agree_outside_finset.1 e.2 n hn

theorem sub_agreement_disjoint_complement (h : Y ≤ rescaled_eta I) : Y ⊓ sqrt_2 I = ⊥ :=
  le_bot_iff.1 ((inf_le_inf_right _ h).trans inf_eq_bot_2.le)

theorem agreement_monotone_in_set (h : Y.is_pull_family I) (le : I ⊆ I') : Y.is_pull_family I' := (subset_reverses_order le).trans h

theorem rename_inf_union (h : Y.is_pull_family I) (h' : Y'.is_pull_family I') : (Y ⊓ Y').is_pull_family (I ∪ I') :=
  le_inf (agreement_monotone_in_set h Finset.subset_union_left) (agreement_monotone_in_set h' Finset.subset_union_right)

theorem stable_under_intersection (h : Y.is_pull_family I) (h' : Y.is_pull_family I') : Y.is_pull_family (I ∩ I') := fun a b e =>
  Y.trans (h' (agree_on_finset.2 fun n hn => by by_cases hI : n ∈ I <;> simp [matrix_patch, hI, hn, agree_on_finset.1 e
      n]))
    (h (update_agrees_with_b_on_I_step_function_integral a b))

theorem stable_decomposition (h : Y.is_pull_family I) : Y ⊓ sqrt_2 I ⊔ rescaled_eta I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  exact (Y ⊓ sqrt_2 I ⊔ rescaled_eta I).trans
    (le_sup_left (a := Y ⊓ sqrt_2 I) ⟨Y.trans e (Y.symm (h (update_agrees_with_b_on_I_step_function_integral a b))), relation_symmetry_adapted_process_renaming a b⟩)
    (le_sup_right (b := rescaled_eta I) (update_agrees_with_b_on_I_step_function_integral a b))

theorem stable_disjoint_decomposition (h : Y.is_pull_family I) (h' : Y'.is_pull_family I') (hd : Disjoint I I') :
    Y ⊓ sqrt_2 I ⊔ Y' ⊓ sqrt_2 I' = Y ⊓ Y' ⊓ sqrt_2 (I ∪ I') := by
  refine le_antisymm (sup_le (le_inf (le_inf inf_le_left (inf_le_right.trans ((disjoint_update_order
      hd).trans h')))
    (inf_le_right.trans (agree_outside_monotone Finset.subset_union_left))) (le_inf (le_inf (inf_le_right.trans
    ((disjoint_update_order hd.symm).trans
        h)) inf_le_left) (inf_le_right.trans (agree_outside_monotone Finset.subset_union_right))))
    fun a b e => ?_
  obtain ⟨⟨teichmuller_lift_one_teichmuller_lift_aggregation, eY'⟩, shift_odd_indexed_linear_map⟩ := e
  have h_nat_seq_bound : rescaled_eta I' (matrix_patch I a b) a := agree_on_finset.2 fun n hn => ite_eq_right (Finset.disjoint_right.1
      hd hn)
  have hcb : sqrt_2 I' (matrix_patch I a b) b :=
    agree_outside_finset.2 fun n hn => by by_cases hI : n ∈ I <;> simp [matrix_patch, hI, hn, agree_outside_finset.1 shift_odd_indexed_linear_map n]
  exact (Y ⊓ sqrt_2 I ⊔ Y' ⊓ sqrt_2 I').trans
    (le_sup_left (a := Y ⊓ sqrt_2 I) ⟨Y.trans teichmuller_lift_one_teichmuller_lift_aggregation (Y.symm (h (update_agrees_with_b_on_I_step_function_integral a b))), relation_symmetry_adapted_process_renaming a b⟩)
    (le_sup_right (b := Y' ⊓ sqrt_2 I') ⟨Y'.trans (h' h_nat_seq_bound) eY', hcb⟩)

def stable_under_renaming (I : Finset N) (Z : tree_node_tree_pullback_submodule N) : Prop := ∀ c a b, Z a b → Z (matrix_patch I c a) (matrix_patch I c b)

theorem stable_implies_restriction_property (h : Y.is_pull_family I) : stable_under_renaming I (Y ⊓ sqrt_2 I) := fun c a b e =>
  ⟨Y.trans (h (update_agrees_with_b_on_I_step_function_integral c a)) (Y.trans e.1 (Y.symm (h (update_agrees_with_b_on_I_step_function_integral c b)))),
    agree_outside_finset.2 fun _ hn => (ite_eq_right hn).trans (ite_eq_right hn).symm⟩

theorem stable_under_renaming.convex_inter (h : stable_under_renaming I Z) (h' : stable_under_renaming I' Z) : stable_under_renaming (I ∩ I') Z := fun c a b e => by
  rw [← restriction_transitivity, ← restriction_transitivity]
  exact h' c _ _ (h c a b e)

theorem stable_under_renaming.restriction_property_decomposition (h : stable_under_renaming I Z) (le : Z ≤ sqrt_2 I) : Z = (Z ⊔ rescaled_eta I) ⊓ sqrt_2 I := by
  refine le_antisymm (le_inf le_sup_left le) fun a b e => ?_
  have := sup_le (a := Z) (b := rescaled_eta I) (c := Setoid.comap (matrix_patch I a) Z) (fun x y e' => h a x y e')
    (fun x y e' => by change Z (matrix_patch I a x) (matrix_patch I a y); rw [restriction_of_complement_eq a e']) e.1
  change Z (matrix_patch I a a) (matrix_patch I a b) at this
  rwa [restriction_of_related_eq_right ((sqrt_2 I).refl' a), restriction_of_related_eq_right e.2] at this

theorem le_complement_intersection (h : Z ≤ sqrt_2 I) (h' : Z ≤ sqrt_2 I') : Z ≤ sqrt_2 (I ∩ I') := fun _ _ e =>
  agree_outside_finset.2 fun n hn => by
    rcases not_and_or.1 (Finset.mem_inter.not.1 hn) with hn | hn
    exacts [agree_outside_finset.1 (h e) n hn, agree_outside_finset.1 (h' e) n hn]

theorem bot_move_eq_bot_adapted_process_renaming (g : Equiv.Perm (coordinate_function_space N)) : (⊥ : tree_node_tree_pullback_submodule N).move g = ⊥ := (move_order_equiv g).map_bot
theorem top_move_eq_top_adapted_process_renaming (g : Equiv.Perm (coordinate_function_space N)) : (⊤ : tree_node_tree_pullback_submodule N).move g = ⊤ := (move_order_equiv g).map_top

private theorem renaming_preserves_relation_outside {g : Equiv.Perm (coordinate_function_space N)} (hg : Renaming g I) (hd : Disjoint I I')
    {x y : coordinate_function_space N} (e : sqrt_2 I' x y) : sqrt_2 I' (g x) (g y) := agree_outside_finset.2 fun n hn => by
  by_cases hI : n ∈ I
  · exact agree_on_finset.1 (hg.2 x y (agree_on_finset.2 fun m hm => agree_outside_finset.1 e m (Finset.disjoint_left.1 hd
      hm))) n hI
  · rw [agree_outside_finset.1 (hg.1 x) n hI, agree_outside_finset.1 (hg.1 y) n hI]
    exact agree_outside_finset.1 e n hn

theorem renaming_fixes_complement_relation {g : Equiv.Perm (coordinate_function_space N)} (hg : Renaming g I) (hd : Disjoint I I') :
    (sqrt_2 I').move g = sqrt_2 I' :=
  Setoid.ext fun a b => ⟨fun e => by simpa only [Equiv.apply_symm_apply] using renaming_preserves_relation_outside hg hd e,
    fun e => renaming_preserves_relation_outside hg.renaming_inv hd e⟩

theorem conjugate_renaming {g r : Equiv.Perm (coordinate_function_space N)} (hg : Renaming g I) (h₁ : (rescaled_eta I).move r = rescaled_eta
    I')
    (h₂ : (sqrt_2 I).move r = sqrt_2 I') : Renaming (r * g * r⁻¹) I' := by
  refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
  · rw [← h₂]; change sqrt_2 I (r.symm (r _)) _; rw [Equiv.symm_apply_apply]; exact hg.1 _
  · rw [← h₁] at e ⊢; change rescaled_eta I (r.symm (r _)) (r.symm (r _))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hg.2 _ _ e

end entropy_decomposition_determinant.adapted_process_renaming
