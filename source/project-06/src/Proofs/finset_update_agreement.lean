module

public import Proofs.renaming_subgroup
public import Proofs.index_agreement_congruence

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.adapted_process_renaming
open nonzero_eval_subtype
set_option linter.unusedSectionVars false
variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {I I' : Finset N} {Y Y' Z : tree_node_tree_pullback_submodule N}

def matrix_patch (I : Finset N) (a b : coordinate_function_space N) : coordinate_function_space N := fun n => if n ∈ I then b n else a n

theorem piecewise_update_eq_b_on_I (a b : coordinate_function_space N) : submodule_family_from_aux I (matrix_patch I a b) b := agrees_on_finset_iff.2 fun _ hn => ite_eq_left hn
theorem piecewise_update_eq_a_off_I (a b : coordinate_function_space N) : sqrt_2 I a (matrix_patch I a b) := agree_off_iff.2 fun _ hn => (ite_eq_right hn).symm

theorem update_eq_b_when_a_eq_b_on_I {a b : coordinate_function_space N} (h : sqrt_2 I a b) : matrix_patch I a b = b := by
  funext n
  by_cases hn : n ∈ I
  exacts [ite_eq_left hn, (ite_eq_right hn).trans (agree_off_iff.1 h n hn)]

theorem update_congruent_on_I (c : coordinate_function_space N) {a b : coordinate_function_space N} (h : submodule_family_from_aux I a b) : matrix_patch I c a = matrix_patch I c b := by
  funext n
  by_cases hn : n ∈ I
  · simp only [matrix_patch, hn, ite_true, agrees_on_finset_iff.1 h n hn]
  · simp only [matrix_patch, hn, ite_false]

theorem update_composition (c a : coordinate_function_space N) : matrix_patch I' c (matrix_patch I c a) = matrix_patch (I ∩ I') c a := by
  funext n
  by_cases hn : n ∈ I <;> by_cases hn' : n ∈ I' <;> simp [matrix_patch, hn, hn']

theorem disjoint_update_order (hd : Disjoint I I') : sqrt_2 I ≤ submodule_family_from_aux I' :=
  fun _ _ e => agrees_on_finset_iff.2 fun n hn => agree_off_iff.1 e n (Finset.disjoint_right.1 hd hn)

theorem agreement_relations_complementary : submodule_family_from_aux I ⊓ sqrt_2 I = ⊥ := by
  refine le_bot_iff.1 fun a b e => funext fun n => ?_
  by_cases hn : n ∈ I
  exacts [agrees_on_finset_iff.1 e.1 n hn, agree_off_iff.1 e.2 n hn]

theorem sub_agreement_disjoint_complement (h : Y ≤ submodule_family_from_aux I) : Y ⊓ sqrt_2 I = ⊥ :=
  le_bot_iff.1 ((inf_le_inf_right _ h).trans agreement_relations_complementary.le)

theorem supported_on_superset (h : Y.is_pull_family I) (le : I ⊆ I') : Y.is_pull_family I' := (support_antitone_subset le).trans h

theorem rename_inf_union (h : Y.is_pull_family I) (h' : Y'.is_pull_family I') : (Y ⊓ Y').is_pull_family (I ∪ I') :=
  le_inf (supported_on_superset h Finset.subset_union_left) (supported_on_superset h' Finset.subset_union_right)

theorem rename_inter (h : Y.is_pull_family I) (h' : Y.is_pull_family I') : Y.is_pull_family (I ∩ I') := fun a b e =>
  Y.trans (h' (agrees_on_finset_iff.2 fun n hn => by
    by_cases hI : n ∈ I
    · rw [matrix_patch, ite_eq_left hI, agrees_on_finset_iff.1 e n (Finset.mem_inter.2 ⟨hI, hn⟩)]
    · rw [matrix_patch, ite_eq_right hI])) (h (piecewise_update_eq_b_on_I a b))

theorem rename_decomp_eq (h : Y.is_pull_family I) : Y ⊓ sqrt_2 I ⊔ submodule_family_from_aux I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  have h₁ : (Y ⊓ sqrt_2 I) a (matrix_patch I a b) := ⟨Y.trans e (Y.symm (h (piecewise_update_eq_b_on_I a b))), piecewise_update_eq_a_off_I a b⟩
  exact (Y ⊓ sqrt_2 I ⊔ submodule_family_from_aux I).trans (le_sup_left (a := Y ⊓ sqrt_2 I) h₁) (le_sup_right (b := submodule_family_from_aux I) (piecewise_update_eq_b_on_I a b))

theorem rename_disjoint_decomp (h : Y.is_pull_family I) (h' : Y'.is_pull_family I') (hd : Disjoint I I') :
    Y ⊓ sqrt_2 I ⊔ Y' ⊓ sqrt_2 I' = Y ⊓ Y' ⊓ sqrt_2 (I ∪ I') := by
  refine le_antisymm (sup_le (le_inf (le_inf inf_le_left ?_) ?_) (le_inf (le_inf ?_ inf_le_left) ?_))
    fun a b e => ?_
  · exact inf_le_right.trans ((disjoint_update_order hd).trans h')
  · exact inf_le_right.trans (agree_off_monotone Finset.subset_union_left)
  · exact inf_le_right.trans ((disjoint_update_order hd.symm).trans h)
  · exact inf_le_right.trans (agree_off_monotone Finset.subset_union_right)
  have h₁ : (Y ⊓ sqrt_2 I) a (matrix_patch I a b) := ⟨Y.trans e.1.1 (Y.symm (h (piecewise_update_eq_b_on_I a b))), piecewise_update_eq_a_off_I a b⟩
  have h₂ : (Y' ⊓ sqrt_2 I') (matrix_patch I a b) b := by
    refine ⟨Y'.trans (Y'.symm (h' (disjoint_update_order hd (piecewise_update_eq_a_off_I a b)))) e.1.2, agree_off_iff.2 fun n hn => ?_⟩
    by_cases hI : n ∈ I
    · exact ite_eq_left hI
    · exact (ite_eq_right hI).trans (agree_off_iff.1 e.2 n (by simp [hI, hn]))
  exact Setoid.trans' _ (le_sup_left (b := Y' ⊓ sqrt_2 I') h₁) (le_sup_right (a := Y ⊓ sqrt_2 I) h₂)

def stable_under_renaming (I : Finset N) (Z : tree_node_tree_pullback_submodule N) : Prop := ∀ c a b, Z a b → Z (matrix_patch I c a) (matrix_patch I c b)

theorem rename_implies_stable (h : Y.is_pull_family I) : stable_under_renaming I (Y ⊓ sqrt_2 I) := fun c a b e =>
  ⟨Y.trans (h (piecewise_update_eq_b_on_I c a)) (Y.trans e.1 (Y.symm (h (piecewise_update_eq_b_on_I c b)))),
    (sqrt_2 I).trans ((sqrt_2 I).symm (piecewise_update_eq_a_off_I c a)) (piecewise_update_eq_a_off_I c b)⟩

theorem stable_under_renaming.stab_inter (h : stable_under_renaming I Z) (h' : stable_under_renaming I' Z) : stable_under_renaming (I ∩ I') Z := fun c a b e => by
  simpa only [update_composition] using h' c _ _ (h c a b e)

theorem stable_under_renaming.stable_renaming_decomp (h : stable_under_renaming I Z) (le : Z ≤ sqrt_2 I) : Z = (Z ⊔ submodule_family_from_aux I) ⊓ sqrt_2 I := by
  refine le_antisymm (le_inf le_sup_left le) fun a b e => ?_
  have hle : Z ⊔ submodule_family_from_aux I ≤ Setoid.comap (matrix_patch I a) Z :=
    sup_le (h a) fun u v huv => by
      change Z (matrix_patch I a u) (matrix_patch I a v)
      rw [update_congruent_on_I a huv]
  have := hle e.1
  change Z (matrix_patch I a a) (matrix_patch I a b) at this
  rwa [update_eq_b_when_a_eq_b_on_I ((sqrt_2 I).refl' a), update_eq_b_when_a_eq_b_on_I e.2] at this

theorem le_rename_inter (h : Z ≤ sqrt_2 I) (h' : Z ≤ sqrt_2 I') : Z ≤ sqrt_2 (I ∩ I') := fun a b e =>
  agree_off_iff.2 fun n hn => by
    by_cases hI : n ∈ I
    exacts [agree_off_iff.1 (h' e) n fun hI' => hn (Finset.mem_inter.2 ⟨hI, hI'⟩), agree_off_iff.1 (h e) n hI]

theorem bot_move_eq_bot_adapted_process_renaming (g : Equiv.Perm (coordinate_function_space N)) : (⊥ : tree_node_tree_pullback_submodule N).move g = ⊥ := (move_order_equiv g).map_bot
theorem top_move_eq_top_adapted_process_renaming (g : Equiv.Perm (coordinate_function_space N)) : (⊤ : tree_node_tree_pullback_submodule N).move g = ⊤ := (move_order_equiv g).map_top

theorem rename_move_disjoint_invariant {g : Equiv.Perm (coordinate_function_space N)} (hg : Renaming g I) (hd : Disjoint I I') :
    (sqrt_2 I').move g = sqrt_2 I' := by
  have split : sqrt_2 I' = submodule_family_from_aux I ⊓ sqrt_2 (I ∪ I') := by
    refine le_antisymm (le_inf (disjoint_update_order hd.symm) (agree_off_monotone Finset.subset_union_right)) fun a b e => ?_
    refine agree_off_iff.2 fun n hn => ?_
    by_cases hI : n ∈ I
    exacts [agrees_on_finset_iff.1 e.1 n hI, agree_off_iff.1 e.2 n (by simp [hI, hn])]
  rw [split, tree_node_tree_pullback_submodule.move_inf_distributes_entropy_decomposition_determinant_2, hg.perm_moves_index_set.1, (hg.mono Finset.subset_union_left).perm_moves_index_set.2]

theorem rename_conjugate {g r : Equiv.Perm (coordinate_function_space N)} (hg : Renaming g I) (h₁ : (submodule_family_from_aux I).move r = submodule_family_from_aux I')
    (h₂ : (sqrt_2 I).move r = sqrt_2 I') : Renaming (r * g * r⁻¹) I' := by
  rw [Renaming, ← h₁, ← h₂]
  refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
  · simpa [move_iff_symm, Equiv.Perm.inv_def] using hg.1 (r.symm ω)
  · simpa [move_iff_symm, Equiv.Perm.inv_def] using hg.2 _ _ (move_iff_symm.1 e)

end entropy_decomposition_determinant.adapted_process_renaming
