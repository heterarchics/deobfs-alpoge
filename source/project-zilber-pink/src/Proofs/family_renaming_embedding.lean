module
public import Proofs.agreement_on_index_sets

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.renaming_permutation_actions
open nonzero_eval_subtype
set_option linter.unusedSectionVars false
variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {I I' : Finset N} {g : Equiv.Perm (coordinate_function_space N)}

abbrev indexed_fin_family_renaming_permutation_actions (I : Finset N) : Type := (n : I) → Fin (class_with_size_at_least_two.size (n : N))

def injective_reindex (I : Finset N) (ω : coordinate_function_space N) : indexed_fin_family_renaming_permutation_actions I := fun n => ω n

def extend_family_with_omega (I : Finset N) (ω : coordinate_function_space N) (a : indexed_fin_family_renaming_permutation_actions I) : coordinate_function_space N :=
  fun n => if h : n ∈ I then a ⟨n, h⟩ else ω n

theorem equiv_iff_same_projection {ω ω' : coordinate_function_space N} : submodule_family_from_aux I ω ω' ↔ injective_reindex I ω = injective_reindex I ω' := Iff.rfl

theorem rename_extract (ω : coordinate_function_space N) (a : indexed_fin_family_renaming_permutation_actions I) : injective_reindex I (extend_family_with_omega I ω a) = a :=
  funext fun n => dite_eq_left n.2

theorem rename_witness (ω : coordinate_function_space N) (a : indexed_fin_family_renaming_permutation_actions I) : identity_lift_in_equivalence_class I (extend_family_with_omega I ω a) ω :=
  mask_eq_zero_iff.2 fun _ hn => dite_eq_right hn

theorem embed_extract (a : indexed_fin_family_renaming_permutation_actions I) : injective_reindex I (extend_2 I a) = a :=
  funext fun n => dite_eq_left n.2

theorem embed_witness (a b : indexed_fin_family_renaming_permutation_actions I) : identity_lift_in_equivalence_class I (extend_2 I a) (extend_2 I b) :=
  mask_eq_zero_iff.2 fun _ hn => by simp [extend_2, hn]

theorem embed_extract_roundtrip (ω : coordinate_function_space N) : submodule_family_from_aux I (extend_2 I (injective_reindex I ω)) ω :=
  agree_on_set_iff.2 fun _ hn => dite_eq_left hn

theorem rename_unique {ω ω' : coordinate_function_space N} (h : submodule_family_from_aux I ω ω') (h' : identity_lift_in_equivalence_class I ω ω') : ω = ω' :=
  funext fun n => if hn : n ∈ I then agree_on_set_iff.1 h n hn else mask_eq_zero_iff.1 h' n hn

theorem disjoint_update_order (hd : Disjoint I I') : identity_lift_in_equivalence_class I ≤ submodule_family_from_aux I' :=
  fun _ _ e => agree_on_set_iff.2 fun n hn => mask_eq_zero_iff.1 e n (Finset.disjoint_right.1 hd hn)

def ultrapower_sub_apply (I : Finset N) (g : Equiv.Perm (coordinate_function_space N)) (a : indexed_fin_family_renaming_permutation_actions I) : indexed_fin_family_renaming_permutation_actions I :=
  injective_reindex I (g (extend_2 I a))

theorem rename_commutes_with_extract (hg : Renaming g I) (ω : coordinate_function_space N) : injective_reindex I (g ω) = ultrapower_sub_apply I g (injective_reindex I ω) :=
  equiv_iff_same_projection.1 (hg.2 _ _ ((submodule_family_from_aux I).symm (embed_extract_roundtrip ω)))

theorem rename_map_injective (hg : Renaming g I) : Function.Injective (ultrapower_sub_apply I g) := by
  intro a b e
  have hoff : identity_lift_in_equivalence_class I (g (extend_2 I a)) (g (extend_2 I b)) :=
    (identity_lift_in_equivalence_class I).trans (hg.1 _) ((identity_lift_in_equivalence_class I).trans (embed_witness a b) ((identity_lift_in_equivalence_class I).symm (hg.1 _)))
  have := g.injective (rename_unique (equiv_iff_same_projection.2 e) hoff)
  rw [← embed_extract a, ← embed_extract b, this]

theorem rename_map_determines_renaming {g' : Equiv.Perm (coordinate_function_space N)} (hg : Renaming g I) (hg' : Renaming g' I)
    (e : ultrapower_sub_apply I g = ultrapower_sub_apply I g') : g = g' :=
  Equiv.ext fun ω => rename_unique
    (equiv_iff_same_projection.2 (by rw [rename_commutes_with_extract hg, rename_commutes_with_extract hg', e]))
    ((identity_lift_in_equivalence_class I).trans (hg.1 ω) ((identity_lift_in_equivalence_class I).symm (hg'.1 ω)))

theorem rename_symm_is_renaming (hg : Renaming g I) : Renaming g.symm I := by
  refine ⟨fun ω => (identity_lift_in_equivalence_class I).symm (by simpa using hg.1 (g.symm ω)), fun ω ω' e => ?_⟩
  refine equiv_iff_same_projection.2 (rename_map_injective hg ?_)
  rw [← rename_commutes_with_extract hg, ← rename_commutes_with_extract hg, g.apply_symm_apply, g.apply_symm_apply]
  exact equiv_iff_same_projection.1 e

def renaming_atom_equiv (hg : Renaming g I) : Equiv.Perm (indexed_fin_family_renaming_permutation_actions I) :=
  Equiv.ofBijective (ultrapower_sub_apply I g) (rename_map_injective hg).bijective_of_finite

theorem rename_embed_compat (hg : Renaming g I) (a : indexed_fin_family_renaming_permutation_actions I) :
    submodule_family_from_aux I (extend_2 I (renaming_atom_equiv hg a)) (g (extend_2 I a)) :=
  equiv_iff_same_projection.2 (embed_extract _)

theorem perm_rename_roundtrip (e : Equiv.Perm (indexed_fin_family_renaming_permutation_actions I)) (ω : coordinate_function_space N) :
    extend_family_with_omega I (extend_family_with_omega I ω (e (injective_reindex I ω))) (e.symm (injective_reindex I (extend_family_with_omega I ω (e (injective_reindex I ω))))) = ω := by
  rw [rename_extract, Equiv.symm_apply_apply]
  funext n
  simp only [extend_family_with_omega, injective_reindex]
  split_ifs <;> rfl

def renaming_ordinal_equiv (I : Finset N) (e : Equiv.Perm (indexed_fin_family_renaming_permutation_actions I)) : Equiv.Perm (coordinate_function_space N) where
  toFun ω := extend_family_with_omega I ω (e (injective_reindex I ω))
  invFun ω := extend_family_with_omega I ω (e.symm (injective_reindex I ω))
  left_inv := perm_rename_roundtrip e
  right_inv := perm_rename_roundtrip e.symm

theorem perm_rename_extract (e : Equiv.Perm (indexed_fin_family_renaming_permutation_actions I)) (ω : coordinate_function_space N) :
    injective_reindex I (renaming_ordinal_equiv I e ω) = e (injective_reindex I ω) :=
  rename_extract ω _

theorem perm_induced_renaming (e : Equiv.Perm (indexed_fin_family_renaming_permutation_actions I)) : Renaming (renaming_ordinal_equiv I e) I :=
  ⟨fun ω => rename_witness ω _, fun ω ω' h => equiv_iff_same_projection.2 (by
    rw [perm_rename_extract, perm_rename_extract, equiv_iff_same_projection.1 h])⟩

theorem boundary_relation_iff {Y : tree_node_tree_pullback_submodule N} (hY : Y.is_pull_family I) {a a' b b' : coordinate_function_space N} (ha : submodule_family_from_aux I a a') (hb : submodule_family_from_aux I b b') :
    Y a b ↔ Y a' b' :=
  ⟨fun h => Y.trans (Y.symm (hY ha)) (Y.trans h (hY hb)),
    fun h => Y.trans (hY ha) (Y.trans h (Y.symm (hY hb)))⟩

theorem renaming_preserves_measure (hg : Renaming g I) {Y : tree_node_tree_pullback_submodule N} (hY : Y.is_pull_family I) : matrix_eq_entrywise I (Y.move g) = matrix_eq_entrywise I Y := by
  set σ := renaming_atom_equiv (rename_symm_is_renaming hg)
  have key : ∀ a b, Y.move g (extend_2 I a) (extend_2 I b) ↔ Y (extend_2 I (σ a)) (extend_2 I (σ b)) :=
    fun a b => boundary_relation_iff hY ((submodule_family_from_aux I).symm (rename_embed_compat _ a))
      ((submodule_family_from_aux I).symm (rename_embed_compat _ b))
  refine Fintype.expect_equiv σ _ _ fun a => ?_
  simp only [Finset.dens]
  congr 4
  refine congrArg (Nat.cast (R := ℚ≥0)) (Finset.card_equiv σ fun b => ?_)
  simpa using key a b

theorem fiber_card_permutation_existence {X α : Type} [Fintype X] [DecidableEq α] (f f' : X → α)
    (h : ∀ a, (Finset.univ.filter fun b => f b = a).card = (Finset.univ.filter fun b => f' b = a).card) :
    ∃ e : Equiv.Perm X, ∀ b, f' (e b) = f b := by
  have E : ∀ a, {b // f b = a} ≃ {b // f' b = a} := fun a =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact h a)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv f')), fun b => ?_⟩
  exact (E (f b) ⟨b, rfl⟩).2

end entropy_decomposition_determinant.renaming_permutation_actions
