module

public import Proofs.index_agreement_congruence

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.renaming_permutation_actions
open nonzero_eval_subtype
set_option linter.unusedSectionVars false
variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {I I' : Finset N} {g : Equiv.Perm (coordinate_function_space N)}

abbrev indexed_fin_family_renaming_permutation_actions (I : Finset N) : Type := (n : I) → Fin (class_with_size_at_least_two.size (n : N))

def restrict_embedding_to_smaller_subalgebra (I : Finset N) (ω : coordinate_function_space N) : indexed_fin_family_renaming_permutation_actions I := fun n => ω n

def extend_family_with_omega (I : Finset N) (ω : coordinate_function_space N) (a : indexed_fin_family_renaming_permutation_actions I) : coordinate_function_space N :=
  fun n => if h : n ∈ I then a ⟨n, h⟩ else ω n

theorem equiv_iff_same_projection {ω ω' : coordinate_function_space N} : submodule_family_from_aux I ω ω' ↔ restrict_embedding_to_smaller_subalgebra I ω = restrict_embedding_to_smaller_subalgebra I ω' := Iff.rfl

theorem proj_of_update_is_a (ω : coordinate_function_space N) (a : indexed_fin_family_renaming_permutation_actions I) : restrict_embedding_to_smaller_subalgebra I (extend_family_with_omega I ω a) = a :=
  funext fun n => by simp [restrict_embedding_to_smaller_subalgebra, extend_family_with_omega]

theorem update_related_to_omega (ω : coordinate_function_space N) (a : indexed_fin_family_renaming_permutation_actions I) : sqrt_2 I (extend_family_with_omega I ω a) ω :=
  agree_off_iff.2 fun n hn => by simp [extend_family_with_omega, hn]

theorem fin_enum_inverse (a : indexed_fin_family_renaming_permutation_actions I) : restrict_embedding_to_smaller_subalgebra I (cast_succ_2 I a) = a :=
  funext fun n => by simp [restrict_embedding_to_smaller_subalgebra, cast_succ_2]

theorem lifts_are_related (a b : indexed_fin_family_renaming_permutation_actions I) : sqrt_2 I (cast_succ_2 I a) (cast_succ_2 I b) :=
  agree_off_iff.2 fun n hn => by simp [cast_succ_2, hn]

theorem lift_proj_related_to_omega (ω : coordinate_function_space N) : submodule_family_from_aux I (cast_succ_2 I (restrict_embedding_to_smaller_subalgebra I ω)) ω :=
  equiv_iff_same_projection.2 (fin_enum_inverse _)

theorem equiv_and_related_implies_eq {ω ω' : coordinate_function_space N} (h : submodule_family_from_aux I ω ω') (h' : sqrt_2 I ω ω') : ω = ω' := by
  funext n
  by_cases hn : n ∈ I
  exacts [agrees_on_finset_iff.1 h n hn, agree_off_iff.1 h' n hn]

theorem disjoint_update_order (hd : Disjoint I I') : sqrt_2 I ≤ submodule_family_from_aux I' :=
  fun _ _ e => agrees_on_finset_iff.2 fun n hn => agree_off_iff.1 e n (Finset.disjoint_right.1 hd hn)

def renaming_atom_action (I : Finset N) (g : Equiv.Perm (coordinate_function_space N)) (a : indexed_fin_family_renaming_permutation_actions I) : indexed_fin_family_renaming_permutation_actions I :=
  restrict_embedding_to_smaller_subalgebra I (g (cast_succ_2 I a))

theorem restrict_embedding_eval_eq_val (hg : Renaming g I) (ω : coordinate_function_space N) : restrict_embedding_to_smaller_subalgebra I (g ω) = renaming_atom_action I g (restrict_embedding_to_smaller_subalgebra I ω) :=
  (hg.2 _ _ (lift_proj_related_to_omega ω)).symm

theorem renaming_atom_action_injective (hg : Renaming g I) : Function.Injective (renaming_atom_action I g) := by
  intro a b e
  have hoff : sqrt_2 I (g (cast_succ_2 I a)) (g (cast_succ_2 I b)) :=
    (sqrt_2 I).trans (hg.1 _) ((sqrt_2 I).trans (lifts_are_related a b) ((sqrt_2 I).symm (hg.1 _)))
  have := g.injective (equiv_and_related_implies_eq (equiv_iff_same_projection.2 e) hoff)
  rw [← fin_enum_inverse a, this, fin_enum_inverse]

theorem renaming_unique_from_atom_action {g' : Equiv.Perm (coordinate_function_space N)} (hg : Renaming g I) (hg' : Renaming g' I)
    (e : renaming_atom_action I g = renaming_atom_action I g') : g = g' := by
  ext1 ω
  refine equiv_and_related_implies_eq (equiv_iff_same_projection.2 ?_) ((sqrt_2 I).trans (hg.1 ω) ((sqrt_2 I).symm (hg'.1 ω)))
  rw [restrict_embedding_eval_eq_val hg, restrict_embedding_eval_eq_val hg', e]

theorem renaming_symm_is_renaming (hg : Renaming g I) : Renaming g.symm I := by
  refine ⟨fun ω => ?_, fun ω ω' e => renaming_atom_action_injective hg ?_⟩
  · simpa using (sqrt_2 I).symm (hg.1 (g.symm ω))
  · change renaming_atom_action I g (restrict_embedding_to_smaller_subalgebra I _) = renaming_atom_action I g (restrict_embedding_to_smaller_subalgebra I _)
    rw [← restrict_embedding_eval_eq_val hg, ← restrict_embedding_eval_eq_val hg, g.apply_symm_apply, g.apply_symm_apply]
    exact e

def renaming_atom_equiv (hg : Renaming g I) : Equiv.Perm (indexed_fin_family_renaming_permutation_actions I) :=
  Equiv.ofBijective (renaming_atom_action I g) (renaming_atom_action_injective hg).bijective_of_finite

theorem renaming_atom_equiv_related (hg : Renaming g I) (a : indexed_fin_family_renaming_permutation_actions I) :
    submodule_family_from_aux I (cast_succ_2 I (renaming_atom_equiv hg a)) (g (cast_succ_2 I a)) := lift_proj_related_to_omega _

theorem update_double_inverse (e : Equiv.Perm (indexed_fin_family_renaming_permutation_actions I)) (ω : coordinate_function_space N) :
    extend_family_with_omega I (extend_family_with_omega I ω (e (restrict_embedding_to_smaller_subalgebra I ω))) (e.symm (restrict_embedding_to_smaller_subalgebra I (extend_family_with_omega I ω (e (restrict_embedding_to_smaller_subalgebra I ω))))) = ω := by
  refine equiv_and_related_implies_eq (I := I) (equiv_iff_same_projection.2 ?_) ((sqrt_2 I).trans (update_related_to_omega _ _) (update_related_to_omega _ _))
  rw [proj_of_update_is_a, proj_of_update_is_a, e.symm_apply_apply]

def renaming_ordinal_equiv (I : Finset N) (e : Equiv.Perm (indexed_fin_family_renaming_permutation_actions I)) : Equiv.Perm (coordinate_function_space N) where
  toFun ω := extend_family_with_omega I ω (e (restrict_embedding_to_smaller_subalgebra I ω))
  invFun ω := extend_family_with_omega I ω (e.symm (restrict_embedding_to_smaller_subalgebra I ω))
  left_inv := update_double_inverse e
  right_inv := update_double_inverse e.symm

theorem perm_action_commutes_with_eval (e : Equiv.Perm (indexed_fin_family_renaming_permutation_actions I)) (ω : coordinate_function_space N) :
    restrict_embedding_to_smaller_subalgebra I (renaming_ordinal_equiv I e ω) = e (restrict_embedding_to_smaller_subalgebra I ω) := proj_of_update_is_a _ _

theorem perm_induces_renaming (e : Equiv.Perm (indexed_fin_family_renaming_permutation_actions I)) : Renaming (renaming_ordinal_equiv I e) I := by
  refine ⟨fun ω => update_related_to_omega _ _, fun ω ω' h => equiv_iff_same_projection.2 ?_⟩
  rw [perm_action_commutes_with_eval, perm_action_commutes_with_eval, equiv_iff_same_projection.1 h]

theorem fixes_congr_of_eq_data {Y : tree_node_tree_pullback_submodule N} (hY : Y.is_pull_family I) {a a' b b' : coordinate_function_space N} (ha : submodule_family_from_aux I a a') (hb : submodule_family_from_aux I b b') :
    Y a b ↔ Y a' b' :=
  ⟨fun e => Y.trans (Y.symm (hY ha)) (Y.trans e (hY hb)), fun e => Y.trans (hY ha) (Y.trans e (Y.symm (hY hb)))⟩

theorem move_preserves_measure (hg : Renaming g I) {Y : tree_node_tree_pullback_submodule N} (hY : Y.is_pull_family I) : transition_coefficient_transition_coefficients I (Y.move g) = transition_coefficient_transition_coefficients I Y := by
  classical
  have hg' := renaming_symm_is_renaming hg
  unfold transition_coefficient_transition_coefficients
  refine Fintype.expect_equiv (renaming_atom_equiv hg') _ _ fun a => ?_
  simp only [Finset.dens]
  congr 5
  refine Finset.card_equiv (renaming_atom_equiv hg') fun b => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (fixes_congr_of_eq_data hY (renaming_atom_equiv_related hg' a) (renaming_atom_equiv_related hg' b)).symm

theorem fiber_card_permutation_exists {X α : Type} [Fintype X] [DecidableEq α] (f f' : X → α)
    (h : ∀ a, (Finset.univ.filter fun b => f b = a).card = (Finset.univ.filter fun b => f' b = a).card) :
    ∃ e : Equiv.Perm X, ∀ b, f' (e b) = f b := by
  have fib (a : α) : {b // f b = a} ≃ {b // f' b = a} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h])
  exact ⟨Equiv.ofFiberEquiv fib, Equiv.ofFiberEquiv_map fib⟩

end entropy_decomposition_determinant.renaming_permutation_actions
