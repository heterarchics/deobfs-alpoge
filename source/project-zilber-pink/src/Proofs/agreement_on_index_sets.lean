module

public import Proofs.mass_distribution_step_fn

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant
namespace nonzero_eval_subtype
variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {I I' : Finset N}

omit [DecidableEq N] in
theorem agree_on_set_iff {ω ω' : coordinate_function_space N} : submodule_family_from_aux I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

omit [DecidableEq N] in
theorem mask_eq_zero_iff {ω ω' : coordinate_function_space N} : identity_lift_in_equivalence_class I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

omit [DecidableEq N] in
theorem subset_reverses_order (h : I ⊆ I') : submodule_family_from_aux I' ≤ submodule_family_from_aux I :=
  fun _ _ hw => agree_on_set_iff.2 fun n hn => agree_on_set_iff.1 hw n (h hn)

omit [DecidableEq N] in
theorem agree_outside_monotone (h : I ⊆ I') : identity_lift_in_equivalence_class I ≤ identity_lift_in_equivalence_class I' :=
  fun _ _ hw => mask_eq_zero_iff.2 fun n hn => mask_eq_zero_iff.1 hw n fun hI => hn (h hI)

theorem agree_outside_le_agree_on_complement : identity_lift_in_equivalence_class I ≤ submodule_family_from_aux (I' \ I) :=
  fun _ _ hw => agree_on_set_iff.2 fun n hn => mask_eq_zero_iff.1 hw n (Finset.mem_sdiff.1 hn).2

theorem agree_complement_meet_le_agree_outside : submodule_family_from_aux (I' \ I) ⊓ identity_lift_in_equivalence_class I' ≤ identity_lift_in_equivalence_class I := fun _ _ hw =>
  mask_eq_zero_iff.2 fun n hn => if hn' : n ∈ I' then agree_on_set_iff.1 hw.1 n (Finset.mem_sdiff.2 ⟨hn', hn⟩)
    else mask_eq_zero_iff.1 hw.2 n hn'

theorem agree_on_subset_monotone {x : path_x N} (hx : x.is_valid_path I) (h : I ⊆ I') : x.is_valid_path I' :=
  { hx with
    pos t ht := (subset_reverses_order h).trans (hx.pos t ht)
    neg t ht := by
      have e := hx.neg t ht
      have hoff : x t ≤ identity_lift_in_equivalence_class I := e.trans_le inf_le_right
      refine le_antisymm (le_inf le_sup_left (hoff.trans (agree_outside_monotone h)))
        ((le_inf ?_ ?_).trans_eq e.symm)
      · exact inf_le_left.trans (sup_le_sup_left (subset_reverses_order h) _)
      · exact (inf_le_inf_right _ (sup_le (hoff.trans agree_outside_le_agree_on_complement)
          (subset_reverses_order Finset.sdiff_subset))).trans agree_complement_meet_le_agree_outside }

omit [DecidableEq N] in
theorem renaming_superset {g : Equiv.Perm (coordinate_function_space N)} (hg : Renaming g I) (h : I ⊆ I') :
    Renaming g I' :=
  ⟨fun ω => agree_outside_monotone h (hg.1 ω), fun ω ω' hw => agree_on_set_iff.2 fun n hn =>
    (em (n ∈ I)).elim (fun hI => agree_on_set_iff.1 (hg.2 ω ω' (subset_reverses_order h hw)) n hI) fun hI =>
    (mask_eq_zero_iff.1 (hg.1 ω) n hI).trans ((agree_on_set_iff.1 hw n hn).trans (mask_eq_zero_iff.1 (hg.1 ω') n hI).symm)⟩

omit [DecidableEq N] in
theorem move_iff_symm {g : Equiv.Perm (coordinate_function_space N)} {Y : tree_node_tree_pullback_submodule N} {a b : coordinate_function_space N} :
    tree_node_tree_pullback_submodule.move g Y a b ↔ Y (g.symm a) (g.symm b) := Iff.rfl

omit [DecidableEq N] in
theorem move_inverse (g : Equiv.Perm (coordinate_function_space N)) (Y : tree_node_tree_pullback_submodule N) :
    tree_node_tree_pullback_submodule.move g.symm (tree_node_tree_pullback_submodule.move g Y) = Y :=
  Setoid.ext fun _ _ => by simp [move_iff_symm]

omit [DecidableEq N] in
theorem move_monotone_index_renaming_agreement_3 (g : Equiv.Perm (coordinate_function_space N)) : Monotone (tree_node_tree_pullback_submodule.move g) :=
  fun _ _ h _ _ hab => h hab

def move_order_equiv (g : Equiv.Perm (coordinate_function_space N)) : tree_node_tree_pullback_submodule N ≃o tree_node_tree_pullback_submodule N :=
  Equiv.toOrderIso ⟨tree_node_tree_pullback_submodule.move g, tree_node_tree_pullback_submodule.move g.symm, move_inverse g, move_inverse g.symm⟩
    (move_monotone_index_renaming_agreement_3 g) (move_monotone_index_renaming_agreement_3 g.symm)

omit [DecidableEq N] in
theorem renaming_fixes_agree_on {g : Equiv.Perm (coordinate_function_space N)} (hg : Renaming g I) (hg' : Renaming g.symm I) :
    move_order_equiv g (submodule_family_from_aux I) = submodule_family_from_aux I :=
  Setoid.ext fun a b => ⟨fun h => by simpa using hg.2 (g.symm a) (g.symm b) h, hg'.2 a b⟩

omit [DecidableEq N] in
theorem renaming_fixes_agree_outside_index_renaming_agreement {g : Equiv.Perm (coordinate_function_space N)} (hg' : Renaming g.symm I) :
    move_order_equiv g (identity_lift_in_equivalence_class I) = identity_lift_in_equivalence_class I :=
  Setoid.ext fun a b => ⟨fun h => Eq.trans (hg'.1 a).symm (Eq.trans h (hg'.1 b)),
    fun h => Eq.trans (hg'.1 a) (Eq.trans h (hg'.1 b).symm)⟩

omit [DecidableEq N] in
theorem move_preserves_monotone_property {x : path_x N} (hx : x.is_valid_path I) {g : Equiv.Perm (coordinate_function_space N)} (hg : Renaming g I)
    (hg' : Renaming g.symm I) : (x.move g).is_valid_path I where
  mono := (move_monotone_index_renaming_agreement_3 g).comp hx.mono
  finite := (hx.finite.image _).subset (Set.range_comp (tree_node_tree_pullback_submodule.move g) x).le
  left t := (hx.left t).imp fun _ ⟨hε, h⟩ => ⟨hε, fun s hs => congrArg (tree_node_tree_pullback_submodule.move g) (h s hs)⟩
  low := hx.low.imp fun _ ht => (congrArg (move_order_equiv g) ht).trans (move_order_equiv g).map_bot
  high := hx.high.imp fun _ ht => (congrArg (move_order_equiv g) ht).trans (move_order_equiv g).map_top
  pos t ht := (renaming_fixes_agree_on hg hg').symm.le.trans ((move_order_equiv g).monotone (hx.pos t ht))
  neg t ht := by
    have e := congrArg (move_order_equiv g) (hx.neg t ht)
    simp only [path_x.mv_coeff_divisibility, OrderIso.map_inf, OrderIso.map_sup, renaming_fixes_agree_on hg hg',
      renaming_fixes_agree_outside_index_renaming_agreement hg'] at e
    exact e

theorem move_preserves_index_renaming_agreement {x : path_x N} (hx : x.exact_normal_structure) {g : Equiv.Perm (coordinate_function_space N)} (hg : is_renaming_perm g)
    (hg' : is_renaming_perm g.symm) : (x.move g).exact_normal_structure := by
  obtain ⟨I, hI⟩ := hx
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hg
  obtain ⟨K, hK⟩ := hg'
  refine ⟨I ∪ J ∪ K, move_preserves_monotone_property (agree_on_subset_monotone hI ?_) (renaming_superset left_kernel_of_one_minus_eps ?_) (renaming_superset hK ?_)⟩ <;>
    intro n hn <;> simp [hn]

omit [DecidableEq N] in
theorem empty_eq_top_index_renaming_agreement_3 : submodule_family_from_aux (∅ : Finset N) = ⊤ :=
  eq_top_iff.2 fun _ _ _ => agree_on_set_iff.2 fun n hn => by simp at hn

omit [DecidableEq N] in
theorem empty_eq_bot_index_renaming_agreement_3 : identity_lift_in_equivalence_class (∅ : Finset N) = ⊥ :=
  eq_bot_iff.2 fun _ _ h => funext fun n => mask_eq_zero_iff.1 h n (by simp)

omit [DecidableEq N] in
theorem step_function_index_renaming_agreement (t : ℝ) : (path_x.integrable_zero_2 : path_x N) t = if t ≤ 0 then ⊥ else ⊤ := by
  simp [path_x.integrable_zero_2, path_x.F]

omit [DecidableEq N] in
theorem monotone_on_empty : (path_x.integrable_zero_2 : path_x N).is_valid_path ∅ where
  mono s t hst := by
    rw [step_function_index_renaming_agreement, step_function_index_renaming_agreement]
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | (exfalso; linarith)
  finite := (Set.toFinite ({⊥, ⊤} : Set (tree_node_tree_pullback_submodule N))).subset
    (Set.range_subset_iff.2 fun t => by rw [step_function_index_renaming_agreement]; split_ifs <;> simp)
  left t := by
    by_cases ht : t ≤ 0
    · exact ⟨1, one_pos, fun s hs => by simp [step_function_index_renaming_agreement, hs.2.trans ht, ht]⟩
    · exact ⟨t, not_le.1 ht, fun s hs => by simp [step_function_index_renaming_agreement, ht, show ¬s ≤ 0 by linarith [hs.1]]⟩
  low := ⟨0, by simp [step_function_index_renaming_agreement]⟩
  high := ⟨1, by simp [step_function_index_renaming_agreement]⟩
  pos t ht := by simp [tree_node_tree_pullback_submodule.is_pull_family, step_function_index_renaming_agreement, not_le.2 ht]
  neg t ht := by simp [path_x.mv_coeff_divisibility, step_function_index_renaming_agreement, ht, empty_eq_bot_index_renaming_agreement_3]

end nonzero_eval_subtype
end entropy_decomposition_determinant
