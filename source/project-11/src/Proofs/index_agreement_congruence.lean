module

public import Proofs.mass_distribution_step_fn

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant
namespace nonzero_eval_subtype
variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {I I' : Finset N}

omit [DecidableEq N] in
theorem agrees_on_finset_iff {ω ω' : coordinate_function_space N} : setoid_ker_on_subset I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

omit [DecidableEq N] in
theorem agree_off_iff {ω ω' : coordinate_function_space N} : sqrt_2 I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

omit [DecidableEq N] in
theorem support_antitone_subset (h : I ⊆ I') : setoid_ker_on_subset I' ≤ setoid_ker_on_subset I :=
  fun _ _ e => agrees_on_finset_iff.2 fun n hn => agrees_on_finset_iff.1 e n (h hn)

omit [DecidableEq N] in
theorem agree_off_monotone (h : I ⊆ I') : sqrt_2 I ≤ sqrt_2 I' :=
  fun _ _ e => agree_off_iff.2 fun n hn => agree_off_iff.1 e n fun hn' => hn (h hn')

theorem agree_off_I_le_agree_on_complement : sqrt_2 I ≤ setoid_ker_on_subset (I' \ I) :=
  fun _ _ e => agrees_on_finset_iff.2 fun n hn => agree_off_iff.1 e n (Finset.mem_sdiff.1 hn).2

theorem meet_agree_on_complement_le_agree_off : setoid_ker_on_subset (I' \ I) ⊓ sqrt_2 I' ≤ sqrt_2 I := by
  intro ω ω' e
  refine agree_off_iff.2 fun n hn => ?_
  by_cases hn' : n ∈ I'
  · exact agrees_on_finset_iff.1 e.1 n (Finset.mem_sdiff.2 ⟨hn', hn⟩)
  · exact agree_off_iff.1 e.2 n hn'

theorem congruence_mono_index_renaming_agreement {x : path_x N} (hx : x.is_valid_path I) (h : I ⊆ I') : x.is_valid_path I' where
  mono := hx.mono
  finite := hx.finite
  left := hx.left
  low := hx.low
  high := hx.high
  pos t ht := (support_antitone_subset h).trans (hx.pos t ht)
  neg t ht := by
    have hoff : x t ≤ sqrt_2 I := (hx.neg t ht).le.trans inf_le_right
    refine le_antisymm (le_inf le_sup_left (hoff.trans (agree_off_monotone h))) ?_
    have h₁ : x.complexity_eval I' t ≤ x.complexity_eval I t := sup_le_sup_left (support_antitone_subset h) _
    have h₂ : x.complexity_eval I' t ≤ setoid_ker_on_subset (I' \ I) :=
      sup_le (hoff.trans agree_off_I_le_agree_on_complement) (support_antitone_subset Finset.sdiff_subset)
    refine le_trans ?_ (hx.neg t ht).ge
    exact le_inf (inf_le_left.trans h₁) ((inf_le_inf_right _ h₂).trans meet_agree_on_complement_le_agree_off)

omit [DecidableEq N] in
theorem renaming_subset_extension {g : Equiv.Perm (coordinate_function_space N)} (hg : Renaming g I) (h : I ⊆ I') : Renaming g I' := by
  refine ⟨fun ω => agree_off_monotone h (hg.1 ω), fun ω ω' e => agrees_on_finset_iff.2 fun n hn => ?_⟩
  by_cases hn' : n ∈ I
  · exact agrees_on_finset_iff.1 (hg.2 ω ω' (support_antitone_subset h e)) n hn'
  · rw [agree_off_iff.1 (hg.1 ω) n hn', agree_off_iff.1 (hg.1 ω') n hn', agrees_on_finset_iff.1 e n hn]

omit [DecidableEq N] in
theorem move_iff_symm {g : Equiv.Perm (coordinate_function_space N)} {Y : tree_node_tree_pullback_submodule N} {a b : coordinate_function_space N} :
    tree_node_tree_pullback_submodule.move g Y a b ↔ Y (g.symm a) (g.symm b) := Iff.rfl

omit [DecidableEq N] in
theorem move_inverse_cancel (g : Equiv.Perm (coordinate_function_space N)) (Y : tree_node_tree_pullback_submodule N) : tree_node_tree_pullback_submodule.move g.symm (tree_node_tree_pullback_submodule.move g Y) = Y := by
  ext a b
  rw [move_iff_symm, move_iff_symm, Equiv.symm_symm, g.symm_apply_apply, g.symm_apply_apply]

omit [DecidableEq N] in
theorem move_monotone_index_renaming_agreement_2 (g : Equiv.Perm (coordinate_function_space N)) : Monotone (tree_node_tree_pullback_submodule.move g) := fun _ _ h _ _ e => h e

def move_order_equiv (g : Equiv.Perm (coordinate_function_space N)) : tree_node_tree_pullback_submodule N ≃o tree_node_tree_pullback_submodule N :=
  Equiv.toOrderIso ⟨tree_node_tree_pullback_submodule.move g, tree_node_tree_pullback_submodule.move g.symm, move_inverse_cancel g, move_inverse_cancel g.symm⟩
    (move_monotone_index_renaming_agreement_2 g) (move_monotone_index_renaming_agreement_2 g.symm)

omit [DecidableEq N] in
theorem move_fixes_agree_on {g : Equiv.Perm (coordinate_function_space N)} (hg : Renaming g I) (hg' : Renaming g.symm I) :
    move_order_equiv g (setoid_ker_on_subset I) = setoid_ker_on_subset I := by
  ext a b
  exact ⟨fun e => by simpa using hg.2 _ _ e, fun e => hg'.2 a b e⟩

omit [DecidableEq N] in
theorem rename_eval_eq_self {g : Equiv.Perm (coordinate_function_space N)} (hg' : Renaming g.symm I) : move_order_equiv g (sqrt_2 I) = sqrt_2 I := by
  ext a b
  exact ⟨fun e => (sqrt_2 I).trans ((sqrt_2 I).symm (hg'.1 a)) ((sqrt_2 I).trans e (hg'.1 b)),
    fun e => (sqrt_2 I).trans (hg'.1 a) ((sqrt_2 I).trans e ((sqrt_2 I).symm (hg'.1 b)))⟩

omit [DecidableEq N] in
theorem move_preserves_mono {x : path_x N} (hx : x.is_valid_path I) {g : Equiv.Perm (coordinate_function_space N)} (hg : Renaming g I)
    (hg' : Renaming g.symm I) : (x.move g).is_valid_path I where
  mono := (move_order_equiv g).monotone.comp hx.mono
  finite := by
    have := hx.finite.image (move_order_equiv g)
    rwa [← Set.range_comp] at this
  left t := by
    obtain ⟨ε, hε, h⟩ := hx.left t
    exact ⟨ε, hε, fun s hs => congrArg (tree_node_tree_pullback_submodule.move g) (h s hs)⟩
  low := hx.low.imp fun _ h => (congrArg (move_order_equiv g) h).trans (move_order_equiv g).map_bot
  high := hx.high.imp fun _ h => (congrArg (move_order_equiv g) h).trans (move_order_equiv g).map_top
  pos t ht := (move_fixes_agree_on hg hg').ge.trans ((move_order_equiv g).monotone (hx.pos t ht))
  neg t ht := by
    have := congrArg (move_order_equiv g) (hx.neg t ht)
    rwa [path_x.complexity_eval, map_inf, map_sup, move_fixes_agree_on hg hg', rename_eval_eq_self hg'] at this

theorem move_preserves_property_index_renaming_agreement {x : path_x N} (hx : x.is_admissible_path_admissible_path_inner_product) {g : Equiv.Perm (coordinate_function_space N)} (hg : is_renaming_perm g)
    (hg' : is_renaming_perm g.symm) : (x.move g).is_admissible_path_admissible_path_inner_product := by
  obtain ⟨I, hx⟩ := hx
  obtain ⟨J, hg⟩ := hg
  obtain ⟨J', hg'⟩ := hg'
  refine ⟨I ∪ J ∪ J', move_preserves_mono (congruence_mono_index_renaming_agreement hx ?_) (renaming_subset_extension hg ?_) (renaming_subset_extension hg' ?_)⟩ <;>
    intro n hn <;> simp [hn]

omit [DecidableEq N] in
theorem empty_eq_top_index_renaming_agreement_2 : setoid_ker_on_subset (∅ : Finset N) = ⊤ := top_le_iff.1 fun _ _ _ => agrees_on_finset_iff.2 (by simp)

omit [DecidableEq N] in
theorem empty_eq_bot_index_renaming_agreement_2 : sqrt_2 (∅ : Finset N) = ⊥ := le_bot_iff.1 fun _ _ e => funext fun n => agree_off_iff.1 e n (by simp)

omit [DecidableEq N] in
theorem step_function_index_renaming_agreement (t : ℝ) : (path_x.zero_2 : path_x N) t = if t ≤ 0 then ⊥ else ⊤ := by
  simp [path_x.zero_2, path_x.F]

omit [DecidableEq N] in
theorem is_mono : (path_x.zero_2 : path_x N).is_valid_path ∅ where
  mono s t h := by
    rw [step_function_index_renaming_agreement, step_function_index_renaming_agreement]
    split_ifs with hs ht ht
    exacts [le_rfl, bot_le, absurd (h.trans ht) hs, le_rfl]
  finite := (Set.toFinite {⊥, ⊤}).subset (by rintro _ ⟨t, rfl⟩; rw [step_function_index_renaming_agreement]; split_ifs <;> simp)
  left t := by
    rcases le_or_gt t 0 with ht | ht
    · exact ⟨1, one_pos, fun s hs => by rw [step_function_index_renaming_agreement, step_function_index_renaming_agreement, ite_eq_left ht, ite_eq_left (hs.2.trans ht)]⟩
    · exact ⟨t, ht, fun s hs => by
        rw [step_function_index_renaming_agreement, step_function_index_renaming_agreement, ite_eq_right ht.not_ge, ite_eq_right (by simpa using hs.1)]⟩
  low := ⟨0, by simp [step_function_index_renaming_agreement]⟩
  high := ⟨1, by simp [step_function_index_renaming_agreement]⟩
  pos t ht := by rw [tree_node_tree_pullback_submodule.is_pull_family, step_function_index_renaming_agreement, ite_eq_right ht.not_ge]; exact le_top
  neg t ht := by rw [empty_eq_bot_index_renaming_agreement_2, step_function_index_renaming_agreement, ite_eq_left ht, inf_bot_eq]

end nonzero_eval_subtype
end entropy_decomposition_determinant
