module

public import Proofs.entropy_decomposition
public import Proofs.index_agreement_congruence

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.step_function_integral
open nonzero_eval_subtype path_2
set_option linter.unusedSectionVars false
variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {I I' D : Finset N} {x x' : path_2 N} {Y Y' Z : tree_node_tree_pullback_submodule N}

private def matrix_patch (I : Finset N) (a b : coordinate_function_space N) : coordinate_function_space N := fun n => if n ∈ I then b n else a n

private theorem piecewise_update_eq_b_on_I (a b : coordinate_function_space N) : submodule_family_from_aux I (matrix_patch I a b) b := agrees_on_finset_iff.2 fun _ hn => ite_eq_left hn
private theorem piecewise_update_eq_a_off_I (a b : coordinate_function_space N) : sqrt_2 I a (matrix_patch I a b) := agree_off_iff.2 fun _ hn => (ite_eq_right hn).symm

theorem disjoint_update_order (hd : Disjoint I D) : sqrt_2 I ≤ submodule_family_from_aux D :=
  fun _ _ e => agrees_on_finset_iff.2 fun n hn => agree_off_iff.1 e n (Finset.disjoint_right.1 hd hn)

theorem agreement_relations_complementary : submodule_family_from_aux I ⊓ sqrt_2 I = ⊥ := by
  refine le_bot_iff.1 fun a b e => funext fun n => ?_
  by_cases hn : n ∈ I
  exacts [agrees_on_finset_iff.1 e.1 n hn, agree_off_iff.1 e.2 n hn]

theorem rename_decomp_eq (h : Y.is_pull_family I) : Y ⊓ sqrt_2 I ⊔ submodule_family_from_aux I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  have h₁ : (Y ⊓ sqrt_2 I) a (matrix_patch I a b) := ⟨Y.trans e (Y.symm (h (piecewise_update_eq_b_on_I a b))), piecewise_update_eq_a_off_I a b⟩
  exact (Y ⊓ sqrt_2 I ⊔ submodule_family_from_aux I).trans (le_sup_left (a := Y ⊓ sqrt_2 I) h₁) (le_sup_right (b := submodule_family_from_aux I) (piecewise_update_eq_b_on_I a b))

theorem cancellation_with_disjoint_complement (hY : Y.is_pull_family I) (morphism_evaluation_at_points : Z.is_pull_family I) (hd : Disjoint I D) (h : Y ⊓ submodule_family_from_aux D ≤ Z) : Y ≤ Z :=
  fun a b e => Z.trans (h ⟨Y.trans e (Y.symm (hY (piecewise_update_eq_b_on_I a b))), disjoint_update_order hd (piecewise_update_eq_a_off_I a b)⟩) (morphism_evaluation_at_points (piecewise_update_eq_b_on_I a b))

theorem adapted_2 (x : path_2 N) (I : Finset N) (t : ℝ) : (x.mv_to_adjoin I t).is_pull_family I := le_sup_right

theorem restriction_monotone_step_function_integral (h : x.is_valid_path I) : Monotone (x.mv_to_adjoin I) := fun _ _ st => sup_le_sup_right (h.mono st) _

theorem restriction_eq_on_I (h : x.is_valid_path I) {t : ℝ} (ht : 0 < t) : x.mv_to_adjoin I t = x t := sup_eq_left.2 (h.pos t ht)

theorem lift_restriction_shift (ϱ t : ℝ) : (x.lift ϱ I).mv_to_adjoin I t = x.mv_to_adjoin I (t - ϱ) := by
  rw [path_2.mv_to_adjoin, path_2.lift]
  split_ifs
  exacts [rename_decomp_eq (adapted_2 x I _), sup_eq_left.2 (adapted_2 x I _)]

theorem F_restriction_formula (h : Y.is_pull_family I) (t : ℝ) : (F Y).mv_to_adjoin I t = if t ≤ 0 then submodule_family_from_aux I else if t ≤ 1 then Y else ⊤ := by
  rw [path_2.mv_to_adjoin, F]
  split_ifs
  exacts [bot_sup_eq _, sup_eq_left.2 h, top_sup_eq _]

theorem constant_restriction_formula (t : ℝ) : (zero_2 : path_2 N).mv_to_adjoin I t = if t ≤ 0 then submodule_family_from_aux I else ⊤ := by
  rw [zero_2, F_restriction_formula le_top, ite_self]

theorem F_bottom_restriction_formula (t : ℝ) : (F (submodule_family_from_aux I)).mv_to_adjoin I t = if t ≤ 1 then submodule_family_from_aux I else ⊤ := by
  rw [F_restriction_formula le_rfl]
  split_ifs with h₀ h₁
  exacts [rfl, absurd (h₀.trans zero_le_one) h₁, rfl, rfl]

theorem F_top_restriction_formula (t : ℝ) : (transcendence_degree ⊤ I).mv_to_adjoin I t = if t ≤ -1 then submodule_family_from_aux I else ⊤ := by
  rw [path_2.mv_to_adjoin, transcendence_degree]
  split_ifs
  exacts [bot_sup_eq _, rename_decomp_eq le_top, top_sup_eq _]

theorem move_restriction_commute {g : Equiv.Perm (coordinate_function_space N)} (hg : Renaming g I) (t : ℝ) :
    (x.move g).mv_to_adjoin I t = (x.mv_to_adjoin I t).move g := by
  rw [path_2.mv_to_adjoin, path_2.mv_to_adjoin, tree_node_tree_pullback_submodule.move_sup_distributes, hg.perm_moves_index_set.1]
  rfl

theorem add_restriction_distributes (h : x.is_valid_path I) (h' : x'.is_valid_path I') (hd : Disjoint I I') (t : ℝ) :
    (x.add x').mv_to_adjoin (I ∪ I') t = x.mv_to_adjoin I t ⊓ x'.mv_to_adjoin I' t := by
  have le : submodule_family_from_aux (I ∪ I') ≤ x.mv_to_adjoin I t ⊓ x'.mv_to_adjoin I' t :=
    le_inf ((support_antitone_subset Finset.subset_union_left).trans (adapted_2 x I t))
      ((support_antitone_subset Finset.subset_union_right).trans (adapted_2 x' I' t))
  rw [path_2.mv_to_adjoin, path_2.add]
  split_ifs with ht
  · rw [h.neg t ht, h'.neg t ht]
    refine le_antisymm (sup_le (sup_le (le_inf inf_le_left ?_) (le_inf ?_ inf_le_left)) le) fun a b e => ?_
    · exact inf_le_right.trans ((disjoint_update_order hd).trans (adapted_2 x' I' t))
    · exact inf_le_right.trans ((disjoint_update_order hd.symm).trans (adapted_2 x I t))
    ·
      have h₁ : (x.mv_to_adjoin I t ⊓ sqrt_2 I) a (matrix_patch I a b) :=
        ⟨(x.mv_to_adjoin I t).trans e.1 ((x.mv_to_adjoin I t).symm (adapted_2 x I t (piecewise_update_eq_b_on_I a b))), piecewise_update_eq_a_off_I a b⟩
      have h₂ : (x'.mv_to_adjoin I' t ⊓ sqrt_2 I') (matrix_patch I a b) (matrix_patch I' (matrix_patch I a b) b) :=
        ⟨(x'.mv_to_adjoin I' t).trans ((x'.mv_to_adjoin I' t).symm (adapted_2 x' I' t (disjoint_update_order hd (piecewise_update_eq_a_off_I a b))))
          ((x'.mv_to_adjoin I' t).trans e.2 ((x'.mv_to_adjoin I' t).symm (adapted_2 x' I' t (piecewise_update_eq_b_on_I _ b)))), piecewise_update_eq_a_off_I _ b⟩
      have h₃ : submodule_family_from_aux (I ∪ I') (matrix_patch I' (matrix_patch I a b) b) b := agrees_on_finset_iff.2 fun n hn => by
        rcases Finset.mem_union.1 hn with hn | hn <;> simp [matrix_patch, hn]
      exact Setoid.trans' _ (le_sup_left (b := submodule_family_from_aux (I ∪ I')) (Setoid.trans' _
        (le_sup_left (b := x'.mv_to_adjoin I' t ⊓ sqrt_2 I') h₁) (le_sup_right (a := x.mv_to_adjoin I t ⊓ sqrt_2 I) h₂)))
        (le_sup_right (b := submodule_family_from_aux (I ∪ I')) h₃)
  · rw [← restriction_eq_on_I h (not_le.1 ht), ← restriction_eq_on_I h' (not_le.1 ht), sup_eq_left.2 le]

theorem restrict_union_decompose (h : x.is_valid_path I) (hd : Disjoint I D) (t : ℝ) :
    x.mv_to_adjoin (I ∪ D) t = x.mv_to_adjoin I t ⊓ (zero_2 : path_2 N).mv_to_adjoin D t := by
  rw [← add_restriction_distributes h path_2.is_mono hd, add_zero_right]

theorem conditional_bound_or_complement (hY : Y.is_pull_family I) (p : Prop) [Decidable p] :
    Y ≤ (if p then submodule_family_from_aux I else ⊤) ∨ (if p then submodule_family_from_aux I else ⊤) ≤ Y := by
  split_ifs
  exacts [.inr hY, .inl le_top]

end entropy_decomposition_determinant.step_function_integral
