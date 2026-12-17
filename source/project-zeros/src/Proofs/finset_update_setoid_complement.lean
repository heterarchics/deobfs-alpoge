module
public import Proofs.lattice_weight_antitone
public import Proofs.agreement_on_index_sets

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.step_function_integral
open nonzero_eval_subtype path_x
variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {I I' D : Finset N} {x x' : path_x N} {Y Y' Z : tree_node_tree_pullback_submodule N}

private def matrix_patch (I : Finset N) (a b : coordinate_function_space N) : coordinate_function_space N := fun n => if n ∈ I then b n else a n
private theorem update_agrees_with_b_on_I_step_function_integral (a b : coordinate_function_space N) : rescaled_eta I (matrix_patch I a b) b := agree_on_finset.2 fun n hn => by simp [matrix_patch, hn]
private theorem relation_symmetry_adapted_process_renaming (a b : coordinate_function_space N) : sqrt_2 I a (matrix_patch I a b) := agree_outside_finset.2 fun n hn => by simp [matrix_patch, hn]
private theorem pairwise_from_agreement (h : Y.is_pull_family I) {a b : coordinate_function_space N} (e : rescaled_eta I a b) : Y a b := h e
private theorem rel_sup_trans {r s : tree_node_tree_pullback_submodule N} {a c b : coordinate_function_space N} (h₁ : r a c) (h₂ : s c b) : (r ⊔ s) a b :=
  Setoid.trans' _ (le_sup_left (b := s) h₁) (le_sup_right (a := r) h₂)

theorem disjoint_update_order (hd : Disjoint I D) : sqrt_2 I ≤ rescaled_eta D :=
  fun _ _ e => agree_on_finset.2 fun n hn => agree_outside_finset.1 e n (Finset.disjoint_right.1 hd hn)

theorem inf_eq_bot_2 : rescaled_eta I ⊓ sqrt_2 I = ⊥ :=
  le_bot_iff.1 fun _ _ e => funext fun n => by
    by_cases hn : n ∈ I
    exacts [agree_on_finset.1 e.1 n hn, agree_outside_finset.1 e.2 n hn]

theorem stable_decomposition (h : Y.is_pull_family I) : Y ⊓ sqrt_2 I ⊔ rescaled_eta I = Y :=
  le_antisymm (sup_le inf_le_left h) fun a b e =>
    rel_sup_trans ⟨Setoid.trans' Y e (Setoid.symm' Y (pairwise_from_agreement h (update_agrees_with_b_on_I_step_function_integral a b))),
        relation_symmetry_adapted_process_renaming a b⟩ (update_agrees_with_b_on_I_step_function_integral a b)

theorem disjoint_le_from_inf (hY : Y.is_pull_family I) (one_point_weighted_sum_probabilistic_independence_bounds : Z.is_pull_family I) (hd : Disjoint I D) (h : Y ⊓ rescaled_eta D ≤ Z) : Y ≤ Z := fun a b e => by
  have hc : (Y ⊓ rescaled_eta D) a (matrix_patch I a b) :=
    ⟨Setoid.trans' Y e (Setoid.symm' Y (pairwise_from_agreement hY (update_agrees_with_b_on_I_step_function_integral a b))), disjoint_update_order hd (relation_symmetry_adapted_process_renaming a b)⟩
  exact Setoid.trans' Z (h hc) (pairwise_from_agreement one_point_weighted_sum_probabilistic_independence_bounds (update_agrees_with_b_on_I_step_function_integral a b))

theorem adapted_x (x : path_x N) (I : Finset N) (t : ℝ) : (x.for_large_Z_power I t).is_pull_family I := le_sup_right

theorem eval_monotone_step_function_integral (h : x.is_valid_path I) : Monotone (x.for_large_Z_power I) := fun _ _ hst => sup_le_sup_right (h.mono hst) _

theorem restriction_eq_on_I (h : x.is_valid_path I) {t : ℝ} (ht : 0 < t) : x.for_large_Z_power I t = x t := sup_eq_left.2 (h.pos t ht)

theorem lift_eval_shift (ϱ t : ℝ) : (x.lift ϱ I).for_large_Z_power I t = x.for_large_Z_power I (t - ϱ) := by
  simp only [path_x.for_large_Z_power, path_x.lift]
  split_ifs
  · exact stable_decomposition (adapted_x x I _)
  · exact sup_eq_left.2 (adapted_x x I _)

theorem F_eval_piecewise (h : Y.is_pull_family I) (t : ℝ) : (F Y).for_large_Z_power I t = if t ≤ 0 then rescaled_eta I else if t ≤ 1 then Y else ⊤ := by
  simp only [path_x.for_large_Z_power, path_x.F]
  split_ifs
  · simp
  · exact sup_eq_left.2 h
  · simp

theorem eval_piecewise (t : ℝ) : (zero_2 : path_x N).for_large_Z_power I t = if t ≤ 0 then rescaled_eta I else ⊤ := by
  simp only [path_x.for_large_Z_power, path_x.zero_2, path_x.F]
  split_ifs <;> first | linarith | simp

theorem F_bot_eval_piecewise (t : ℝ) : (F (rescaled_eta I)).for_large_Z_power I t = if t ≤ 1 then rescaled_eta I else ⊤ := by
  simp only [path_x.for_large_Z_power, path_x.F]
  split_ifs <;> first | linarith | simp

theorem top_lift_eval_piecewise (t : ℝ) : (transcendence_degree ⊤ I).for_large_Z_power I t = if t ≤ -1 then rescaled_eta I else ⊤ := by
  simp only [path_x.for_large_Z_power, path_x.transcendence_degree]
  split_ifs
  · simp
  · exact stable_decomposition le_top
  · simp

theorem move_eval_commutes {g : Equiv.Perm (coordinate_function_space N)} (hg : Renaming g I) (t : ℝ) :
    (x.move g).for_large_Z_power I t = (x.for_large_Z_power I t).move g := by
  simp only [path_x.for_large_Z_power, path_x.move]
  rw [tree_node_tree_pullback_submodule.move_sup_distributes, hg.renaming_fixes_support_sets.1]

theorem add_eval_inf (h : x.is_valid_path I) (h' : x'.is_valid_path I') (hd : Disjoint I I') (t : ℝ) :
    (x.add x').for_large_Z_power (I ∪ I') t = x.for_large_Z_power I t ⊓ x'.for_large_Z_power I' t := by
  simp only [path_x.for_large_Z_power, path_x.add]
  split_ifs with ht
  · apply le_antisymm
    · have hx : x t ≤ sqrt_2 I := (h.neg t ht).le.trans inf_le_right
      have hx' : x' t ≤ sqrt_2 I' := (h'.neg t ht).le.trans inf_le_right
      refine sup_le (sup_le (le_inf le_sup_left ?_) (le_inf ?_ le_sup_left)) (le_inf ?_ ?_)
      · exact hx.trans ((disjoint_update_order hd).trans le_sup_right)
      · exact hx'.trans ((disjoint_update_order hd.symm).trans le_sup_right)
      · exact (subset_reverses_order Finset.subset_union_left).trans le_sup_right
      · exact (subset_reverses_order Finset.subset_union_right).trans le_sup_right
    · intro a b e
      have hac : x t a (matrix_patch I a b) := by
        rw [h.neg t ht]
        exact ⟨Setoid.trans' _ e.1 (Setoid.symm' _ (pairwise_from_agreement (adapted_x x I t) (update_agrees_with_b_on_I_step_function_integral a b))),
            relation_symmetry_adapted_process_renaming a b⟩
      have hcd : x' t (matrix_patch I a b) (matrix_patch I' (matrix_patch I a b) b) := by
        rw [h'.neg t ht]
        refine ⟨?_, relation_symmetry_adapted_process_renaming _ b⟩
        have hca := Setoid.symm' _ (pairwise_from_agreement (adapted_x x' I' t) (disjoint_update_order hd (relation_symmetry_adapted_process_renaming a b)))
        exact Setoid.trans' _ hca (Setoid.trans' _ e.2
          (Setoid.symm' _ (pairwise_from_agreement (adapted_x x' I' t) (update_agrees_with_b_on_I_step_function_integral _ b))))
      refine rel_sup_trans (rel_sup_trans hac hcd) (agree_on_finset.2 fun n hn => ?_)
      by_cases h1 : n ∈ I'
      · simp [matrix_patch, h1]
      · simp [matrix_patch, h1, (Finset.mem_union.1 hn).resolve_right h1]
  · have ht' : 0 < t := not_le.1 ht
    rw [sup_eq_left.2 (h.pos t ht'), sup_eq_left.2 (h'.pos t ht')]
    exact sup_eq_left.2 (le_inf ((subset_reverses_order Finset.subset_union_left).trans (h.pos t ht'))
      ((subset_reverses_order Finset.subset_union_right).trans (h'.pos t ht')))

theorem eval_union_disjoint (h : x.is_valid_path I) (hd : Disjoint I D) (t : ℝ) :
    x.for_large_Z_power (I ∪ D) t = x.for_large_Z_power I t ⊓ (zero_2 : path_x N).for_large_Z_power D t := by
  have := add_eval_inf h (entropy_decomposition_determinant.path_x.monotone_on_empty (I := D)) hd t
  rwa [entropy_decomposition_determinant.path_x.add_zero_eq] at this

theorem conditional_comparable (hY : Y.is_pull_family I) (p : Prop) [Decidable p] :
    Y ≤ (if p then rescaled_eta I else ⊤) ∨ (if p then rescaled_eta I else ⊤) ≤ Y := by
  split_ifs
  exacts [Or.inr hY, Or.inl le_top]

end entropy_decomposition_determinant.step_function_integral
