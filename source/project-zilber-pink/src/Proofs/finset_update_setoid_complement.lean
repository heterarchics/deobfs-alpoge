module
public import Proofs.lattice_weight_antitone
public import Proofs.agreement_on_index_sets

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.step_function_integral
open nonzero_eval_subtype path_x
variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {I I' D : Finset N} {x x' : path_x N} {Y Y' Z : tree_node_tree_pullback_submodule N}

private def convex_combination_probabilistic_independence_bounds_3 (I : Finset N) (a b : coordinate_function_space N) : coordinate_function_space N := fun n => if n ∈ I then b n else a n
private theorem update_agrees_with_b_on_I_step_function_integral (a b : coordinate_function_space N) : submodule_family_from_aux I (convex_combination_probabilistic_independence_bounds_3 I a b) b := agree_on_set_iff.2 fun n hn => by simp [convex_combination_probabilistic_independence_bounds_3, hn]
private theorem relation_symmetry_adapted_process_renaming (a b : coordinate_function_space N) : identity_lift_in_equivalence_class I a (convex_combination_probabilistic_independence_bounds_3 I a b) := mask_eq_zero_iff.2 fun n hn => by simp [convex_combination_probabilistic_independence_bounds_3, hn]
private theorem pairwise_from_agreement (h : Y.is_pull_family I) {a b : coordinate_function_space N} (e : submodule_family_from_aux I a b) : Y a b := h e
private theorem rel_sup_trans {r s : tree_node_tree_pullback_submodule N} {a c b : coordinate_function_space N} (h₁ : r a c) (h₂ : s c b) : (r ⊔ s) a b :=
  Setoid.trans' _ (le_sup_left (b := s) h₁) (le_sup_right (a := r) h₂)

theorem disjoint_update_order (hd : Disjoint I D) : identity_lift_in_equivalence_class I ≤ submodule_family_from_aux D :=
  fun _ _ e => agree_on_set_iff.2 fun n hn => mask_eq_zero_iff.1 e n (Finset.disjoint_right.1 hd hn)

theorem inf_complement_eq_bot : submodule_family_from_aux I ⊓ identity_lift_in_equivalence_class I = ⊥ :=
  le_bot_iff.1 fun _ _ e => funext fun n => by
    by_cases hn : n ∈ I
    exacts [agree_on_set_iff.1 e.1 n hn, mask_eq_zero_iff.1 e.2 n hn]

theorem complement_decomposition (h : Y.is_pull_family I) : Y ⊓ identity_lift_in_equivalence_class I ⊔ submodule_family_from_aux I = Y :=
  le_antisymm (sup_le inf_le_left h) fun a b e =>
    rel_sup_trans ⟨Setoid.trans' Y e (Setoid.symm' Y (pairwise_from_agreement h (update_agrees_with_b_on_I_step_function_integral a b))),
        relation_symmetry_adapted_process_renaming a b⟩ (update_agrees_with_b_on_I_step_function_integral a b)

theorem disjoint_le_from_inf (hY : Y.is_pull_family I) (one_point_weighted_sum_probabilistic_independence_bounds : Z.is_pull_family I) (hd : Disjoint I D) (h : Y ⊓ submodule_family_from_aux D ≤ Z) : Y ≤ Z := fun a b e => by
  have hc : (Y ⊓ submodule_family_from_aux D) a (convex_combination_probabilistic_independence_bounds_3 I a b) :=
    ⟨Setoid.trans' Y e (Setoid.symm' Y (pairwise_from_agreement hY (update_agrees_with_b_on_I_step_function_integral a b))), disjoint_update_order hd (relation_symmetry_adapted_process_renaming a b)⟩
  exact Setoid.trans' Z (h hc) (pairwise_from_agreement one_point_weighted_sum_probabilistic_independence_bounds (update_agrees_with_b_on_I_step_function_integral a b))

theorem adapted_2 (x : path_x N) (I : Finset N) (t : ℝ) : (x.mv_coeff_divisibility I t).is_pull_family I := le_sup_right

theorem eval_monotone_step_function_integral (h : x.is_valid_path I) : Monotone (x.mv_coeff_divisibility I) := fun _ _ hst => sup_le_sup_right (h.mono hst) _

theorem restriction_eq_on_I (h : x.is_valid_path I) {t : ℝ} (ht : 0 < t) : x.mv_coeff_divisibility I t = x t := sup_eq_left.2 (h.pos t ht)

theorem lift_eval_shift (ϱ t : ℝ) : (x.lift ϱ I).mv_coeff_divisibility I t = x.mv_coeff_divisibility I (t - ϱ) := by
  simp only [path_x.mv_coeff_divisibility, path_x.lift]
  split_ifs
  · exact complement_decomposition (adapted_2 x I _)
  · exact sup_eq_left.2 (adapted_2 x I _)

theorem F_eval_piecewise (h : Y.is_pull_family I) (t : ℝ) : (F Y).mv_coeff_divisibility I t = if t ≤ 0 then submodule_family_from_aux I else if t ≤ 1 then Y else ⊤ := by
  simp only [path_x.mv_coeff_divisibility, path_x.F]
  split_ifs
  · simp
  · exact sup_eq_left.2 h
  · simp

theorem eval_piecewise (t : ℝ) : (integrable_zero_2 : path_x N).mv_coeff_divisibility I t = if t ≤ 0 then submodule_family_from_aux I else ⊤ := by
  simp only [path_x.mv_coeff_divisibility, path_x.integrable_zero_2, path_x.F]
  split_ifs <;> first | linarith | simp

theorem F_bot_eval_piecewise (t : ℝ) : (F (submodule_family_from_aux I)).mv_coeff_divisibility I t = if t ≤ 1 then submodule_family_from_aux I else ⊤ := by
  simp only [path_x.mv_coeff_divisibility, path_x.F]
  split_ifs <;> first | linarith | simp

theorem top_lift_eval_piecewise (t : ℝ) : (transcendence_degree ⊤ I).mv_coeff_divisibility I t = if t ≤ -1 then submodule_family_from_aux I else ⊤ := by
  simp only [path_x.mv_coeff_divisibility, path_x.transcendence_degree]
  split_ifs
  · simp
  · exact complement_decomposition le_top
  · simp

theorem move_eval_commutes {g : Equiv.Perm (coordinate_function_space N)} (hg : Renaming g I) (t : ℝ) :
    (x.move g).mv_coeff_divisibility I t = (x.mv_coeff_divisibility I t).move g := by
  simp only [path_x.mv_coeff_divisibility, path_x.move]
  rw [tree_node_tree_pullback_submodule.move_sup_distributes, hg.shift_moves_on_finset_image_scaled_gamma_and_measure_construction_2.1]

theorem add_eval_inf (h : x.is_valid_path I) (h' : x'.is_valid_path I') (hd : Disjoint I I') (t : ℝ) :
    (x.add x').mv_coeff_divisibility (I ∪ I') t = x.mv_coeff_divisibility I t ⊓ x'.mv_coeff_divisibility I' t := by
  simp only [path_x.mv_coeff_divisibility, path_x.add]
  split_ifs with ht
  · apply le_antisymm
    · have hx : x t ≤ identity_lift_in_equivalence_class I := (h.neg t ht).le.trans inf_le_right
      have hx' : x' t ≤ identity_lift_in_equivalence_class I' := (h'.neg t ht).le.trans inf_le_right
      refine sup_le (sup_le (le_inf le_sup_left ?_) (le_inf ?_ le_sup_left)) (le_inf ?_ ?_)
      · exact hx.trans ((disjoint_update_order hd).trans le_sup_right)
      · exact hx'.trans ((disjoint_update_order hd.symm).trans le_sup_right)
      · exact (subset_reverses_order Finset.subset_union_left).trans le_sup_right
      · exact (subset_reverses_order Finset.subset_union_right).trans le_sup_right
    · intro a b e
      have hac : x t a (convex_combination_probabilistic_independence_bounds_3 I a b) := by
        rw [h.neg t ht]
        exact ⟨Setoid.trans' _ e.1 (Setoid.symm' _ (pairwise_from_agreement (adapted_2 x I t) (update_agrees_with_b_on_I_step_function_integral a b))),
            relation_symmetry_adapted_process_renaming a b⟩
      have hcd : x' t (convex_combination_probabilistic_independence_bounds_3 I a b) (convex_combination_probabilistic_independence_bounds_3 I' (convex_combination_probabilistic_independence_bounds_3 I a b) b) := by
        rw [h'.neg t ht]
        refine ⟨?_, relation_symmetry_adapted_process_renaming _ b⟩
        have hca := Setoid.symm' _ (pairwise_from_agreement (adapted_2 x' I' t) (disjoint_update_order hd (relation_symmetry_adapted_process_renaming a b)))
        exact Setoid.trans' _ hca (Setoid.trans' _ e.2
          (Setoid.symm' _ (pairwise_from_agreement (adapted_2 x' I' t) (update_agrees_with_b_on_I_step_function_integral _ b))))
      refine rel_sup_trans (rel_sup_trans hac hcd) (agree_on_set_iff.2 fun n hn => ?_)
      by_cases h1 : n ∈ I'
      · simp [convex_combination_probabilistic_independence_bounds_3, h1]
      · simp [convex_combination_probabilistic_independence_bounds_3, h1, (Finset.mem_union.1 hn).resolve_right h1]
  · have ht' : 0 < t := not_le.1 ht
    rw [sup_eq_left.2 (h.pos t ht'), sup_eq_left.2 (h'.pos t ht')]
    exact sup_eq_left.2 (le_inf ((subset_reverses_order Finset.subset_union_left).trans (h.pos t ht'))
      ((subset_reverses_order Finset.subset_union_right).trans (h'.pos t ht')))

theorem eval_union_disjoint (h : x.is_valid_path I) (hd : Disjoint I D) (t : ℝ) :
    x.mv_coeff_divisibility (I ∪ D) t = x.mv_coeff_divisibility I t ⊓ (integrable_zero_2 : path_x N).mv_coeff_divisibility D t := by
  have := add_eval_inf h (entropy_decomposition_determinant.path_x.monotone_on_empty (I := D)) hd t
  rwa [entropy_decomposition_determinant.path_x.add_zero_eq] at this

theorem conditional_comparable (hY : Y.is_pull_family I) (p : Prop) [Decidable p] :
    Y ≤ (if p then submodule_family_from_aux I else ⊤) ∨ (if p then submodule_family_from_aux I else ⊤) ≤ Y := by
  split_ifs
  exacts [Or.inr hY, Or.inl le_top]

end entropy_decomposition_determinant.step_function_integral
