module
public import Proofs.empty_module_placeholder_3
public import Proofs.renaming_subgroup
import Proofs.entropy_fiber_card
import Proofs.step_function_closure

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N]

theorem eq_quotient_mk (I : Finset N) (Y : tree_node_tree_pullback_submodule N) :
    matrix_eq_entrywise I Y = holomorphic_function.H fun a : (n : I) → Fin (class_with_size_at_least_two.size (n : N)) => Quotient.mk Y (extend_2 I a) :=
  adapted_process_renaming.eq_quotient_mk I Y
theorem top_eq_zero_adapted_process_renaming (I : Finset N) : matrix_eq_entrywise I (⊤ : tree_node_tree_pullback_submodule N) = 0 := adapted_process_renaming.top_eq_zero_adapted_process_renaming I
theorem antitone_in_Y (I : Finset N) {Y Y' : tree_node_tree_pullback_submodule N} (h : Y ≤ Y') : matrix_eq_entrywise I Y' ≤ matrix_eq_entrywise I Y := adapted_process_renaming.antitone_in_Y I h
theorem weight_nonneg_entropy_decomposition_determinant (I : Finset N) (Y : tree_node_tree_pullback_submodule N) : 0 ≤ matrix_eq_entrywise I Y := (top_eq_zero_adapted_process_renaming I).symm.le.trans (antitone_in_Y I le_top)
theorem antisymm_adapted_process_renaming {I : Finset N} {Y Y' : tree_node_tree_pullback_submodule N} (hY : Y.is_pull_family I) (h : Y ≤ Y') (e : matrix_eq_entrywise I Y ≤ matrix_eq_entrywise I Y') :
    Y = Y' := adapted_process_renaming.antisymm_adapted_process_renaming hY h e
theorem subset_indep {I I' : Finset N} (h : I ⊆ I') {Y : tree_node_tree_pullback_submodule N} (hY : Y.is_pull_family I) : matrix_eq_entrywise I' Y = matrix_eq_entrywise I Y :=
  adapted_process_renaming.subset_indep h hY
theorem weight_additive_disjoint {I I' : Finset N} (h : Disjoint I I') {Y Y' : tree_node_tree_pullback_submodule N} (hY : Y.is_pull_family I)
    (hY' : Y'.is_pull_family I') : matrix_eq_entrywise (I ∪ I') (Y ⊓ Y') = matrix_eq_entrywise I Y + matrix_eq_entrywise I' Y' := adapted_process_renaming.weight_additive_disjoint h hY hY'

namespace path_x
open adapted_process_renaming
variable {I I' : Finset N} {x x' y : path_x N}
theorem is_valid_path.support_mono_union (h : x.is_valid_path I) (le : I ⊆ I') : x.is_valid_path I' := nonzero_eval_subtype.agree_on_subset_monotone h le
theorem is_valid_path.convex_inter (h : x.is_valid_path I) (h' : x.is_valid_path I') : x.is_valid_path (I ∩ I') := supported_on_intersection h h'
theorem finite_support_union {κ : Type} [Finite κ] (x : κ → path_x N) (h : ∀ i, (x i).exact_normal_structure) : ∃ I, ∀ i, (x i).is_valid_path I := by
  have := Fintype.ofFinite κ
  choose I hI using h
  exact ⟨Finset.univ.biUnion I, fun i => (hI i).support_mono_union (Finset.subset_biUnion_of_mem I (Finset.mem_univ i))⟩
theorem map_F_preserves_support {Y : tree_node_tree_pullback_submodule N} (h : Y.is_pull_family I) : (F Y).is_valid_path I := by
  rw [F_as_step_function Y I]; exact (step_interval_indicator h 0 1 zero_le_one).step_eval_is_monotone
theorem map_preserves_support_admissible_path_inner_product {Y : tree_node_tree_pullback_submodule N} (h : Y.is_pull_family I) : (transcendence_degree Y I).is_valid_path I := by
  rw [shifted_F_as_step_function Y I]; exact (step_interval_indicator h (-1) 0 (by norm_num)).step_eval_is_monotone
theorem monotone_on_empty : (integrable_zero_2 : path_x N).is_valid_path I := nonzero_eval_subtype.monotone_on_empty.support_mono_union (Finset.empty_subset I)
theorem map_F_has_property {Y : tree_node_tree_pullback_submodule N} (h : Y.is_pull_family I) : (F Y).chain_of_boxes :=
  ⟨⟨I, map_F_preserves_support h⟩, fun t ht => by simp [F, ht]⟩
theorem is_valid_path.scaling (h : x.is_valid_path I) {ξ : ℝ} (hξ : 0 < ξ) : (x.scaling ξ).is_valid_path I := by
  rw [← step_of_eval_eq_self h, step_scale_as_rescaled_step hξ]
  exact ((step_of_eval_is_monotone h).comp (continuous_id.div_const ξ) (fun a b hab => div_le_div_of_nonneg_right hab hξ.le)
    fun t => ⟨t * ξ, by simp [hξ.ne']⟩).step_eval_is_monotone
theorem is_valid_path.add (h : x.is_valid_path I) (h' : x'.is_valid_path I') (hd : Disjoint I I') : (x.add x').is_valid_path (I ∪ I') := by
  rw [add_on_disjoint_union h h' hd]; exact ((step_of_eval_is_monotone h).good_map_inter (step_of_eval_is_monotone h')).step_eval_is_monotone
theorem is_valid_path.move (h : x.is_valid_path I) {g : Equiv.Perm (coordinate_function_space N)} (h₁ : (submodule_family_from_aux I).move g = submodule_family_from_aux I')
    (h₂ : (identity_lift_in_equivalence_class I).move g = identity_lift_in_equivalence_class I') : (x.move g).is_valid_path I' := by
  rw [← step_of_eval_eq_self h, step_move_perm h₂]; exact ((step_of_eval_is_monotone h).move h₁).step_eval_is_monotone
theorem exact_normal_structure.move (h : x.exact_normal_structure) {g : Equiv.Perm (coordinate_function_space N)} (hg : is_renaming_perm g) : (x.move g).exact_normal_structure := by
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hg
  exact nonzero_eval_subtype.move_preserves_index_renaming_agreement h ⟨J, left_kernel_of_one_minus_eps⟩ ⟨J, left_kernel_of_one_minus_eps.action_preserves_membership⟩
theorem is_valid_path.move_fixes_disjoint_support (h : x.is_valid_path I') {g : Equiv.Perm (coordinate_function_space N)} (hg : Renaming g I)
    (hd : Disjoint I I') : x.move g = x := by
  funext t
  show tree_node_tree_pullback_submodule.move g (x t) = x t
  rcases lt_or_ge 0 t with ht | ht
  · exact Renaming.move_fixes_disjoint_support hg hd (h.pos t ht)
  · rw [h.neg t ht, tree_node_tree_pullback_submodule.move_inf_distributes_entropy_decomposition_determinant_3, Renaming.move_fixes_disjoint_support hg hd (adapted_2 x I' t), renaming_fixes_complement_relation hg hd]
theorem is_valid_path.lift (h : x.is_valid_path I) {ϱ : ℝ} (h_kernel_cond : 0 ≤ ϱ) : (x.lift ϱ I).is_valid_path I := by
  rw [lift_apply_x]
  exact ((step_of_eval_is_monotone h).comp (continuous_id.sub continuous_const) (fun a b hab => sub_le_sub_right hab ϱ)
    fun t => ⟨t + ϱ, by simp⟩).step_eval_is_monotone
theorem is_valid_path.lift_eventually_has_property (h : x.is_valid_path I) : ∀ᶠ ϱ : ℝ in atTop, (x.lift ϱ I).chain_of_boxes := by
  obtain ⟨t₀, ht₀⟩ := h.low
  filter_upwards [eventually_ge_atTop (max 0 (-t₀))] with ϱ h_kernel_cond
  refine ⟨⟨I, h.lift (le_of_max_le_left h_kernel_cond)⟩, fun t ht => ?_⟩
  have hs : x (t - ϱ) = ⊥ := le_bot_iff.1 (ht₀ ▸ h.mono (by linarith [le_of_max_le_right h_kernel_cond]))
  simp only [path_x.lift, ht, ↓reduceIte, path_x.mv_coeff_divisibility, hs, bot_sup_eq, inf_complement_eq_bot]
theorem add_comm' (x x' : path_x N) : x.add x' = x'.add x := by
  funext t; simp only [path_x.add]; rw [sup_comm, inf_comm]
theorem add_zero_eq (x : path_x N) : x.add integrable_zero_2 = x := by
  funext t; simp only [path_x.add, nonzero_eval_subtype.step_function_index_renaming_agreement]; split_ifs <;> simp
theorem scale_one (x : path_x N) : x.scaling 1 = x := by funext t; simp [path_x.scaling]
theorem scale_mul (ξ index_map_2 : ℝ) (x : path_x N) : (x.scaling index_map_2).scaling ξ = x.scaling (ξ * index_map_2) := by
  funext t; simp only [path_x.scaling, div_div]
theorem scale_zero_fixed {ξ : ℝ} (hξ : 0 < ξ) : (integrable_zero_2 : path_x N).scaling ξ = integrable_zero_2 := by
  funext t; simp only [path_x.scaling, nonzero_eval_subtype.step_function_index_renaming_agreement, div_nonpos_iff_nonpos hξ]
theorem scale_add_distrib {ξ : ℝ} (hξ : 0 < ξ) (x x' : path_x N) : (x.add x').scaling ξ = (x.scaling ξ).add (x'.scaling ξ) := by
  funext t; simp only [path_x.scaling, path_x.add, div_nonpos_iff_nonpos hξ]
theorem move_commutes_with_scaling (g : Equiv.Perm (coordinate_function_space N)) (ξ : ℝ) (x : path_x N) :
    (x.scaling ξ).move g = (x.move g).scaling ξ := rfl
theorem move_add (g : Equiv.Perm (coordinate_function_space N)) (x x' : path_x N) :
    (x.add x').move g = (x.move g).add (x'.move g) := by
  funext t; simp only [path_x.move, path_x.add]; split_ifs <;> simp only [tree_node_tree_pullback_submodule.move_sup_distributes, tree_node_tree_pullback_submodule.move_inf_distributes_entropy_decomposition_determinant_3]
theorem move_zero_fixed (g : Equiv.Perm (coordinate_function_space N)) : (integrable_zero_2 : path_x N).move g = integrable_zero_2 := by
  funext t; simp only [path_x.move, nonzero_eval_subtype.step_function_index_renaming_agreement]; split_ifs <;> simp only [bot_move_eq_bot_adapted_process_renaming, top_move_eq_top_adapted_process_renaming]
theorem move_F_action (g : Equiv.Perm (coordinate_function_space N)) (Y : tree_node_tree_pullback_submodule N) : (F Y).move g = F (Y.move g) := by
  funext t; simp only [path_x.move, path_x.F]; split_ifs <;> simp only [bot_move_eq_bot_adapted_process_renaming, top_move_eq_top_adapted_process_renaming]
theorem is_valid_path.lift_zero_x (h : x.is_valid_path I) : x.lift 0 I = x := by
  rw [lift_apply_x]; simp only [sub_zero]; exact step_of_eval_eq_self h
theorem is_valid_path.lift_add_admissible_path_inner_product (h : x.is_valid_path I) (ϱ bound_3 : ℝ) : (x.lift ϱ I).lift bound_3 I = x.lift (ϱ + bound_3) I := by
  rw [lift_apply_x bound_3 I, lift_apply_x ϱ I x, lift_apply_x (ϱ + bound_3) I x, step_eval_at_index fun t => adapted_2 x I _]
  congr 1; funext t; simp only [sub_sub, add_comm bound_3 ϱ]
theorem lift_one_top : (transcendence_degree ⊤ I).lift 1 I = (integrable_zero_2 : path_x N) := by
  funext t
  simp only [path_x.lift, path_x.mv_coeff_divisibility, path_x.transcendence_degree, nonzero_eval_subtype.step_function_index_renaming_agreement]
  split_ifs <;> first | (exfalso; linarith) | (simp [inf_complement_eq_bot]; done) |
    simpa using complement_decomposition (I := I) (Y := (⊤ : tree_node_tree_pullback_submodule N)) le_top
theorem lift_add_disjoint_admissible_path_inner_product_3 (h : x.is_valid_path I) (h' : x'.is_valid_path I') (hd : Disjoint I I') {ϱ : ℝ} (h_kernel_cond : 0 ≤ ϱ) :
    (x.add x').lift ϱ (I ∪ I') = (x.lift ϱ I).add (x'.lift ϱ I') := by
  rw [add_on_disjoint_union h h' hd, lift_apply_x ϱ (I ∪ I'), step_eval_at_index fun t => rename_inf_union (adapted_2 x I t) (adapted_2 x' I' t),
    lift_apply_x ϱ I x, lift_apply_x ϱ I' x', add_of_disjoint_steps (fun t => adapted_2 x I _) (fun t => adapted_2 x' I' _) hd]
theorem lift_commute {ξ : ℝ} (hξ : 0 < ξ) (ϱ : ℝ) (x : path_x N) :
    (x.lift ϱ I).scaling ξ = (x.scaling ξ).lift (ξ * ϱ) I := by
  funext t
  have e : (t - ξ * ϱ) / ξ = t / ξ - ϱ := by field_simp
  simp only [path_x.scaling, path_x.lift, path_x.mv_coeff_divisibility, div_nonpos_iff_nonpos hξ, e]
theorem lift_commute_move {g : Equiv.Perm (coordinate_function_space N)} (hg : Renaming g I) (ϱ : ℝ) (x : path_x N) :
    (x.lift ϱ I).move g = (x.move g).lift ϱ I := by
  funext t
  simp only [path_x.move, path_x.lift, path_x.mv_coeff_divisibility]
  split_ifs <;> simp only [tree_node_tree_pullback_submodule.move_inf_distributes_entropy_decomposition_determinant_3, tree_node_tree_pullback_submodule.move_sup_distributes, (Renaming.shift_moves_on_finset_image_scaled_gamma_and_measure_construction_2 hg).1, (Renaming.shift_moves_on_finset_image_scaled_gamma_and_measure_construction_2 hg).2]

def height_sum_le_bounded_arithmetic_instances_3 {J : Type} (s : Finset J) (x : J → path_x N) : path_x N :=
  fun t => if t ≤ 0 then s.sup fun j => x j t else s.inf fun j => x j t
theorem bind_empty_eq_zero {J : Type} (x : J → path_x N) : height_sum_le_bounded_arithmetic_instances_3 ∅ x = integrable_zero_2 := by
  funext t; simp only [height_sum_le_bounded_arithmetic_instances_3, Finset.sup_empty, Finset.inf_empty, nonzero_eval_subtype.step_function_index_renaming_agreement]
theorem bind_insert_eq_add {J : Type} [DecidableEq J] (s : Finset J) (j : J) (x : J → path_x N) :
    height_sum_le_bounded_arithmetic_instances_3 (insert j s) x = (x j).add (height_sum_le_bounded_arithmetic_instances_3 s x) := by
  funext t; simp only [height_sum_le_bounded_arithmetic_instances_3, path_x.add, Finset.sup_insert, Finset.inf_insert]; split_ifs <;> rfl
private theorem pairwise_disjoint_insert_aux {J : Type} [DecidableEq J] {s : Finset J} {j : J} {A : J → Finset N}
    (hj : j ∉ s) (hd : ((insert j s : Finset J) : Set J).PairwiseDisjoint A) : Disjoint (A j) (s.biUnion A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun i hi =>
    hd (by simp) (by simp [hi]) fun e => hj (e ▸ hi)
theorem bind_support_subset {J : Type} (s : Finset J) (x : J → path_x N) (A : J → Finset N) (h : ∀ j ∈ s, (x j).is_valid_path (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (height_sum_le_bounded_arithmetic_instances_3 s x).is_valid_path (s.biUnion A) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [bind_empty_eq_zero]; exact monotone_on_empty
  | insert j s hj ih =>
    rw [bind_insert_eq_add, Finset.biUnion_insert]
    exact (h j (by simp)).add (ih (fun i hi => h i (by simp [hi]))
      (hd.subset (by simp))) (pairwise_disjoint_insert_aux hj hd)
private theorem bind_congr_x {J : Type} {s : Finset J} {x y : J → path_x N} (h : ∀ j ∈ s, x j = y j) :
    height_sum_le_bounded_arithmetic_instances_3 s x = height_sum_le_bounded_arithmetic_instances_3 s y := by
  funext t; simp only [height_sum_le_bounded_arithmetic_instances_3]; rw [Finset.sup_congr rfl fun j hj => congrFun (h j hj) t,
    Finset.inf_congr rfl fun j hj => congrFun (h j hj) t]
private theorem bind_const_zero {J : Type} (s : Finset J) : height_sum_le_bounded_arithmetic_instances_3 s (fun _ => (integrable_zero_2 : path_x N)) = integrable_zero_2 := by
  funext t; simp only [height_sum_le_bounded_arithmetic_instances_3, nonzero_eval_subtype.step_function_index_renaming_agreement]; split_ifs <;> simp
private theorem bind_commute {J : Type} (s : Finset J) (x : J → path_x N) {ξ : ℝ} (hξ : 0 < ξ) :
    height_sum_le_bounded_arithmetic_instances_3 s (fun j => (x j).scaling ξ) = (height_sum_le_bounded_arithmetic_instances_3 s x).scaling ξ := by
  funext t; simp only [height_sum_le_bounded_arithmetic_instances_3, path_x.scaling, div_nonpos_iff_nonpos hξ]
private theorem bind_add_distributive {J : Type} (s : Finset J) (x y : J → path_x N) :
    height_sum_le_bounded_arithmetic_instances_3 s (fun j => (x j).add (y j)) = (height_sum_le_bounded_arithmetic_instances_3 s x).add (height_sum_le_bounded_arithmetic_instances_3 s y) := by
  funext t; simp only [height_sum_le_bounded_arithmetic_instances_3, path_x.add]
  split_ifs
  · exact Finset.sup_sup
  · exact Finset.inf_inf
private theorem scale_commute (ξ index_map_2 : ℝ) (x : path_x N) : (x.scaling index_map_2).scaling ξ = (x.scaling ξ).scaling index_map_2 := by
  rw [scale_mul, scale_mul, mul_comm]
private theorem bind_move_renaming_exists {J : Type} (s : Finset J) (A : J → Finset N)
    (hd : (s : Set J).PairwiseDisjoint A) (g : J → Equiv.Perm (coordinate_function_space N)) (hg : ∀ j ∈ s, Renaming (g j) (A j)) :
    ∃ g', Renaming g' (s.biUnion A) ∧ ∀ x : J → path_x N, (∀ j ∈ s, (x j).is_valid_path (A j)) →
      height_sum_le_bounded_arithmetic_instances_3 s (fun j => (x j).move (g j)) = (height_sum_le_bounded_arithmetic_instances_3 s x).move g' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.one_2 _, fun x _ => by rw [bind_empty_eq_zero, bind_empty_eq_zero, path_x.move_identity]⟩
  | insert j s hj ih =>
    obtain ⟨g'', h_in_radical, e⟩ := ih (hd.subset (by simp)) fun i hi => hg i (by simp [hi])
    have hdj := pairwise_disjoint_insert_aux hj hd
    have h_gj_eq_zero := hg j (by simp)
    rw [Finset.biUnion_insert]
    refine ⟨g j * g'', (h_gj_eq_zero.mono Finset.subset_union_left).mul (h_in_radical.mono Finset.subset_union_right),
      fun x hx => ?_⟩
    have hS := bind_support_subset s x A (fun i hi => hx i (by simp [hi])) (hd.subset (by simp))
    have hxj := hx j (by simp)
    rw [bind_insert_eq_add, bind_insert_eq_add, e x fun i hi => hx i (by simp [hi]), path_x.move_mul, move_add,
      hxj.move_fixes_disjoint_support h_in_radical hdj.symm, move_add,
      (hS.move (Renaming.shift_moves_on_finset_image_scaled_gamma_and_measure_construction_2 h_in_radical).1 (Renaming.shift_moves_on_finset_image_scaled_gamma_and_measure_construction_2 h_in_radical).2).move_fixes_disjoint_support h_gj_eq_zero hdj]

end path_x

structure closed_property (Q : path_x N → Prop) : Prop where
  plus : ∀ {x}, Q x → x.exact_normal_structure
  zero : Q path_x.integrable_zero_2
  scale : ∀ {x} {ξ : ℝ}, Q x → 0 < ξ → Q (x.scaling ξ)
  add : ∀ {x x' I I'}, Q x → Q x' → x.is_valid_path I → x'.is_valid_path I' → Disjoint I I' → Q (x.add x')
  move : ∀ {x g}, Q x → is_renaming_perm g → Q (x.move g)
theorem is_entropy_decomposition_determinant_2 : closed_property (path_x.chain_of_boxes : path_x N → Prop) where
  plus h := h.1
  zero := path_x.map_F_has_property (I := ∅) le_top
  scale {x ξ} h hξ := ⟨h.1.elim fun I hI => ⟨I, hI.scaling hξ⟩, fun t ht =>
    h.2 _ ((adapted_process_renaming.div_nonpos_iff_nonpos hξ).2 ht)⟩
  add h h' hI hI' hd := ⟨⟨_, hI.add hI' hd⟩, fun t ht => by simp [path_x.add, ht, h.2 t ht, h'.2 t ht]⟩
  move h hg := ⟨h.1.move hg, fun t ht => by simp [path_x.move, h.2 t ht, adapted_process_renaming.bot_move_eq_bot_adapted_process_renaming]⟩
theorem is_entropy_decomposition_determinant_3 : closed_property (path_x.exact_normal_structure : path_x N → Prop) where
  plus h := h
  zero := ⟨∅, path_x.monotone_on_empty⟩
  scale h hξ := h.elim fun I hI => ⟨I, hI.scaling hξ⟩
  add _ _ hI hI' hd := ⟨_, hI.add hI' hd⟩
  move h hg := h.move hg

namespace path_x
variable {I : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_x pair_index_type_entropy_decomposition_determinant}
def list_sum_admissible_path_inner_product (l : List (path_x pair_index_type_entropy_decomposition_determinant)) : path_x pair_index_type_entropy_decomposition_determinant := l.foldr path_x.add path_x.integrable_zero_2
theorem list_ofFn_bind_eq_finset_bind {n : ℕ} (x : Fin n → path_x pair_index_type_entropy_decomposition_determinant) : list_sum_admissible_path_inner_product (List.ofFn x) = height_sum_le_bounded_arithmetic_instances_3 Finset.univ x := by
  induction n with
  | zero => simp [list_sum_admissible_path_inner_product, bind_empty_eq_zero]
  | succ n ih =>
    rw [List.ofFn_succ]
    show (x 0).add (list_sum_admissible_path_inner_product (List.ofFn fun i => x i.succ)) = _
    rw [ih, Fin.univ_succ, Finset.cons_eq_insert, bind_insert_eq_add]
    congr 1; funext t; simp only [height_sum_le_bounded_arithmetic_instances_3, Finset.sup_map, Finset.inf_map]; rfl
theorem is_valid_path.support_image (h : x.is_valid_path I) (c : ℕ) : (x.support_image c).is_valid_path (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift c)) := by
  obtain ⟨g, h₁, h₂, h₃⟩ := exists_move_matching_shifted_image c I
  rw [h₃ x h]; exact h.move h₁ h₂
theorem coeff_zero_is_zero_admissible_path_inner_product (c : ℕ) : (integrable_zero_2 : path_x pair_index_type_entropy_decomposition_determinant).support_image c = integrable_zero_2 := by
  obtain ⟨g, -, -, h₃⟩ := exists_move_matching_shifted_image c ∅
  rw [h₃ _ nonzero_eval_subtype.monotone_on_empty, move_zero_fixed]
theorem coeff_smul_commute (c : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (x : path_x pair_index_type_entropy_decomposition_determinant) : (x.scaling ξ).support_image c = (x.support_image c).scaling ξ := by
  funext t; simp only [path_x.support_image, path_x.scaling, adapted_process_renaming.div_nonpos_iff_nonpos hξ]
theorem coeff_add_of_disjoint_support (c : ℕ) {I' : Finset pair_index_type_entropy_decomposition_determinant} (h : x.is_valid_path I) (h' : x'.is_valid_path I') (hd : Disjoint I I') :
    (x.add x').support_image c = (x.support_image c).add (x'.support_image c) := by
  obtain ⟨g, -, -, h₃⟩ := exists_move_matching_shifted_image c (I ∪ I')
  rw [h₃ _ (h.add h' hd), h₃ _ (h.support_mono_union Finset.subset_union_left),
    h₃ _ (h'.support_mono_union Finset.subset_union_right), move_add]
end path_x

structure decomposition_data_entropy_decomposition_determinant (m : ℕ) where
  I : Fin m → Finset pair_index_type_entropy_decomposition_determinant
  disjoint_spans_preserved : Pairwise fun j j' => Disjoint (I j) (I j')
  q : Fin m → ℕ
  pos : ∀ j, 0 < q j
  g : ∀ j, Fin (q j) → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant
  I' : ∀ j, Fin (q j) → Finset pair_index_type_entropy_decomposition_determinant
  sieve_swap_invariance : ∀ j k, tree_node_tree_pullback_submodule.move (g j k).1 (submodule_family_from_aux (I j)) = submodule_family_from_aux (I' j k)
  h_move_eq : ∀ j k, tree_node_tree_pullback_submodule.move (g j k).1 (identity_lift_in_equivalence_class (I j)) = identity_lift_in_equivalence_class (I' j k)
  places_coprime : Pairwise fun a b : Σ j, Fin (q j) => Disjoint (I' a.1 a.2) (I' b.1 b.2)

def decomposition_data_entropy_decomposition_determinant.pow {m : ℕ} (c : decomposition_data_entropy_decomposition_determinant m) (x : Fin m → path_x pair_index_type_entropy_decomposition_determinant) : path_x pair_index_type_entropy_decomposition_determinant :=
  path_x.list_sum_admissible_path_inner_product (List.ofFn fun j =>
    (path_x.list_sum_admissible_path_inner_product (List.ofFn fun k => (x j).move (c.g j k).1)).scaling (1 / √(c.q j)))

namespace decomposition_data_entropy_decomposition_determinant
open path_x
variable {m : ℕ} (c : decomposition_data_entropy_decomposition_determinant m) {x : Fin m → path_x pair_index_type_entropy_decomposition_determinant}
private theorem sqrt_coeff_positive (j : Fin m) : 0 < 1 / √(c.q j : ℝ) :=
  one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))
theorem pow_ofFn_support (h : ∀ j, (x j).is_valid_path (c.I j)) : (c.pow x).exact_normal_structure ∧ (path_x.list_sum_admissible_path_inner_product (List.ofFn x)).exact_normal_structure := by
  refine ⟨⟨Finset.univ.biUnion fun j => Finset.univ.biUnion (c.I' j), ?_⟩, ⟨Finset.univ.biUnion c.I, ?_⟩⟩
  · rw [decomposition_data_entropy_decomposition_determinant.pow, list_ofFn_bind_eq_finset_bind]
    refine bind_support_subset _ _ (fun j => Finset.univ.biUnion (c.I' j)) (fun j _ => ?_) ?_
    · rw [list_ofFn_bind_eq_finset_bind]
      exact (bind_support_subset _ _ _ (fun k _ => (h j).move (c.sieve_swap_invariance j k) (c.h_move_eq j k))
        fun k _ k' _ hk => @c.places_coprime ⟨j, k⟩ ⟨j, k'⟩ fun e => hk (eq_of_heq (Sigma.mk.inj_iff.1 e).2)).scaling
          (c.sqrt_coeff_positive j)
    · intro j _ j' _ hj
      simp only [Function.onFun, Finset.disjoint_biUnion_left, Finset.disjoint_biUnion_right]
      exact fun k _ k' _ => @c.places_coprime ⟨j, k'⟩ ⟨j', k⟩ fun e => hj (congrArg Sigma.fst e)
  · rw [list_ofFn_bind_eq_finset_bind]; exact bind_support_subset _ _ c.I (fun j _ => h j) fun j _ j' _ hj => c.disjoint_spans_preserved hj
theorem pow_smul_commute {ξ : ℝ} (hξ : 0 < ξ) (x : Fin m → path_x pair_index_type_entropy_decomposition_determinant) :
    c.pow (fun j => (x j).scaling ξ) = (c.pow x).scaling ξ ∧
      path_x.list_sum_admissible_path_inner_product (List.ofFn fun j => (x j).scaling ξ) = (path_x.list_sum_admissible_path_inner_product (List.ofFn x)).scaling ξ := by
  refine ⟨?_, by rw [list_ofFn_bind_eq_finset_bind, list_ofFn_bind_eq_finset_bind, bind_commute _ _ hξ]⟩
  simp only [decomposition_data_entropy_decomposition_determinant.pow, list_ofFn_bind_eq_finset_bind]
  rw [← bind_commute _ _ hξ]
  refine bind_congr_x fun j _ => ?_
  rw [scale_commute ξ, ← bind_commute _ _ hξ]; rfl
theorem pow_zero_is_zero : c.pow (fun _ => path_x.integrable_zero_2) = path_x.integrable_zero_2 ∧
    path_x.list_sum_admissible_path_inner_product (List.ofFn fun _ : Fin m => path_x.integrable_zero_2) = path_x.integrable_zero_2 := by
  refine ⟨?_, by rw [list_ofFn_bind_eq_finset_bind, bind_const_zero]⟩
  simp only [decomposition_data_entropy_decomposition_determinant.pow, list_ofFn_bind_eq_finset_bind, move_zero_fixed, bind_const_zero]
  rw [bind_congr_x fun j _ => scale_zero_fixed (c.sqrt_coeff_positive j), bind_const_zero]
end decomposition_data_entropy_decomposition_determinant

structure weighted_finset_structure where
  s : Finset ℕ
  w : ℕ → ℝ
  pos : ∀ c ∈ s, 0 < w c
  sq : ∑ c ∈ s, w c ^ 2 = 1

namespace weighted_finset_structure
open path_x
variable (W : weighted_finset_structure) {I I' : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_x pair_index_type_entropy_decomposition_determinant}
def cauchy_approximation (x : path_x pair_index_type_entropy_decomposition_determinant) : path_x pair_index_type_entropy_decomposition_determinant := path_x.height_sum_le_bounded_arithmetic_instances_3 W.s fun c => (x.support_image c).scaling (W.w c)
def image_finset_under_embedding_dense_module_evaluation (I : Finset pair_index_type_entropy_decomposition_determinant) : Finset pair_index_type_entropy_decomposition_determinant := W.s.biUnion fun c => I.image (pair_index_type_entropy_decomposition_determinant.pair_shift c)
private theorem pairwise_disjoint_cylinder_sets (I : Finset pair_index_type_entropy_decomposition_determinant) :
    (W.s : Set ℕ).PairwiseDisjoint fun c => I.image (pair_index_type_entropy_decomposition_determinant.pair_shift c) := by
  intro c _ c' _ hc
  simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
  exact hc (pair_index_type_entropy_decomposition_determinant.bool_inj_injective e).1.symm
theorem cylinder_map_support (h : x.is_valid_path I) : (W.cauchy_approximation x).is_valid_path (W.image_finset_under_embedding_dense_module_evaluation I) :=
  bind_support_subset _ _ _ (fun c hc => (h.support_image c).scaling (W.pos c hc)) (W.pairwise_disjoint_cylinder_sets I)
theorem image_finset_disjoint (h : Disjoint I I') : Disjoint (W.image_finset_under_embedding_dense_module_evaluation I) (W.image_finset_under_embedding_dense_module_evaluation I') := by
  simp only [image_finset_under_embedding_dense_module_evaluation, Finset.disjoint_left, Finset.mem_biUnion, Finset.mem_image]
  rintro _ ⟨c, -, n, hn, rfl⟩ ⟨c', -, n', hn', e⟩
  exact Finset.disjoint_left.1 h hn ((pair_index_type_entropy_decomposition_determinant.bool_inj_injective e).2 ▸ hn')
theorem vec_mat_zero : W.cauchy_approximation path_x.integrable_zero_2 = path_x.integrable_zero_2 := by
  rw [cauchy_approximation, bind_congr_x fun c hc => by rw [coeff_zero_is_zero_admissible_path_inner_product, scale_zero_fixed (W.pos c hc)], bind_const_zero]
theorem cylinder_map_smul_commute {ξ : ℝ} (hξ : 0 < ξ) (x : path_x pair_index_type_entropy_decomposition_determinant) : W.cauchy_approximation (x.scaling ξ) = (W.cauchy_approximation x).scaling ξ := by
  rw [cauchy_approximation, cauchy_approximation, ← bind_commute _ _ hξ]
  exact bind_congr_x fun c _ => by rw [coeff_smul_commute c hξ, scale_commute]
theorem cylinder_map_add_of_disjoint (h : x.is_valid_path I) (h' : x'.is_valid_path I') (hd : Disjoint I I') :
    W.cauchy_approximation (x.add x') = (W.cauchy_approximation x).add (W.cauchy_approximation x') := by
  rw [cauchy_approximation, cauchy_approximation, cauchy_approximation, ← bind_add_distributive]
  exact bind_congr_x fun c hc => by rw [coeff_add_of_disjoint_support c h h' hd, scale_add_distrib (W.pos c hc)]
theorem exists_gamma_property {g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)} (hg : Renaming g I) :
    ∃ g', is_renaming_perm g' ∧ ∀ x : path_x pair_index_type_entropy_decomposition_determinant, x.is_valid_path I → W.cauchy_approximation (x.move g) = (W.cauchy_approximation x).move g' := by
  choose e h₁ h₂ h₃ using fun c => exists_move_matching_shifted_image c I
  obtain ⟨g', hg', he⟩ := bind_move_renaming_exists W.s _ (W.pairwise_disjoint_cylinder_sets I) (fun c => (e c).1 * g * (e c).1⁻¹)
    fun c _ => adapted_process_renaming.conjugate_renaming hg (h₁ c) (h₂ c)
  refine ⟨g', ⟨_, hg'⟩, fun x hx => ?_⟩
  have hxg := hx.move (Renaming.shift_moves_on_finset_image_scaled_gamma_and_measure_construction_2 hg).1 (Renaming.shift_moves_on_finset_image_scaled_gamma_and_measure_construction_2 hg).2
  rw [cauchy_approximation, cauchy_approximation, ← he _ fun c hc => (hx.support_image c).scaling (W.pos c hc)]
  refine bind_congr_x fun c _ => ?_
  rw [h₃ c _ hxg, h₃ c _ hx, move_commutes_with_scaling, ← path_x.move_mul, ← path_x.move_mul, inv_mul_cancel_right]
end weighted_finset_structure

end entropy_decomposition_determinant
