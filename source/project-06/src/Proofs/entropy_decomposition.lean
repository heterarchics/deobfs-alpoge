module

public import Proofs.empty_module_placeholder_2
public import Proofs.renaming_subgroup
import Proofs.entropy_partition
import Proofs.step_function_algebra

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

theorem eq_quotient_sum (I : Finset N) (Y : tree_node_tree_pullback_submodule N) :
    matrix_eq_iff_entrywise_eq I Y = gl_index_type.H fun a : (n : I) → Fin (class_with_size_at_least_two.size (n : N)) => Quotient.mk Y (e_inv_mono I a) :=
  adapted_process_renaming.eq_quotient_sum I Y
theorem nonneg_ultrafilter_limit_functionals_2 (I : Finset N) (Y : tree_node_tree_pullback_submodule N) : 0 ≤ matrix_eq_iff_entrywise_eq I Y :=
  (eq_quotient_sum I Y).symm ▸ gl_index_type.entropy_nonnegativity_finite_probability_entropy _
theorem entropy_of_top_partition_zero (I : Finset N) : matrix_eq_iff_entrywise_eq I (⊤ : tree_node_tree_pullback_submodule N) = 0 :=
  adapted_process_renaming.entropy_of_top_partition_zero I
theorem entropy_antitone_in_partition (I : Finset N) {Y Y' : tree_node_tree_pullback_submodule N} (h : Y ≤ Y') : matrix_eq_iff_entrywise_eq I Y' ≤ matrix_eq_iff_entrywise_eq I Y :=
  adapted_process_renaming.entropy_antitone_in_partition I h
theorem entropy_strict_antitone {I : Finset N} {Y Y' : tree_node_tree_pullback_submodule N} (hY : Y.is_pull_family I) (h : Y ≤ Y') (e : matrix_eq_iff_entrywise_eq I Y ≤ matrix_eq_iff_entrywise_eq I Y') :
    Y = Y' :=
  adapted_process_renaming.entropy_strict_antitone hY h e
theorem subset_indep {I I' : Finset N} (h : I ⊆ I') {Y : tree_node_tree_pullback_submodule N} (hY : Y.is_pull_family I) : matrix_eq_iff_entrywise_eq I' Y = matrix_eq_iff_entrywise_eq I Y :=
  adapted_process_renaming.subset_indep h hY
theorem entropy_additive_disjoint {I I' : Finset N} (h : Disjoint I I') {Y Y' : tree_node_tree_pullback_submodule N} (hY : Y.is_pull_family I)
    (hY' : Y'.is_pull_family I') : matrix_eq_iff_entrywise_eq (I ∪ I') (Y ⊓ Y') = matrix_eq_iff_entrywise_eq I Y + matrix_eq_iff_entrywise_eq I' Y' :=
  adapted_process_renaming.entropy_additive_disjoint h hY hY'

namespace path_x
variable {I I' : Finset N} {x x' y : path_x N}
theorem is_valid_path.support_monotone_admissible_path_inner_product (h : x.is_valid_path I) (le : I ⊆ I') : x.is_valid_path I' :=
  nonzero_eval_subtype.congruence_mono_index_renaming_agreement h le
theorem is_valid_path.stab_inter (h : x.is_valid_path I) (h' : x.is_valid_path I') : x.is_valid_path (I ∩ I') :=
  adapted_process_renaming.support_restrict_intersection h h'
theorem loc_finite_support {κ : Type} [Finite κ] (x : κ → path_x N) (h : ∀ i, (x i).exact_normal_structure) : ∃ I, ∀ i, (x i).is_valid_path I := by
  have := Fintype.ofFinite κ
  choose A hA using h
  exact ⟨Finset.univ.biUnion A, fun i => (hA i).support_monotone_admissible_path_inner_product (Finset.subset_biUnion_of_mem A (Finset.mem_univ i))⟩
theorem F_preserves_support {Y : tree_node_tree_pullback_submodule N} (h : Y.is_pull_family I) : (F Y).is_valid_path I :=
  adapted_process_renaming.F_eq_via_subtype Y I ▸ (adapted_process_renaming.elementary_simple_adapted h 0 1 zero_le_one).simple_adapted_is_adapted
theorem renaming_preserves_support_admissible_path_inner_product {Y : tree_node_tree_pullback_submodule N} (h : Y.is_pull_family I) : (transcendence_degree Y I).is_valid_path I :=
  adapted_process_renaming.decomposition_adapted_process_renaming Y I ▸ (adapted_process_renaming.elementary_simple_adapted h (-1) 0 neg_one_lt_zero.le).simple_adapted_is_adapted
theorem is_mono : (zero_2 : path_x N).is_valid_path I :=
  F_preserves_support le_top
theorem F_preserves_property_admissible_path_inner_product {Y : tree_node_tree_pullback_submodule N} (h : Y.is_pull_family I) : (F Y).chain_of_boxes :=
  ⟨⟨I, F_preserves_support h⟩, fun _ ht => ite_eq_left ht⟩
theorem is_valid_path.loc_scale (h : x.is_valid_path I) {ξ : ℝ} (hξ : 0 < ξ) : (x.loc_scale ξ).is_valid_path I := by
  rw [← adapted_process_renaming.restrict_adapted_roundtrip h, adapted_process_renaming.mackey_scaled_argument hξ]
  exact ((adapted_process_renaming.adapted_implies_simple_adapted h).comp (continuous_id.div_const ξ) (fun _ _ st => div_le_div_of_nonneg_right st hξ.le)
    fun t => ⟨t * ξ, mul_div_cancel_right₀ t hξ.ne'⟩).simple_adapted_is_adapted
theorem is_valid_path.add (h : x.is_valid_path I) (h' : x'.is_valid_path I') (hd : Disjoint I I') : (x.add x').is_valid_path (I ∪ I') :=
  adapted_process_renaming.support_add_disjoint h h' hd ▸ ((adapted_process_renaming.adapted_implies_simple_adapted h).combine_x (adapted_process_renaming.adapted_implies_simple_adapted h')).simple_adapted_is_adapted
theorem is_valid_path.move (h : x.is_valid_path I) {g : Equiv.Perm (coordinate_function_space N)} (h₁ : (submodule_family_from_aux I).move g = submodule_family_from_aux I')
    (h₂ : (sqrt_2 I).move g = sqrt_2 I') : (x.move g).is_valid_path I' := by
  rw [← adapted_process_renaming.restrict_adapted_roundtrip h, adapted_process_renaming.mackey_move_perm h₂]
  exact ((adapted_process_renaming.adapted_implies_simple_adapted h).move h₁).simple_adapted_is_adapted
theorem exact_normal_structure.move (h : x.exact_normal_structure) {g : Equiv.Perm (coordinate_function_space N)} (hg : is_renaming_perm g) : (x.move g).exact_normal_structure :=
  nonzero_eval_subtype.move_preserves_property_index_renaming_agreement h hg (hg.imp fun _ => Renaming.analytic_family_inv)
theorem is_valid_path.move_disjoint_support_trivial (h : x.is_valid_path I') {g : Equiv.Perm (coordinate_function_space N)} (hg : Renaming g I)
    (hd : Disjoint I I') : x.move g = x := by
  rw [← adapted_process_renaming.restrict_adapted_roundtrip h, adapted_process_renaming.mackey_move_perm (adapted_process_renaming.rename_move_disjoint_invariant hg hd)]
  congr 1
  exact funext fun t => hg.move_disjoint_support_trivial hd (adapted_process_renaming.adapted_2 x I' t)
theorem is_valid_path.lift (h : x.is_valid_path I) {ϱ : ℝ} (h_kernel_cond : 0 ≤ ϱ) : (x.lift ϱ I).is_valid_path I :=
  ((adapted_process_renaming.adapted_implies_simple_adapted h).comp (continuous_sub_right ϱ) (fun _ _ st => sub_le_sub_right st ϱ)
    fun t => ⟨t + ϱ, add_sub_cancel_right t ϱ⟩).simple_adapted_is_adapted
theorem is_valid_path.lift_eventually_satisfies (h : x.is_valid_path I) : ∀ᶠ ϱ : ℝ in atTop, (x.lift ϱ I).chain_of_boxes := by
  obtain ⟨t₀, ht₀⟩ := (adapted_process_renaming.adapted_implies_simple_adapted h).low
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (-t₀)] with ϱ h₀ h₁
  refine ⟨⟨I, h.lift h₀⟩, fun t ht => (ite_eq_left ht).trans (adapted_process_renaming.sub_agreement_disjoint_complement ?_)⟩
  exact ((adapted_process_renaming.adapted_implies_simple_adapted h).mono (by linarith)).trans ht₀
theorem add_comm' (x x' : path_x N) : x.add x' = x'.add x :=
  funext fun t => by rw [add, add, sup_comm, inf_comm]
theorem add_zero_right (x : path_x N) : x.add zero_2 = x := by
  funext t
  simp only [add, nonzero_eval_subtype.step_function_index_renaming_agreement]
  split_ifs
  exacts [sup_bot_eq _, inf_top_eq _]
theorem scalar_one_action_id (x : path_x N) : x.loc_scale 1 = x :=
  funext fun t => congrArg x (div_one t)
theorem scale_scale_mul (ξ index_map_x : ℝ) (x : path_x N) : (x.loc_scale index_map_x).loc_scale ξ = x.loc_scale (ξ * index_map_x) :=
  funext fun t => congrArg x (div_div t ξ index_map_x)
theorem scale_zero_is_zero {ξ : ℝ} (hξ : 0 < ξ) : (zero_2 : path_x N).loc_scale ξ = zero_2 := by
  funext t
  simp only [loc_scale, nonzero_eval_subtype.step_function_index_renaming_agreement, adapted_process_renaming.div_pos_iff_nonpos hξ]
theorem scale_add_distributive {ξ : ℝ} (hξ : 0 < ξ) (x x' : path_x N) : (x.add x').loc_scale ξ = (x.loc_scale ξ).add (x'.loc_scale ξ) := by
  funext t
  simp only [loc_scale, add, adapted_process_renaming.div_pos_iff_nonpos hξ]
theorem move_commutes_with_scaling (g : Equiv.Perm (coordinate_function_space N)) (ξ : ℝ) (x : path_x N) :
    (x.loc_scale ξ).move g = (x.move g).loc_scale ξ := rfl
theorem move_add (g : Equiv.Perm (coordinate_function_space N)) (x x' : path_x N) :
    (x.add x').move g = (x.move g).add (x'.move g) := by
  funext t
  simp only [move, add]
  split_ifs
  exacts [tree_node_tree_pullback_submodule.move_sup_distributes g _ _, tree_node_tree_pullback_submodule.move_inf_distributes_entropy_decomposition_determinant_2 g _ _]
theorem move_zero_eq_zero (g : Equiv.Perm (coordinate_function_space N)) : (zero_2 : path_x N).move g = zero_2 := by
  funext t
  simp only [move, nonzero_eval_subtype.step_function_index_renaming_agreement]
  split_ifs
  exacts [adapted_process_renaming.bot_move_eq_bot_adapted_process_renaming g, adapted_process_renaming.top_move_eq_top_adapted_process_renaming g]
theorem move_f_eq_smul (g : Equiv.Perm (coordinate_function_space N)) (Y : tree_node_tree_pullback_submodule N) : (F Y).move g = F (Y.move g) := by
  funext t
  simp only [move, F]
  split_ifs
  exacts [adapted_process_renaming.bot_move_eq_bot_adapted_process_renaming g, rfl, adapted_process_renaming.top_move_eq_top_adapted_process_renaming g]
theorem is_valid_path.lift_zero_eq_self (h : x.is_valid_path I) : x.lift 0 I = x := by
  simp only [adapted_process_renaming.lift_as_shifted_restriction, sub_zero]
  exact adapted_process_renaming.restrict_adapted_roundtrip h
theorem is_valid_path.lift_add_height (h : x.is_valid_path I) (ϱ bound_3 : ℝ) : (x.lift ϱ I).lift bound_3 I = x.lift (ϱ + bound_3) I := by
  rw [adapted_process_renaming.lift_as_shifted_restriction bound_3, adapted_process_renaming.lift_as_shifted_restriction ϱ, adapted_process_renaming.lift_as_shifted_restriction, adapted_process_renaming.restrict_to_finite_set_id fun _ => adapted_process_renaming.adapted_2 x I _]
  simp only [sub_sub, add_comm bound_3 ϱ]
theorem lift_one_top_eq_zero : (transcendence_degree ⊤ I).lift 1 I = (zero_2 : path_x N) := by
  rw [zero_2, adapted_process_renaming.F_eq_via_subtype ⊤ I, adapted_process_renaming.decomposition_adapted_process_renaming, adapted_process_renaming.lift_as_shifted_restriction,
    adapted_process_renaming.restrict_to_finite_set_id (adapted_process_renaming.elementary_simple_adapted le_top (-1) 0 neg_one_lt_zero.le).on]
  simp only [ite_self, sub_le_iff_le_add, neg_add_cancel]
theorem lift_add_disjoint_admissible_path_inner_product_2 (h : x.is_valid_path I) (h' : x'.is_valid_path I') (hd : Disjoint I I') {ϱ : ℝ} (h_kernel_cond : 0 ≤ ϱ) :
    (x.add x').lift ϱ (I ∪ I') = (x.lift ϱ I).add (x'.lift ϱ I') := by
  rw [adapted_process_renaming.support_add_disjoint h h' hd, adapted_process_renaming.lift_as_shifted_restriction, adapted_process_renaming.lift_as_shifted_restriction, adapted_process_renaming.lift_as_shifted_restriction,
    adapted_process_renaming.restrict_to_finite_set_id ((adapted_process_renaming.adapted_implies_simple_adapted h).combine_x (adapted_process_renaming.adapted_implies_simple_adapted h')).on,
    adapted_process_renaming.mackey_add_disjoint (fun _ => adapted_process_renaming.adapted_2 x I _) (fun _ => adapted_process_renaming.adapted_2 x' I' _) hd]
theorem scaling_lift_commute {ξ : ℝ} (hξ : 0 < ξ) (ϱ : ℝ) (x : path_x N) :
    (x.lift ϱ I).loc_scale ξ = (x.loc_scale ξ).lift (ξ * ϱ) I := by
  rw [adapted_process_renaming.lift_as_shifted_restriction, adapted_process_renaming.lift_as_shifted_restriction, adapted_process_renaming.mackey_scaled_argument hξ]
  simp only [mv_to_adjoin, loc_scale, sub_div, mul_div_cancel_left₀ ϱ hξ.ne']
theorem move_lift_commute {g : Equiv.Perm (coordinate_function_space N)} (hg : Renaming g I) (ϱ : ℝ) (x : path_x N) :
    (x.lift ϱ I).move g = (x.move g).lift ϱ I := by
  rw [adapted_process_renaming.lift_as_shifted_restriction, adapted_process_renaming.lift_as_shifted_restriction, adapted_process_renaming.mackey_move_perm hg.perm_moves_index_set.2]
  simp only [mv_to_adjoin, move, tree_node_tree_pullback_submodule.move_sup_distributes, hg.perm_moves_index_set.1]

def eval_finset_sum_valuation_height_bounds_5 {J : Type} (s : Finset J) (x : J → path_x N) : path_x N :=
  fun t => if t ≤ 0 then s.sup fun j => x j t else s.inf fun j => x j t
theorem sup_inf_empty_eq_zero {J : Type} (x : J → path_x N) : eval_finset_sum_valuation_height_bounds_5 ∅ x = zero_2 :=
  funext fun t => by rw [eval_finset_sum_valuation_height_bounds_5, nonzero_eval_subtype.step_function_index_renaming_agreement, Finset.sup_empty, Finset.inf_empty]
theorem sup_inf_insert_eq_add {J : Type} [DecidableEq J] (s : Finset J) (j : J) (x : J → path_x N) :
    eval_finset_sum_valuation_height_bounds_5 (insert j s) x = (x j).add (eval_finset_sum_valuation_height_bounds_5 s x) := by
  funext t
  simp only [eval_finset_sum_valuation_height_bounds_5, add, Finset.sup_insert, Finset.inf_insert]
  split_ifs <;> rfl
private theorem pairwise_disjoint_insert_biUnion {J : Type} [DecidableEq J] {s : Finset J} {j : J} {A : J → Finset N}
    (hj : j ∉ s) (hd : ((insert j s : Finset J) : Set J).PairwiseDisjoint A) : Disjoint (A j) (s.biUnion A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun _ hi =>
    hd (Finset.mem_insert_self j s) (Finset.mem_insert_of_mem hi) fun e => hj (e ▸ hi)
theorem sup_inf_support_union {J : Type} (s : Finset J) (x : J → path_x N) (A : J → Finset N) (h : ∀ j ∈ s, (x j).is_valid_path (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (eval_finset_sum_valuation_height_bounds_5 s x).is_valid_path (s.biUnion A) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact sup_inf_empty_eq_zero x ▸ is_mono
  | insert j s hj ih =>
    rw [sup_inf_insert_eq_add, Finset.biUnion_insert]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) (hd.subset (Finset.subset_insert j s)))
      (pairwise_disjoint_insert_biUnion hj hd)
private theorem sup_inf_congr {J : Type} {s : Finset J} {x y : J → path_x N} (h : ∀ j ∈ s, x j = y j) :
    eval_finset_sum_valuation_height_bounds_5 s x = eval_finset_sum_valuation_height_bounds_5 s y := by
  funext t
  rw [eval_finset_sum_valuation_height_bounds_5, eval_finset_sum_valuation_height_bounds_5, Finset.sup_congr rfl fun j hj => congrFun (h j hj) t,
    Finset.inf_congr rfl fun j hj => congrFun (h j hj) t]
private theorem finset_sum_const {J : Type} (s : Finset J) : eval_finset_sum_valuation_height_bounds_5 s (fun _ => (zero_2 : path_x N)) = zero_2 := by
  funext t
  simp only [eval_finset_sum_valuation_height_bounds_5, nonzero_eval_subtype.step_function_index_renaming_agreement]
  split_ifs
  exacts [Finset.sup_bot s, Finset.inf_top s]
private theorem finsum_apply_eq {J : Type} (s : Finset J) (x : J → path_x N) {ξ : ℝ} (hξ : 0 < ξ) :
    eval_finset_sum_valuation_height_bounds_5 s (fun j => (x j).loc_scale ξ) = (eval_finset_sum_valuation_height_bounds_5 s x).loc_scale ξ := by
  funext t
  simp only [eval_finset_sum_valuation_height_bounds_5, loc_scale, adapted_process_renaming.div_pos_iff_nonpos hξ]
private theorem finset_sum_add_distributive {J : Type} (s : Finset J) (x y : J → path_x N) :
    eval_finset_sum_valuation_height_bounds_5 s (fun j => (x j).add (y j)) = (eval_finset_sum_valuation_height_bounds_5 s x).add (eval_finset_sum_valuation_height_bounds_5 s y) := by
  funext t
  simp only [eval_finset_sum_valuation_height_bounds_5, add]
  split_ifs
  exacts [Finset.sup_sup, Finset.inf_inf]
private theorem scale_commute (ξ index_map_x : ℝ) (x : path_x N) : (x.loc_scale index_map_x).loc_scale ξ = (x.loc_scale ξ).loc_scale index_map_x := by
  rw [scale_scale_mul, scale_scale_mul, mul_comm]
private theorem finset_sum_move_renames {J : Type} (s : Finset J) (A : J → Finset N)
    (hd : (s : Set J).PairwiseDisjoint A) (g : J → Equiv.Perm (coordinate_function_space N)) (hg : ∀ j ∈ s, Renaming (g j) (A j)) :
    ∃ g', Renaming g' (s.biUnion A) ∧ ∀ x : J → path_x N, (∀ j ∈ s, (x j).is_valid_path (A j)) →
      eval_finset_sum_valuation_height_bounds_5 s (fun j => (x j).move (g j)) = (eval_finset_sum_valuation_height_bounds_5 s x).move g' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.one_2 _, fun x _ => by rw [sup_inf_empty_eq_zero, sup_inf_empty_eq_zero, move_one_eq_id_alt]⟩
  | insert j s hj ih =>
    have hds := hd.subset (Finset.subset_insert j s)
    have hdj := pairwise_disjoint_insert_biUnion hj hd
    have h_gj_eq_zero := hg j (Finset.mem_insert_self j s)
    obtain ⟨g', hg', hx⟩ := ih hds fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.biUnion_insert]
    refine ⟨g j * g', (h_gj_eq_zero.mono Finset.subset_union_left).mul (hg'.mono Finset.subset_union_right), fun x h => ?_⟩
    have hs : ∀ i ∈ s, (x i).is_valid_path (A i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h_prod_bound := (sup_inf_support_union s x A hs hds).move hg'.perm_moves_index_set.1 hg'.perm_moves_index_set.2
    rw [sup_inf_insert_eq_add, sup_inf_insert_eq_add, hx x hs, move_mul, move_add, move_add,
      (h j (Finset.mem_insert_self j s)).move_disjoint_support_trivial hg' hdj.symm, h_prod_bound.move_disjoint_support_trivial h_gj_eq_zero hdj]

end path_x

structure closed_property (Q : path_x N → Prop) : Prop where
  plus : ∀ {x}, Q x → x.exact_normal_structure
  zero : Q path_x.zero_2
  scale : ∀ {x} {ξ : ℝ}, Q x → 0 < ξ → Q (x.loc_scale ξ)
  add : ∀ {x x' I I'}, Q x → Q x' → x.is_valid_path I → x'.is_valid_path I' → Disjoint I I' → Q (x.add x')
  move : ∀ {x g}, Q x → is_renaming_perm g → Q (x.move g)
theorem is_closed_entropy_decomposition_determinant_2 : closed_property (path_x.chain_of_boxes : path_x N → Prop) := by
  refine ⟨And.left, path_x.F_preserves_property_admissible_path_inner_product (I := ∅) le_top, fun h hξ => ⟨h.1.imp fun _ h => h.loc_scale hξ, fun t ht => ?_⟩,
    fun hx hx' h h' hd => ⟨⟨_, h.add h' hd⟩, fun t ht => ?_⟩, fun h hg => ⟨h.1.move hg, fun t ht => ?_⟩⟩
  · exact h.2 _ ((adapted_process_renaming.div_pos_iff_nonpos hξ).2 ht)
  · rw [path_x.add, ite_eq_left ht, hx.2 t ht, hx'.2 t ht, sup_idem]
  · rw [path_x.move, h.2 t ht, adapted_process_renaming.bot_move_eq_bot_adapted_process_renaming]
theorem is_closed_entropy_decomposition_determinant_3 : closed_property (path_x.exact_normal_structure : path_x N → Prop) :=
  ⟨id, ⟨∅, path_x.is_mono⟩, fun h hξ => h.imp fun _ h => h.loc_scale hξ, fun _ _ h h' hd => ⟨_, h.add h' hd⟩,
    fun h hg => h.move hg⟩

namespace path_x
variable {I : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_x pair_index_type_entropy_decomposition_determinant}
def list_sum_admissible_path_inner_product (l : List (path_x pair_index_type_entropy_decomposition_determinant)) : path_x pair_index_type_entropy_decomposition_determinant := l.foldr path_x.add path_x.zero_2
theorem list_sum_eq_finset_sum_admissible_path_inner_product {n : ℕ} (x : Fin n → path_x pair_index_type_entropy_decomposition_determinant) : list_sum_admissible_path_inner_product (List.ofFn x) = eval_finset_sum_valuation_height_bounds_5 Finset.univ x := by
  induction n with
  | zero => exact (sup_inf_empty_eq_zero x).symm
  | succ n ih =>
    rw [List.ofFn_succ, list_sum_admissible_path_inner_product, List.foldr_cons, ← list_sum_admissible_path_inner_product, ih, Fin.univ_succ]
    funext t
    simp only [eval_finset_sum_valuation_height_bounds_5, add, Finset.sup_cons, Finset.inf_cons, Finset.sup_map, Finset.inf_map]
    split_ifs <;> rfl
theorem is_valid_path.indicator_embed (h : x.is_valid_path I) (c : ℕ) : (x.indicator_embed c).is_valid_path (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift c)) := by
  obtain ⟨g, h₁, h₂, hg⟩ := exists_move_preserving_setoids c I
  exact hg x h ▸ h.move h₁ h₂
theorem extract_zero_is_zero_admissible_path_inner_product (c : ℕ) : (zero_2 : path_x pair_index_type_entropy_decomposition_determinant).indicator_embed c = zero_2 := by
  obtain ⟨g, -, -, hg⟩ := exists_move_preserving_setoids c ∅
  rw [hg _ is_mono, move_zero_eq_zero]
theorem extract_commutes_with_scale (c : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (x : path_x pair_index_type_entropy_decomposition_determinant) : (x.loc_scale ξ).indicator_embed c = (x.indicator_embed c).loc_scale ξ := by
  funext t
  simp only [indicator_embed, loc_scale, adapted_process_renaming.div_pos_iff_nonpos hξ]
theorem extract_add_distributive (c : ℕ) {I' : Finset pair_index_type_entropy_decomposition_determinant} (h : x.is_valid_path I) (h' : x'.is_valid_path I') (hd : Disjoint I I') :
    (x.add x').indicator_embed c = (x.indicator_embed c).add (x'.indicator_embed c) := by
  obtain ⟨g, -, -, hg⟩ := exists_move_preserving_setoids c (I ∪ I')
  rw [hg _ (h.add h' hd), hg _ (h.support_monotone_admissible_path_inner_product Finset.subset_union_left),
    hg _ (h'.support_monotone_admissible_path_inner_product Finset.subset_union_right), move_add]
end path_x

structure decomposition_data_entropy_decomposition_determinant (m : ℕ) where
  I : Fin m → Finset pair_index_type_entropy_decomposition_determinant
  disjoint_spans_preserved : Pairwise fun j j' => Disjoint (I j) (I j')
  q : Fin m → ℕ
  pos : ∀ j, 0 < q j
  g : ∀ j, Fin (q j) → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant
  I' : ∀ j, Fin (q j) → Finset pair_index_type_entropy_decomposition_determinant
  sieve_swap_invariance : ∀ j k, tree_node_tree_pullback_submodule.move (g j k).1 (submodule_family_from_aux (I j)) = submodule_family_from_aux (I' j k)
  h_move_eq : ∀ j k, tree_node_tree_pullback_submodule.move (g j k).1 (sqrt_2 (I j)) = sqrt_2 (I' j k)
  places_coprime : Pairwise fun a b : Σ j, Fin (q j) => Disjoint (I' a.1 a.2) (I' b.1 b.2)

def decomposition_data_entropy_decomposition_determinant.pow {m : ℕ} (c : decomposition_data_entropy_decomposition_determinant m) (x : Fin m → path_x pair_index_type_entropy_decomposition_determinant) : path_x pair_index_type_entropy_decomposition_determinant :=
  path_x.list_sum_admissible_path_inner_product (List.ofFn fun j =>
    (path_x.list_sum_admissible_path_inner_product (List.ofFn fun k => (x j).move (c.g j k).1)).loc_scale (1 / √(c.q j)))

namespace decomposition_data_entropy_decomposition_determinant
variable {m : ℕ} (c : decomposition_data_entropy_decomposition_determinant m) {x : Fin m → path_x pair_index_type_entropy_decomposition_determinant}
private theorem sqrt_coeff_positive (j : Fin m) : 0 < 1 / √(c.q j : ℝ) :=
  one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))
theorem pow_and_list_preserve_property (h : ∀ j, (x j).is_valid_path (c.I j)) : (c.pow x).exact_normal_structure ∧ (path_x.list_sum_admissible_path_inner_product (List.ofFn x)).exact_normal_structure := by
  simp only [pow, path_x.list_sum_eq_finset_sum_admissible_path_inner_product]
  refine ⟨⟨_, path_x.sup_inf_support_union _ _ (fun j => Finset.univ.biUnion (c.I' j)) (fun j _ => ?_) fun j _ j' _ ne => ?_⟩,
    ⟨_, path_x.sup_inf_support_union _ _ c.I (fun j _ => h j) fun _ _ _ _ ne => c.disjoint_spans_preserved ne⟩⟩
  · refine (path_x.sup_inf_support_union _ _ _ (fun k _ => (h j).move (c.sieve_swap_invariance j k) (c.h_move_eq j k)) fun k _ k' _ ne => ?_).loc_scale
      (c.sqrt_coeff_positive j)
    exact c.places_coprime (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e => ne (by simpa using e)
  · refine (Finset.disjoint_biUnion_left _ _ _).2 fun k _ => (Finset.disjoint_biUnion_right _ _ _).2 fun k' _ => ?_
    exact c.places_coprime (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e => ne (congrArg Sigma.fst e)
theorem scaling_commutes_with_pow_and_list {ξ : ℝ} (hξ : 0 < ξ) (x : Fin m → path_x pair_index_type_entropy_decomposition_determinant) :
    c.pow (fun j => (x j).loc_scale ξ) = (c.pow x).loc_scale ξ ∧
      path_x.list_sum_admissible_path_inner_product (List.ofFn fun j => (x j).loc_scale ξ) = (path_x.list_sum_admissible_path_inner_product (List.ofFn x)).loc_scale ξ := by
  simp only [pow, path_x.list_sum_eq_finset_sum_admissible_path_inner_product, path_x.move_commutes_with_scaling, path_x.finsum_apply_eq _ _ hξ, path_x.scale_commute _ ξ, and_self]
theorem constant_map_is_identity : c.pow (fun _ => path_x.zero_2) = path_x.zero_2 ∧
    path_x.list_sum_admissible_path_inner_product (List.ofFn fun _ : Fin m => path_x.zero_2) = path_x.zero_2 := by
  simp only [pow, path_x.list_sum_eq_finset_sum_admissible_path_inner_product, path_x.move_zero_eq_zero, path_x.finset_sum_const, path_x.scale_zero_is_zero (c.sqrt_coeff_positive _),
    and_self]
end decomposition_data_entropy_decomposition_determinant

structure weighted_finset_structure where
  s : Finset ℕ
  w : ℕ → ℝ
  pos : ∀ c ∈ s, 0 < w c
  sq : ∑ c ∈ s, w c ^ 2 = 1

namespace weighted_finset_structure
variable (W : weighted_finset_structure) {I I' : Finset pair_index_type_entropy_decomposition_determinant} {x x' : path_x pair_index_type_entropy_decomposition_determinant}
def frame_sum (x : path_x pair_index_type_entropy_decomposition_determinant) : path_x pair_index_type_entropy_decomposition_determinant := path_x.eval_finset_sum_valuation_height_bounds_5 W.s fun c => (x.indicator_embed c).loc_scale (W.w c)
def identity_basis (I : Finset pair_index_type_entropy_decomposition_determinant) : Finset pair_index_type_entropy_decomposition_determinant := W.s.biUnion fun c => I.image (pair_index_type_entropy_decomposition_determinant.pair_shift c)
private theorem expanded_sets_pairwise_disjoint (I : Finset pair_index_type_entropy_decomposition_determinant) :
    (W.s : Set ℕ).PairwiseDisjoint fun c => I.image (pair_index_type_entropy_decomposition_determinant.pair_shift c) := fun c _ c' _ ne => by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨b, -, e⟩ := Finset.mem_image.1 hn'
  exact ne (pair_index_type_entropy_decomposition_determinant.pair_shift_injective e).1.symm
theorem frame_sum_support (h : x.is_valid_path I) : (W.frame_sum x).is_valid_path (W.identity_basis I) :=
  path_x.sup_inf_support_union _ _ _ (fun c hc => (h.indicator_embed c).loc_scale (W.pos c hc)) (W.expanded_sets_pairwise_disjoint I)
theorem image_disjoint (h : Disjoint I I') : Disjoint (W.identity_basis I) (W.identity_basis I') := by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  simp only [identity_basis, Finset.mem_biUnion, Finset.mem_image] at hn hn'
  obtain ⟨c, -, a, ha, rfl⟩ := hn
  obtain ⟨c', -, b, hb, e⟩ := hn'
  exact Finset.disjoint_left.1 h ha ((pair_index_type_entropy_decomposition_determinant.pair_shift_injective e).2 ▸ hb)
theorem weighted_identity_is_identity : W.frame_sum path_x.zero_2 = path_x.zero_2 :=
  (path_x.sup_inf_congr fun c hc => by rw [path_x.extract_zero_is_zero_admissible_path_inner_product, path_x.scale_zero_is_zero (W.pos c hc)]).trans
    (path_x.finset_sum_const W.s)
theorem weighted_commutes_with_scaling {ξ : ℝ} (hξ : 0 < ξ) (x : path_x pair_index_type_entropy_decomposition_determinant) : W.frame_sum (x.loc_scale ξ) = (W.frame_sum x).loc_scale ξ :=
  (path_x.sup_inf_congr fun c _ => by rw [path_x.extract_commutes_with_scale c hξ, path_x.scale_commute]).trans (path_x.finsum_apply_eq W.s _ hξ)
theorem weighted_additive_on_disjoint_supports (h : x.is_valid_path I) (h' : x'.is_valid_path I') (hd : Disjoint I I') :
    W.frame_sum (x.add x') = (W.frame_sum x).add (W.frame_sum x') :=
  (path_x.sup_inf_congr fun c hc => by rw [path_x.extract_add_distributive c h h' hd, path_x.scale_add_distributive (W.pos c hc)]).trans
    (path_x.finset_sum_add_distributive W.s _ _)
theorem weighted_commutes_with_renaming {g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)} (hg : Renaming g I) :
    ∃ g', is_renaming_perm g' ∧ ∀ x : path_x pair_index_type_entropy_decomposition_determinant, x.is_valid_path I → W.frame_sum (x.move g) = (W.frame_sum x).move g' := by
  choose r h₁ h₂ hr using fun c => exists_move_preserving_setoids c I
  obtain ⟨g', hg', hsum⟩ := path_x.finset_sum_move_renames W.s _ (W.expanded_sets_pairwise_disjoint I)
    (fun c => (r c).1 * g * (r c).1⁻¹) fun c _ => adapted_process_renaming.rename_conjugate hg (h₁ c) (h₂ c)
  refine ⟨g', ⟨_, hg'⟩, fun x hx => ?_⟩
  rw [frame_sum, frame_sum, ← hsum _ fun c hc => (hx.indicator_embed c).loc_scale (W.pos c hc)]
  refine path_x.sup_inf_congr fun c _ => ?_
  rw [path_x.move_commutes_with_scaling, hr c _ (hx.move hg.perm_moves_index_set.1 hg.perm_moves_index_set.2), hr c x hx, ← path_x.move_mul,
    ← path_x.move_mul, inv_mul_cancel_right]
end weighted_finset_structure

end entropy_decomposition_determinant
