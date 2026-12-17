module
public import Proofs.finset_update_restriction

@[expose] public section

open Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.adapted_process_renaming
open nonzero_eval_subtype path_x

structure step_function_structure_orthogonal_pair_lattice_steps {α : Type*} (f : ℝ → α) : Prop where
  finite : (Set.range f).Finite
  left : ∀ t, ∀ᶠ s in 𝓝[≤] t, f s = f t

namespace step_function_structure_orthogonal_pair_lattice_steps
variable {α β γ : Type*} {f : ℝ → α} {g : ℝ → β}

theorem const (a : α) : step_function_structure_orthogonal_pair_lattice_steps fun _ : ℝ => a :=
  ⟨(Set.finite_singleton a).subset Set.range_const_subset, fun _ => .of_forall fun _ => rfl⟩

theorem map₂ (hf : step_function_structure_orthogonal_pair_lattice_steps f) (hg : step_function_structure_orthogonal_pair_lattice_steps g) (φ : α → β → γ) : step_function_structure_orthogonal_pair_lattice_steps fun t => φ (f t) (g t) :=
  ⟨(hf.finite.image2 φ hg.finite).subset
      (Set.range_subset_iff.2 fun t => Set.mem_image2_of_mem ⟨t, rfl⟩ ⟨t, rfl⟩),
    fun t => ((hf.left t).and (hg.left t)).mono fun s h => by rw [h.1, h.2]⟩

theorem map (hf : step_function_structure_orthogonal_pair_lattice_steps f) (φ : α → γ) : step_function_structure_orthogonal_pair_lattice_steps fun t => φ (f t) :=
  hf.map₂ (const ()) fun a _ => φ a

theorem predicate_monotone_in_radius_v2 (c : ℝ) : step_function_structure_orthogonal_pair_lattice_steps fun t : ℝ => t ≤ c := by
  refine ⟨Set.toFinite _, fun t => ?_⟩
  rcases le_or_gt t c with h | h
  · exact eventually_nhdsWithin_of_forall fun s hs => propext (iff_of_true (le_trans hs h) h)
  · exact eventually_nhdsWithin_of_eventually_nhds ((lt_mem_nhds h).mono fun s hs =>
      propext (iff_of_false (not_le.2 hs) (not_le.2 h)))

theorem ite_bound {f' : ℝ → α} (hf : step_function_structure_orthogonal_pair_lattice_steps f) (hf' : step_function_structure_orthogonal_pair_lattice_steps f') (c : ℝ) : step_function_structure_orthogonal_pair_lattice_steps fun t => if t ≤ c then f t else f' t := by
  classical
  convert (predicate_monotone_in_radius_v2 c).map₂ (hf.map₂ hf' Prod.mk) fun b p => if b then p.1 else p.2

theorem comp (hf : step_function_structure_orthogonal_pair_lattice_steps f) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) : step_function_structure_orthogonal_pair_lattice_steps fun t => f (φ t) :=
  ⟨hf.finite.subset (Set.range_comp_subset_range φ f), fun t =>
    ((hc.continuousWithinAt.tendsto_nhdsWithin fun _ hs => hm hs :
      Tendsto φ (𝓝[≤] t) (𝓝[≤] (φ t))).eventually (hf.left (φ t)))⟩

theorem left_locally_constant (hf : step_function_structure_orthogonal_pair_lattice_steps f) (t : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, f s = f t := by
  obtain ⟨l, hl, h⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 (hf.left t)
  exact ⟨t - l, sub_pos.2 hl, fun s hs => h (by rwa [sub_sub_cancel] at hs)⟩

end step_function_structure_orthogonal_pair_lattice_steps

set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {I I' : Finset N} {x x' : path_x N} {Y Y' : ℝ → tree_node_tree_pullback_submodule N}

theorem step_function_is (h : x.is_valid_path I) : step_function_structure_orthogonal_pair_lattice_steps x :=
  ⟨h.finite, fun t => by
    obtain ⟨ε, hε, hs⟩ := h.left t
    exact mem_nhdsLE_iff_exists_Ioc_subset.2 ⟨t - ε, sub_lt_self t hε, hs⟩⟩

structure simple_adapted_process (I : Finset N) (Y : ℝ → tree_node_tree_pullback_submodule N) : Prop where
  iterative_join : step_function_structure_orthogonal_pair_lattice_steps Y
  mono : Monotone Y
  on : ∀ t, (Y t).is_pull_family I
  low : ∃ t, Y t ≤ submodule_family_from_aux I
  high : ∃ t, Y t = ⊤

def restrict_to_finite_set (I : Finset N) (Y : ℝ → tree_node_tree_pullback_submodule N) : path_x N := fun t => if t ≤ 0 then Y t ⊓ identity_lift_in_equivalence_class I else Y t

private theorem step_support_preserved (h : step_function_structure_orthogonal_pair_lattice_steps Y) : step_function_structure_orthogonal_pair_lattice_steps (restrict_to_finite_set I Y) :=
  step_function_structure_orthogonal_pair_lattice_steps.ite_bound (h.map (· ⊓ identity_lift_in_equivalence_class I)) h 0

theorem adapted_2 (x : path_x N) (I : Finset N) (t : ℝ) : (x.mv_coeff_divisibility I t).is_pull_family I := le_sup_right

theorem step_eval_at_index (h : ∀ t, (Y t).is_pull_family I) : (restrict_to_finite_set I Y).mv_coeff_divisibility I = Y := by
  funext t
  simp only [path_x.mv_coeff_divisibility, restrict_to_finite_set]
  split_ifs
  exacts [complement_decomposition (h t), sup_eq_left.2 (h t)]

theorem step_of_eval_eq_self (h : x.is_valid_path I) : restrict_to_finite_set I (x.mv_coeff_divisibility I) = x := by
  funext t
  simp only [restrict_to_finite_set]
  split_ifs with ht
  exacts [(h.neg t ht).symm, sup_eq_left.2 (h.pos t (not_le.1 ht))]

theorem step_of_eval_is_monotone (h : x.is_valid_path I) : simple_adapted_process I (x.mv_coeff_divisibility I) where
  iterative_join := (step_function_is h).map (· ⊔ submodule_family_from_aux I)
  mono _ _ hst := sup_le_sup_right (h.mono hst) _
  on := adapted_2 x I
  low := h.low.imp fun t ht => show x t ⊔ submodule_family_from_aux I ≤ submodule_family_from_aux I by rw [ht, bot_sup_eq]
  high := h.high.imp fun t ht => show x t ⊔ submodule_family_from_aux I = ⊤ by rw [ht, top_sup_eq]

theorem simple_adapted_process.step_eval_is_monotone (h : simple_adapted_process I Y) : (restrict_to_finite_set I Y).is_valid_path I where
  mono s t hst := by
    simp only [restrict_to_finite_set]
    split_ifs with hs ht ht
    exacts [inf_le_inf_right _ (h.mono hst), inf_le_left.trans (h.mono hst),
      absurd (hst.trans ht) hs, h.mono hst]
  finite := (step_support_preserved h.iterative_join).finite
  left := (step_support_preserved h.iterative_join).left_locally_constant
  low := h.low.elim fun t ht => ⟨min t 0, by
    simpa only [restrict_to_finite_set, ite_eq_left (min_le_right t 0)] using
      sub_agreement_disjoint_complement ((h.mono (min_le_left t 0)).trans ht)⟩
  high := h.high.elim fun t ht => ⟨max t 1, by
    simpa only [restrict_to_finite_set, ite_eq_right (not_le.2 (one_pos.trans_le (le_max_right t 1)))] using
      top_unique (ht.ge.trans (h.mono (le_max_left t 1)))⟩
  pos t ht := by simpa only [restrict_to_finite_set, ite_eq_right (not_le.2 ht)] using h.on t
  neg t ht := by simp only [step_eval_at_index h.on, restrict_to_finite_set, ite_eq_left ht]

theorem simple_adapted_process.comp (h : simple_adapted_process I Y) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) (hs : φ.Surjective) :
    simple_adapted_process I fun t => Y (φ t) where
  iterative_join := h.iterative_join.comp hc hm
  mono := h.mono.comp hm
  on t := h.on (φ t)
  low := hs.exists.1 h.low
  high := hs.exists.1 h.high

theorem simple_adapted_process.good_map_inter (h : simple_adapted_process I Y) (h' : simple_adapted_process I' Y') : simple_adapted_process (I ∪ I') fun t => Y t ⊓ Y' t where
  iterative_join := h.iterative_join.map₂ h'.iterative_join (· ⊓ ·)
  mono _ _ hst := inf_le_inf (h.mono hst) (h'.mono hst)
  on t := rename_inf_union (h.on t) (h'.on t)
  low := h.low.elim fun t ht => h'.low.elim fun t' ht' =>
    ⟨min t t', (inf_le_inf ((h.mono (min_le_left t t')).trans ht)
      ((h'.mono (min_le_right t t')).trans ht')).trans fun _ _ e =>
      agree_on_set_iff.2 fun n hn => (Finset.mem_union.1 hn).elim (agree_on_set_iff.1 e.1 n) (agree_on_set_iff.1 e.2 n)⟩
  high := h.high.elim fun t ht => h'.high.elim fun t' ht' => ⟨max t t', by
    rw [top_unique (ht.ge.trans (h.mono (le_max_left t t'))),
      top_unique (ht'.ge.trans (h'.mono (le_max_right t t'))), inf_top_eq]⟩

theorem step_interval_indicator {Z : tree_node_tree_pullback_submodule N} (h : Z.is_pull_family I) (a b : ℝ) (hab : a ≤ b) :
    simple_adapted_process I fun t => if t ≤ a then submodule_family_from_aux I else if t ≤ b then Z else ⊤ where
  iterative_join := (step_function_structure_orthogonal_pair_lattice_steps.const _).ite_bound ((step_function_structure_orthogonal_pair_lattice_steps.const _).ite_bound (step_function_structure_orthogonal_pair_lattice_steps.const _) b) a
  mono s t hst := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact h | exact le_top | linarith
  on t := show submodule_family_from_aux I ≤ _ by split_ifs; exacts [le_rfl, h, le_top]
  low := ⟨a, by rw [ite_eq_left le_rfl]⟩
  high := ⟨b + 1, by rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]⟩

theorem F_as_step_function (Z : tree_node_tree_pullback_submodule N) (I : Finset N) :
    F Z = restrict_to_finite_set I fun t => if t ≤ 0 then submodule_family_from_aux I else if t ≤ 1 then Z else ⊤ := by
  funext t
  simp only [path_x.F, restrict_to_finite_set]
  split_ifs <;> first | rfl | exact inf_complement_eq_bot.symm

theorem shifted_F_as_step_function (Z : tree_node_tree_pullback_submodule N) (I : Finset N) :
    transcendence_degree Z I = restrict_to_finite_set I fun t => if t ≤ -1 then submodule_family_from_aux I else if t ≤ 0 then Z else ⊤ := by
  funext t
  simp only [path_x.transcendence_degree, restrict_to_finite_set]
  split_ifs <;> first | rfl | exact inf_complement_eq_bot.symm | linarith

theorem lift_apply_x (ϱ : ℝ) (I : Finset N) (x : path_x N) : x.lift ϱ I = restrict_to_finite_set I fun t => x.mv_coeff_divisibility I (t - ϱ) :=
  rfl

theorem div_nonpos_iff_nonpos {ξ t : ℝ} (hξ : 0 < ξ) : t / ξ ≤ 0 ↔ t ≤ 0 := by
  rw [div_le_iff₀ hξ, zero_mul]

theorem step_scale_as_rescaled_step {ξ : ℝ} (hξ : 0 < ξ) : (restrict_to_finite_set I Y).scaling ξ = restrict_to_finite_set I fun t => Y (t / ξ) := by
  funext t
  simp only [path_x.scaling, restrict_to_finite_set, div_nonpos_iff_nonpos hξ]

theorem add_of_disjoint_steps (h : ∀ t, (Y t).is_pull_family I) (h' : ∀ t, (Y' t).is_pull_family I') (hd : Disjoint I I') :
    (restrict_to_finite_set I Y).add (restrict_to_finite_set I' Y') = restrict_to_finite_set (I ∪ I') fun t => Y t ⊓ Y' t := by
  funext t
  simp only [path_x.add, restrict_to_finite_set]
  split_ifs
  exacts [stable_disjoint_decomposition (h t) (h' t) hd, rfl]

theorem step_move_perm {g : Equiv.Perm (coordinate_function_space N)} (h : (identity_lift_in_equivalence_class I).move g = identity_lift_in_equivalence_class I') :
    (restrict_to_finite_set I Y).move g = restrict_to_finite_set I' fun t => (Y t).move g := by
  funext t
  simp only [path_x.move, restrict_to_finite_set]
  split_ifs
  exacts [by rw [← h]; exact (move_order_equiv g).map_inf _ _, rfl]

theorem simple_adapted_process.move (h : simple_adapted_process I Y) {g : Equiv.Perm (coordinate_function_space N)} (hg : (submodule_family_from_aux I).move g = submodule_family_from_aux I') :
    simple_adapted_process I' fun t => (Y t).move g where
  iterative_join := h.iterative_join.map (tree_node_tree_pullback_submodule.move g)
  mono := (move_monotone_index_renaming_agreement_3 g).comp h.mono
  on t := show submodule_family_from_aux I' ≤ _ by rw [← hg]; exact move_monotone_index_renaming_agreement_3 g (h.on t)
  low := h.low.imp fun t ht => by rw [← hg]; exact move_monotone_index_renaming_agreement_3 g ht
  high := h.high.imp fun t ht => by rw [ht, top_move_eq_top_adapted_process_renaming]

theorem add_on_disjoint_union (h : x.is_valid_path I) (h' : x'.is_valid_path I') (hd : Disjoint I I') :
    x.add x' = restrict_to_finite_set (I ∪ I') fun t => x.mv_coeff_divisibility I t ⊓ x'.mv_coeff_divisibility I' t :=
  by rw [← add_of_disjoint_steps (adapted_2 x I) (adapted_2 x' I') hd, step_of_eval_eq_self h, step_of_eval_eq_self h']

theorem supported_on_intersection (h : x.is_valid_path I) (h' : x.is_valid_path I') : x.is_valid_path (I ∩ I') :=
  { h with
    pos := fun t ht => stable_under_intersection (h.pos t ht) (h'.pos t ht)
    neg := fun t ht => by
      have b {J} (left_kernel_of_one_minus_eps : x.is_valid_path J) : stable_under_renaming J (x t) ∧ x t ≤ identity_lift_in_equivalence_class J := by
        rw [left_kernel_of_one_minus_eps.neg t ht]; exact ⟨stable_implies_restriction_property (adapted_2 x J t), inf_le_right⟩
      exact ((b h).1.convex_inter (b h').1).restriction_property_decomposition (le_complement_intersection (b h).2 (b h').2) }

end entropy_decomposition_determinant.adapted_process_renaming
