module

public import Proofs.finset_update_agreement

@[expose] public section

open Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.adapted_process_renaming
open theta_non_degenerate path_2

structure step_function_structure_orthogonal_pair_lattice_steps {α : Type*} (f : ℝ → α) : Prop where
  finite : (Set.range f).Finite
  left : ∀ t, ∀ᶠ s in 𝓝[≤] t, f s = f t

namespace step_function_structure_orthogonal_pair_lattice_steps
variable {α β γ : Type*} {f : ℝ → α} {g : ℝ → β}

theorem const (a : α) : step_function_structure_orthogonal_pair_lattice_steps fun _ : ℝ => a :=
  ⟨(Set.finite_singleton a).subset (by rintro _ ⟨_, rfl⟩; rfl), fun _ => .of_forall fun _ => rfl⟩

theorem map₂ (hf : step_function_structure_orthogonal_pair_lattice_steps f) (hg : step_function_structure_orthogonal_pair_lattice_steps g) (φ : α → β → γ) : step_function_structure_orthogonal_pair_lattice_steps fun t => φ (f t) (g t) where
  finite := (hf.finite.image2 φ hg.finite).subset (by
    rintro _ ⟨t, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, _, ⟨t, rfl⟩, rfl⟩)
  left t := by
    filter_upwards [hf.left t, hg.left t] with s h₁ h₂
    rw [h₁, h₂]

theorem map (hf : step_function_structure_orthogonal_pair_lattice_steps f) (φ : α → γ) : step_function_structure_orthogonal_pair_lattice_steps fun t => φ (f t) := hf.map₂ hf fun a _ => φ a

theorem step_indicator_diff_orthogonal_pair_lattice_steps (c : ℝ) : step_function_structure_orthogonal_pair_lattice_steps fun t : ℝ => t ≤ c where
  finite := Set.toFinite _
  left t := by
    rcases le_or_gt t c with h | h
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ t)
      exact propext (iff_of_true (hs.trans h) h)
    · filter_upwards [Ioc_mem_nhdsLE h] with s hs
      exact propext (iff_of_false hs.1.not_ge h.not_ge)

theorem computable_if_computable_function_closure_5 {f' : ℝ → α} (hf : step_function_structure_orthogonal_pair_lattice_steps f) (hf' : step_function_structure_orthogonal_pair_lattice_steps f') (c : ℝ) : step_function_structure_orthogonal_pair_lattice_steps fun t => if t ≤ c then f t else f' t := by
  classical
  convert (step_indicator_diff_orthogonal_pair_lattice_steps c).map₂ (hf.map₂ hf' Prod.mk) fun p z => if p then z.1 else z.2

theorem comp (hf : step_function_structure_orthogonal_pair_lattice_steps f) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) : step_function_structure_orthogonal_pair_lattice_steps fun t => f (φ t) where
  finite := hf.finite.subset (Set.range_comp_subset_range φ f)
  left t :=
    have maps : Set.MapsTo φ (Set.Iic t) (Set.Iic (φ t)) := fun _ hs => hm hs
    (hc.continuousWithinAt.tendsto_nhdsWithin maps).eventually (hf.left (φ t))

theorem step_function_locally_constant_step_function_properties_2 (hf : step_function_structure_orthogonal_pair_lattice_steps f) (t : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, f s = f t := by
  obtain ⟨l, hl, h⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 (hf.left t)
  exact ⟨t - l, sub_pos.2 hl, fun s hs => h (by simpa using hs)⟩

end step_function_structure_orthogonal_pair_lattice_steps

set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {I I' : Finset N} {x x' : path_2 N} {Y Y' : ℝ → tree_node_tree_pullback_submodule N}

theorem adapted_step_function (h : x.is_valid_path I) : step_function_structure_orthogonal_pair_lattice_steps x where
  finite := h.finite
  left t := by
    obtain ⟨ε, hε, h⟩ := h.left t
    filter_upwards [Ioc_mem_nhdsLE (sub_lt_self t hε)] with s hs using h s hs

structure simple_adapted_process (I : Finset N) (Y : ℝ → tree_node_tree_pullback_submodule N) : Prop where
  iterative_join : step_function_structure_orthogonal_pair_lattice_steps Y
  mono : Monotone Y
  on : ∀ t, (Y t).is_pull_family I
  low : ∃ t, Y t ≤ submodule_family_from_aux I
  high : ∃ t, Y t = ⊤

def restrict_to_finite_set (I : Finset N) (Y : ℝ → tree_node_tree_pullback_submodule N) : path_2 N := fun t => if t ≤ 0 then Y t ⊓ sqrt_2 I else Y t

theorem adapted_2 (x : path_2 N) (I : Finset N) (t : ℝ) : (x.mv_to_adjoin I t).is_pull_family I := le_sup_right

theorem restrict_to_finite_set_id (h : ∀ t, (Y t).is_pull_family I) : (restrict_to_finite_set I Y).mv_to_adjoin I = Y := by
  funext t
  rw [path_2.mv_to_adjoin, restrict_to_finite_set]
  split_ifs
  exacts [rename_decomp_eq (h t), sup_eq_left.2 (h t)]

theorem restrict_adapted_roundtrip (h : x.is_valid_path I) : restrict_to_finite_set I (x.mv_to_adjoin I) = x := by
  funext t
  rw [restrict_to_finite_set]
  split_ifs with ht
  exacts [(h.neg t ht).symm, sup_eq_left.2 (h.pos t (not_le.1 ht))]

theorem adapted_implies_simple_adapted (h : x.is_valid_path I) : simple_adapted_process I (x.mv_to_adjoin I) where
  iterative_join := (adapted_step_function h).map (· ⊔ submodule_family_from_aux I)
  mono _ _ st := sup_le_sup_right (h.mono st) _
  on := adapted_2 x I
  low := h.low.imp fun t ht => by rw [path_2.mv_to_adjoin, ht, bot_sup_eq]
  high := h.high.imp fun t ht => by rw [path_2.mv_to_adjoin, ht, top_sup_eq]

theorem simple_adapted_process.simple_adapted_is_adapted (h : simple_adapted_process I Y) : (restrict_to_finite_set I Y).is_valid_path I := by
  have iterative_join : step_function_structure_orthogonal_pair_lattice_steps (restrict_to_finite_set I Y) := (h.iterative_join.map (· ⊓ sqrt_2 I)).computable_if_computable_function_closure_5 h.iterative_join 0
  refine ⟨fun s t st => ?_, iterative_join.finite, iterative_join.step_function_locally_constant_step_function_properties_2, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [restrict_to_finite_set, restrict_to_finite_set]
    split_ifs with hs ht ht
    exacts [inf_le_inf_right _ (h.mono st), inf_le_left.trans (h.mono st), absurd (st.trans ht) hs, h.mono st]
  · obtain ⟨t, ht⟩ := h.low
    exact ⟨min t 0, (ite_eq_left (min_le_right _ _)).trans (sub_agreement_disjoint_complement ((h.mono (min_le_left _ _)).trans ht))⟩
  · obtain ⟨t, ht⟩ := h.high
    exact ⟨max t 1, (ite_eq_right (zero_lt_one.trans_le (le_max_right _ _)).not_ge).trans
      (top_le_iff.1 (ht.ge.trans (h.mono (le_max_left _ _))))⟩
  · rw [restrict_to_finite_set, ite_eq_right ht.not_ge]
    exact h.on t
  · rw [restrict_to_finite_set_id h.on, restrict_to_finite_set, ite_eq_left ht]

theorem simple_adapted_process.comp (h : simple_adapted_process I Y) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) (hs : φ.Surjective) :
    simple_adapted_process I fun t => Y (φ t) :=
  ⟨h.iterative_join.comp hc hm, h.mono.comp hm, fun _ => h.on _, hs.exists.1 h.low, hs.exists.1 h.high⟩

theorem simple_adapted_process.combine_x (h : simple_adapted_process I Y) (h' : simple_adapted_process I' Y') : simple_adapted_process (I ∪ I') fun t => Y t ⊓ Y' t where
  iterative_join := h.iterative_join.map₂ h'.iterative_join (· ⊓ ·)
  mono := h.mono.inf h'.mono
  on t := rename_inf_union (h.on t) (h'.on t)
  low := by
    obtain ⟨t, ht⟩ := h.low
    obtain ⟨t', ht'⟩ := h'.low
    refine ⟨min t t', fun a b e => agrees_on_finset_iff.2 fun n hn => ?_⟩
    rcases Finset.mem_union.1 hn with hn | hn
    exacts [agrees_on_finset_iff.1 (ht (h.mono (min_le_left _ _) e.1)) n hn,
      agrees_on_finset_iff.1 (ht' (h'.mono (min_le_right _ _) e.2)) n hn]
  high := by
    obtain ⟨t, ht⟩ := h.high
    obtain ⟨t', ht'⟩ := h'.high
    exact ⟨max t t', top_le_iff.1 (le_inf (ht.ge.trans (h.mono (le_max_left _ _)))
      (ht'.ge.trans (h'.mono (le_max_right _ _))))⟩

theorem elementary_simple_adapted {Z : tree_node_tree_pullback_submodule N} (h : Z.is_pull_family I) (a b : ℝ) (hab : a ≤ b) :
    simple_adapted_process I fun t => if t ≤ a then submodule_family_from_aux I else if t ≤ b then Z else ⊤ where
  iterative_join := (step_function_structure_orthogonal_pair_lattice_steps.const _).computable_if_computable_function_closure_5 ((step_function_structure_orthogonal_pair_lattice_steps.const _).computable_if_computable_function_closure_5 (step_function_structure_orthogonal_pair_lattice_steps.const _) b) a
  mono s t st := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | exact h | (exfalso; linarith)
  on t := by
    split_ifs
    exacts [le_rfl, h, le_top]
  low := ⟨a, (ite_eq_left le_rfl).le⟩
  high := ⟨b + 1, by rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]⟩

theorem F_eq_via_subtype (Z : tree_node_tree_pullback_submodule N) (I : Finset N) :
    F Z = restrict_to_finite_set I fun t => if t ≤ 0 then submodule_family_from_aux I else if t ≤ 1 then Z else ⊤ := by
  funext t
  rw [F, restrict_to_finite_set]
  split_ifs
  exacts [agreement_relations_complementary.symm, rfl, rfl]

theorem decomposition_adapted_process_renaming (Z : tree_node_tree_pullback_submodule N) (I : Finset N) :
    transcendence_degree Z I = restrict_to_finite_set I fun t => if t ≤ -1 then submodule_family_from_aux I else if t ≤ 0 then Z else ⊤ := by
  funext t
  rw [transcendence_degree, restrict_to_finite_set]
  split_ifs
  exacts [agreement_relations_complementary.symm, by exfalso; linarith, rfl, rfl]

theorem lift_as_shifted_restriction (ϱ : ℝ) (I : Finset N) (x : path_2 N) : x.lift ϱ I = restrict_to_finite_set I fun t => x.mv_to_adjoin I (t - ϱ) := rfl

theorem div_pos_iff_nonpos {ξ t : ℝ} (hξ : 0 < ξ) : t / ξ ≤ 0 ↔ t ≤ 0 := by rw [div_le_iff₀ hξ, zero_mul]

theorem mackey_scaled_argument {ξ : ℝ} (hξ : 0 < ξ) : (restrict_to_finite_set I Y).loc_scale ξ = restrict_to_finite_set I fun t => Y (t / ξ) := by
  funext t
  simp only [loc_scale, restrict_to_finite_set, div_pos_iff_nonpos hξ]

theorem mackey_add_disjoint (h : ∀ t, (Y t).is_pull_family I) (h' : ∀ t, (Y' t).is_pull_family I') (hd : Disjoint I I') :
    (restrict_to_finite_set I Y).add (restrict_to_finite_set I' Y') = restrict_to_finite_set (I ∪ I') fun t => Y t ⊓ Y' t := by
  funext t
  simp only [add, restrict_to_finite_set]
  split_ifs
  exacts [rename_disjoint_decomp (h t) (h' t) hd, rfl]

theorem mackey_move_perm {g : Equiv.Perm (coordinate_function_space N)} (h : (sqrt_2 I).move g = sqrt_2 I') :
    (restrict_to_finite_set I Y).move g = restrict_to_finite_set I' fun t => (Y t).move g := by
  funext t
  simp only [path_2.move, restrict_to_finite_set]
  split_ifs
  exacts [by rw [tree_node_tree_pullback_submodule.move_inf_distributes_entropy_decomposition_determinant_2, h], rfl]

theorem simple_adapted_process.move (h : simple_adapted_process I Y) {g : Equiv.Perm (coordinate_function_space N)} (hg : (submodule_family_from_aux I).move g = submodule_family_from_aux I') :
    simple_adapted_process I' fun t => (Y t).move g where
  iterative_join := h.iterative_join.map _
  mono := (move_monotone_index_renaming_agreement_2 g).comp h.mono
  on t := hg.ge.trans (move_monotone_index_renaming_agreement_2 g (h.on t))
  low := h.low.imp fun _ ht => (move_monotone_index_renaming_agreement_2 g ht).trans hg.le
  high := h.high.imp fun _ ht => by rw [ht, top_move_eq_top_adapted_process_renaming]

theorem support_add_disjoint (h : x.is_valid_path I) (h' : x'.is_valid_path I') (hd : Disjoint I I') :
    x.add x' = restrict_to_finite_set (I ∪ I') fun t => x.mv_to_adjoin I t ⊓ x'.mv_to_adjoin I' t := by
  rw [← mackey_add_disjoint (adapted_2 x I) (adapted_2 x' I') hd, restrict_adapted_roundtrip h, restrict_adapted_roundtrip h']

theorem support_restrict_intersection (h : x.is_valid_path I) (h' : x.is_valid_path I') : x.is_valid_path (I ∩ I') := by
  refine ⟨h.mono, h.finite, h.left, h.low, h.high, fun t ht => rename_inter (h.pos t ht) (h'.pos t ht), fun t ht => ?_⟩
  have stable_under_rename : ∀ {J}, x.is_valid_path J → stable_under_renaming J (x t) := fun left_kernel_of_one_minus_eps => left_kernel_of_one_minus_eps.neg t ht ▸ rename_implies_stable (adapted_2 x _ t)
  exact ((stable_under_rename h).stab_inter (stable_under_rename h')).stable_renaming_decomp
    (le_rename_inter ((h.neg t ht).le.trans inf_le_right) ((h'.neg t ht).le.trans inf_le_right))

end entropy_decomposition_determinant.adapted_process_renaming
