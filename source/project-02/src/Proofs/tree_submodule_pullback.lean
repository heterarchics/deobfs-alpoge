module

public import Proofs.submodule_pullback_ops

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.tree_pullback_submodule
open matroid_structure_entropy_decomposition_determinant_2 Function Set
universe u
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R]

inductive tree_node_tree_pullback_submodule (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) : Type u
  | leaf_2 (n m : ℕ) (T : M.Sub (Fin n ⊕ Fin m)) (x : Fin n → tree_node_tree_pullback_submodule M) (j : Fin m) : tree_node_tree_pullback_submodule M

structure tree_data_tree_pullback_submodule (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) : Type u where
  n : ℕ
  m : ℕ
  T : M.Sub (Fin n ⊕ Fin m)
  x : Fin n → tree_node_tree_pullback_submodule M

variable {M : matroid_structure_entropy_decomposition_determinant_2.{u} R}

def tree_node_tree_pullback_submodule.depth : tree_node_tree_pullback_submodule M → ℕ
  | .leaf_2 _ _ _ x _ => (Finset.univ.sup fun i => (x i).depth) + 1

def tree_node_tree_pullback_submodule.to_data : tree_node_tree_pullback_submodule M → tree_data_tree_pullback_submodule M
  | .leaf_2 n m T x _ => ⟨n, m, T, x⟩

namespace tree_data_tree_pullback_submodule
variable (g : tree_data_tree_pullback_submodule M)

def leaf_2 (j : Fin g.m) : tree_node_tree_pullback_submodule M := .leaf_2 g.n g.m g.T g.x j

def depth : ℕ := Finset.univ.sup fun i => (g.x i).depth

def submodule_2 : Submodule R (tree_node_tree_pullback_submodule M → M.W) := pull (Sum.elim g.x g.leaf_2) g.T

def pre : Submodule R (tree_node_tree_pullback_submodule M → M.W) := pull g.x (g.T.map (if_then_pick R Sum.inl))

@[simp] theorem to_data_eq_self (j : Fin g.m) : (g.leaf_2 j).to_data = g := rfl

theorem injective_2 : Injective g.leaf_2 := fun _ _ h => by simpa [leaf_2] using h

theorem depth_lt (i : Fin g.n) : (g.x i).to_data.depth < g.depth := by
  have h : (g.x i).depth = (g.x i).to_data.depth + 1 := by cases g.x i; rfl
  exact Nat.lt_of_add_one_le (h ▸ Finset.le_sup (f := fun i => (g.x i).depth) (Finset.mem_univ i))

def proper_subtree : Set (tree_node_tree_pullback_submodule M) := {a | a.to_data ≠ g}

variable {g} {h : tree_data_tree_pullback_submodule M}

theorem range_subset_proper (hd : h.depth ≤ g.depth) : range h.x ⊆ g.proper_subtree := by
  rintro _ ⟨i, rfl⟩ e
  exact absurd (e ▸ h.depth_lt i) (not_lt.2 hd)

theorem depth_order_implies_relation (hd : h.depth ≤ g.depth) (kernel_nonzero : h ≠ g) : is_pull_family M g.proper_subtree h.submodule_2 :=
  pull_is_pull_family (by rw [Sum.range_eq]; exact union_subset (range_subset_proper hd) (range_subset_iff.2 fun _ => kernel_nonzero)) _

end tree_data_tree_pullback_submodule

variable (c : M.sub_module_monotone_structure)

def conj (G : Finset (tree_data_tree_pullback_submodule M)) : Submodule R (tree_node_tree_pullback_submodule M → M.W) := G.inf tree_data_tree_pullback_submodule.submodule_2

theorem conj_antitone {G H : Finset (tree_data_tree_pullback_submodule M)} (h : G ⊆ H) : conj H ≤ conj G := Finset.inf_mono h

def good_function_structure_probabilistic_independence_bounds (G : Finset (tree_data_tree_pullback_submodule M)) : Prop := ∀ g ∈ G, Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre

variable {c} {G H : Finset (tree_data_tree_pullback_submodule M)} {A B : Submodule R (tree_node_tree_pullback_submodule M → M.W)}

theorem good_function_structure_probabilistic_independence_bounds.stab_union [DecidableEq (tree_data_tree_pullback_submodule M)] (hG : good_function_structure_probabilistic_independence_bounds c G) (hH : good_function_structure_probabilistic_independence_bounds c H) : good_function_structure_probabilistic_independence_bounds c (G ∪ H) := by
  intro g hg
  rcases Finset.mem_union.1 hg with h | h
  · exact (hG g h).le_mono_left (conj_antitone (Finset.filter_subset_filter _ Finset.subset_union_left))
  · exact (hH g h).le_mono_left (conj_antitone (Finset.filter_subset_filter _ Finset.subset_union_right))

theorem good_function_structure_probabilistic_independence_bounds.good_set_insert [DecidableEq (tree_data_tree_pullback_submodule M)] (hG : good_function_structure_probabilistic_independence_bounds c G) {g : tree_data_tree_pullback_submodule M}
    (hg : Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre) : good_function_structure_probabilistic_independence_bounds c (insert g G) := by
  intro h hh
  refine Le.le_mono_left ?_ (conj_antitone (Finset.filter_subset_filter _ (Finset.subset_insert g G)))
  rcases Finset.mem_insert.1 hh with rfl | hh
  · exact hg
  · exact hG h hh

theorem good_function_structure_probabilistic_independence_bounds.good_set_subset (hG : good_function_structure_probabilistic_independence_bounds c G) (hHG : H ⊆ G) (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth) : good_function_structure_probabilistic_independence_bounds c H := by
  refine fun h hh => (hG h (hHG hh)).le_mono_left (conj_antitone fun g hg => ?_)
  obtain ⟨hg, hlt⟩ := Finset.mem_filter.1 hg
  exact Finset.mem_filter.2 ⟨by_contra fun hn => absurd hlt (not_lt.2 (hd g hg hn h hh)), hlt⟩

theorem good_function_structure_probabilistic_independence_bounds.good_set_erase_max [DecidableEq (tree_data_tree_pullback_submodule M)] (hG : good_function_structure_probabilistic_independence_bounds c G) {g : tree_data_tree_pullback_submodule M} (hg : g ∈ G)
    (hd : ∀ h ∈ G, h.depth ≤ g.depth) (hA : is_pull_family M g.proper_subtree A) (h : Le c (conj G) A) : Le c (conj (G.erase g)) A := by
  have hC : is_pull_family M g.proper_subtree (conj (G.erase g)) := is_pull_family_finset_inf _ fun h hh =>
    tree_data_tree_pullback_submodule.depth_order_implies_relation (hd h (Finset.mem_of_mem_erase hh)) (Finset.ne_of_mem_erase hh)
  have e : conj G = conj (G.erase g) ⊓ g.submodule_2 := by
    rw [inf_comm, conj, conj, ← Finset.inf_insert, Finset.insert_erase hg]
  have hpre : Le c (conj (G.erase g)) g.pre := (hG g hg).le_mono_left <| conj_antitone fun h hh => by
    obtain ⟨hh, hlt⟩ := Finset.mem_filter.1 hh
    exact Finset.mem_erase.2 ⟨fun e => absurd (e ▸ hlt) (lt_irrefl _), hh⟩
  have key := Le.elim hC hA (tree_data_tree_pullback_submodule.range_subset_proper le_rfl) g.injective_2 (fun j h => h rfl) (e ▸ h)
  exact (hC.le_refl_of_support.combine_2 hpre).trans key

theorem good_function_structure_probabilistic_independence_bounds.good_set_subset_bound (hG : good_function_structure_probabilistic_independence_bounds c G) (hHG : H ⊆ G) (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth)
    (hA : ∀ g ∈ G, g ∉ H → is_pull_family M g.proper_subtree A) (h : Le c (conj G) A) : Le c (conj H) A := by
  classical
  induction G using Finset.strongInduction with
  | H G ih =>
    rcases (G \ H).eq_empty_or_nonempty with e | kernel_nonzero
    · exact h.le_mono_left (conj_antitone (Finset.sdiff_eq_empty_iff_subset.1 e))
    · obtain ⟨g, hg, hmax⟩ := (G \ H).exists_max_image tree_data_tree_pullback_submodule.depth kernel_nonzero
      obtain ⟨hg, g_le_poly_bound⟩ := Finset.mem_sdiff.1 hg
      have h_log_product_bound : ∀ k ∈ G, k.depth ≤ g.depth := fun k hk => by
        by_cases scaled_k_pow8_eq : k ∈ H
        · exact hd g hg g_le_poly_bound k scaled_k_pow8_eq
        · exact hmax k (Finset.mem_sdiff.2 ⟨hk, scaled_k_pow8_eq⟩)
      have hsub := Finset.erase_subset g G
      have cone_satisfaction : good_function_structure_probabilistic_independence_bounds c (G.erase g) := hG.good_set_subset hsub fun k hk hn l hl => by
        obtain rfl : k = g := by_contra fun kernel_nonzero => hn (Finset.mem_erase.2 ⟨kernel_nonzero, hk⟩)
        exact h_log_product_bound l (hsub hl)
      exact ih _ (Finset.erase_ssubset hg) cone_satisfaction (Finset.subset_erase.2 ⟨hHG, g_le_poly_bound⟩)
        (fun k hk => hd k (hsub hk)) (fun k hk => hA k (hsub hk)) (hG.good_set_erase_max hg h_log_product_bound (hA g hg g_le_poly_bound) h)

def adjoin_simple_condition (c : M.sub_module_monotone_structure) (A : Submodule R (tree_node_tree_pullback_submodule M → M.W)) : Prop := ∃ G, good_function_structure_probabilistic_independence_bounds c G ∧ Le c (conj G) A

theorem top_is_representable : adjoin_simple_condition c ⊤ := ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), le_top_tree_pullback_submodule⟩

theorem adjoin_simple_condition.representable_upward_closed (h : adjoin_simple_condition c A) (hAB : Le c A B) : adjoin_simple_condition c B :=
  let ⟨G, hG, h⟩ := h
  ⟨G, hG, h.trans hAB⟩

theorem adjoin_simple_condition.mono (h : adjoin_simple_condition c A) (hAB : A ≤ B) : adjoin_simple_condition c B :=
  let ⟨G, hG, h⟩ := h
  ⟨G, hG, h.le_mono_right hAB⟩

theorem adjoin_simple_condition.combine_2 (hA : adjoin_simple_condition c A) (hB : adjoin_simple_condition c B) : adjoin_simple_condition c (A ⊓ B) := by
  classical
  obtain ⟨G, hG, hA⟩ := hA
  obtain ⟨H, hH, hB⟩ := hB
  exact ⟨G ∪ H, hG.stab_union hH, (hA.le_mono_left (conj_antitone Finset.subset_union_left)).combine_2
    (hB.le_mono_left (conj_antitone Finset.subset_union_right))⟩

theorem conj_le_element {g : tree_data_tree_pullback_submodule M} (hg : g ∈ G) : Le c (conj G) g.submodule_2 :=
  (pull_is_pull_family (subset_univ _) g.T).le_refl_of_support.le_mono_left (Finset.inf_le hg)

theorem adjoin_simple_condition.submodule_2 {g : tree_data_tree_pullback_submodule M} (h : adjoin_simple_condition c g.pre) : adjoin_simple_condition c g.submodule_2 := by
  classical
  obtain ⟨G, hG, h⟩ := h
  refine ⟨insert g G, hG.good_set_insert (hG.good_set_subset_bound (Finset.filter_subset _ _) ?_ ?_ h),
    conj_le_element (Finset.mem_insert_self g G)⟩
  · intro k hk hn l hl
    have h_k_le_g : ¬k.depth < g.depth := fun hlt => hn (Finset.mem_filter.2 ⟨hk, hlt⟩)
    exact (Finset.mem_filter.1 hl).2.le.trans (not_lt.1 h_k_le_g)
  · intro k hk hn
    exact pull_is_pull_family (tree_data_tree_pullback_submodule.range_subset_proper (not_lt.1 fun hlt => hn (Finset.mem_filter.2 ⟨hk, hlt⟩))) _

theorem adjoin_simple_condition.zero_index_le_bound {g : tree_data_tree_pullback_submodule M} (hg : g.n = 0) (hA : is_pull_family M (range g.leaf_2) A) (h : adjoin_simple_condition c A) : Le c g.submodule_2 A := by
  classical
  have : IsEmpty (Fin g.n) := hg ▸ Fin.isEmpty'
  have hd : g.depth = 0 := by simp [tree_data_tree_pullback_submodule.depth]
  have hpre : g.pre = ⊤ := top_unique fun ω _ => by
    rw [tree_data_tree_pullback_submodule.pre, mem_pull_iff, Subsingleton.elim (ω ∘ g.x) 0]
    exact zero_mem _
  obtain ⟨G, hG, h⟩ := h
  have hG' : good_function_structure_probabilistic_independence_bounds c (insert g G) := hG.good_set_insert (hpre ▸ le_top_tree_pullback_submodule)
  have key := hG'.good_set_subset_bound (H := {g}) (by simp) (by simp [hd]) ?_ (h.le_mono_left (conj_antitone (G.subset_insert g)))
  · simpa [conj] using key
  · intro k _ hk
    exact hA.mono (range_subset_iff.2 fun j e => hk (Finset.mem_singleton.2 e.symm))

end entropy_decomposition_determinant.tree_pullback_submodule
