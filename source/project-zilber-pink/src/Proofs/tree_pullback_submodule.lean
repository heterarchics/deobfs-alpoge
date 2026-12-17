module

public import Proofs.submodule_comap_map_facts

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.tree_pullback_submodule
open matroid_structure_entropy_decomposition_determinant_4 Function Set
universe u

variable {R : Type} [CommRing R]

inductive tree_node_tree_pullback_submodule (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) : Type u
  | leaf_2 (n m : ℕ) (T : M.Sub (Fin n ⊕ Fin m)) (x : Fin n → tree_node_tree_pullback_submodule M) (j : Fin m) : tree_node_tree_pullback_submodule M

structure tree_data_tree_pullback_submodule (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) : Type u where
  n : ℕ
  m : ℕ
  T : M.Sub (Fin n ⊕ Fin m)
  x : Fin n → tree_node_tree_pullback_submodule M

variable {M : matroid_structure_entropy_decomposition_determinant_4.{u} R}

def tree_node_tree_pullback_submodule.depth : tree_node_tree_pullback_submodule M → ℕ
  | .leaf_2 _ _ _ x _ => (Finset.univ.sup fun i => (x i).depth) + 1

def tree_node_tree_pullback_submodule.to_data : tree_node_tree_pullback_submodule M → tree_data_tree_pullback_submodule M
  | .leaf_2 n m T x _ => ⟨n, m, T, x⟩

namespace tree_data_tree_pullback_submodule
variable (g : tree_data_tree_pullback_submodule M)

def leaf_2 (j : Fin g.m) : tree_node_tree_pullback_submodule M := .leaf_2 g.n g.m g.T g.x j

def depth : ℕ := Finset.univ.sup fun i => (g.x i).depth

private theorem depth_succ_of_child (v : tree_node_tree_pullback_submodule M) : v.to_data.depth + 1 = v.depth := by
  cases v; rfl

def four_point_cayley_matrix : Submodule R (tree_node_tree_pullback_submodule M → M.W) := pull (Sum.elim g.x g.leaf_2) g.T

def pre : Submodule R (tree_node_tree_pullback_submodule M → M.W) := pull g.x (g.T.map (ite_choice R Sum.inl))

@[simp] theorem to_data_eq_self (j : Fin g.m) : (g.leaf_2 j).to_data = g := rfl

theorem tree_leaf_data_is_injective : Injective g.leaf_2 := by
  intro a b hab
  simpa [leaf_2] using hab

theorem child_depth_less_than_parent (i : Fin g.n) : (g.x i).to_data.depth < g.depth :=
  (depth_succ_of_child (g.x i)).trans_le (Finset.le_sup (f := fun i => (g.x i).depth) (Finset.mem_univ i))

def proper_subtree : Set (tree_node_tree_pullback_submodule M) := {a | a.to_data ≠ g}

variable {g} {h : tree_data_tree_pullback_submodule M}

theorem range_subset_of_depth_le (hd : h.depth ≤ g.depth) : range h.x ⊆ g.proper_subtree := by
  rintro _ ⟨i, rfl⟩ (e : _ = g)
  exact (hd.trans_lt (e ▸ child_depth_less_than_parent h i)).false

theorem disjoint_children_of_distinct_nodes (hd : h.depth ≤ g.depth) (kernel_nonzero : h ≠ g) : is_pull_family M g.proper_subtree h.four_point_cayley_matrix :=
  pull_is_pull_family (by rintro _ ⟨i | j, rfl⟩; exacts [range_subset_of_depth_le hd ⟨i, rfl⟩, kernel_nonzero]) _

end tree_data_tree_pullback_submodule

variable (c : M.SubmoduleRelation)

def conj (G : Finset (tree_data_tree_pullback_submodule M)) : Submodule R (tree_node_tree_pullback_submodule M → M.W) := G.inf tree_data_tree_pullback_submodule.four_point_cayley_matrix

theorem conj_antitone_on_finset {G H : Finset (tree_data_tree_pullback_submodule M)} (h : G ⊆ H) : conj H ≤ conj G :=
  Finset.inf_mono h

def good_function_structure_probabilistic_independence_bounds (G : Finset (tree_data_tree_pullback_submodule M)) : Prop :=
  ∀ g ∈ G, Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre

variable {c} {G H : Finset (tree_data_tree_pullback_submodule M)} {A B : Submodule R (tree_node_tree_pullback_submodule M → M.W)}

theorem good_function_structure_probabilistic_independence_bounds.add_union_x [DecidableEq (tree_data_tree_pullback_submodule M)] (hG : good_function_structure_probabilistic_independence_bounds c G) (hH : good_function_structure_probabilistic_independence_bounds c H) :
    good_function_structure_probabilistic_independence_bounds c (G ∪ H) := fun g hg => (Finset.mem_union.1 hg).elim
  (fun hg => (hG g hg).Le_anti_mono_left
    (conj_antitone_on_finset (Finset.filter_subset_filter _ Finset.subset_union_left)))
  fun hg => (hH g hg).Le_anti_mono_left
    (conj_antitone_on_finset (Finset.filter_subset_filter _ Finset.subset_union_right))

theorem good_function_structure_probabilistic_independence_bounds.finprod_insert [DecidableEq (tree_data_tree_pullback_submodule M)] (hG : good_function_structure_probabilistic_independence_bounds c G) {g : tree_data_tree_pullback_submodule M}
    (hg : Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre) : good_function_structure_probabilistic_independence_bounds c (insert g G) := by
  intro k hk
  have hs := conj_antitone_on_finset (Finset.filter_subset_filter (·.depth < k.depth) (Finset.subset_insert g G))
  rcases Finset.mem_insert.1 hk with rfl | hk
  exacts [hg.Le_anti_mono_left hs, (hG k hk).Le_anti_mono_left hs]

theorem good_function_structure_probabilistic_independence_bounds.good_set_subset_good (hG : good_function_structure_probabilistic_independence_bounds c G) (hHG : H ⊆ G)
    (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth) : good_function_structure_probabilistic_independence_bounds c H := by
  intro g hg
  refine (hG g (hHG hg)).Le_anti_mono_left (conj_antitone_on_finset fun k hk => ?_)
  obtain ⟨hk, hlt⟩ := Finset.mem_filter.1 hk
  exact Finset.mem_filter.2 ⟨by_contra fun scaled_k_pow8_eq => not_le.2 hlt (hd k hk scaled_k_pow8_eq g hg), hlt⟩

theorem good_function_structure_probabilistic_independence_bounds.good_set_erase_max_depth [DecidableEq (tree_data_tree_pullback_submodule M)] (hG : good_function_structure_probabilistic_independence_bounds c G) {g : tree_data_tree_pullback_submodule M} (hg : g ∈ G)
    (hd : ∀ h ∈ G, h.depth ≤ g.depth) (hA : is_pull_family M g.proper_subtree A) (h : Le c (conj G) A) :
    Le c (conj (G.erase g)) A := by
  have hC : is_pull_family M g.proper_subtree (conj (G.erase g)) :=
    finset_inf_x _ fun k hk => tree_data_tree_pullback_submodule.disjoint_children_of_distinct_nodes (hd k (Finset.mem_of_mem_erase hk))
      (Finset.ne_of_mem_erase hk)
  have he := Le.elim hC hA (tree_data_tree_pullback_submodule.range_subset_of_depth_le le_rfl) g.tree_leaf_data_is_injective
    (fun j (hj : (g.leaf_2 j).to_data ≠ g) => hj rfl) (h.Le_anti_mono_left (by
      rw [inf_comm, conj, conj, ← Finset.inf_insert, Finset.insert_erase hg]) :
        Le c (conj (G.erase g) ⊓ g.four_point_cayley_matrix) A)
  have hpre : Le c (conj (G.erase g)) g.pre := (hG g hg).Le_anti_mono_left (conj_antitone_on_finset fun k hk =>
    let ⟨hk, hlt⟩ := Finset.mem_filter.1 hk; Finset.mem_erase.2 ⟨ne_of_apply_ne _ hlt.ne, hk⟩)
  exact (hC.implies_Le_refl.good_map_inter hpre).trans he

theorem good_function_structure_probabilistic_independence_bounds.good_set_subset_conj_bound (hG : good_function_structure_probabilistic_independence_bounds c G) (hHG : H ⊆ G)
    (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth)
    (hA : ∀ g ∈ G, g ∉ H → is_pull_family M g.proper_subtree A) (h : Le c (conj G) A) : Le c (conj H) A := by
  classical
  induction hn : (G \ H).card generalizing G with
  | zero =>
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hn
    exact h.Le_anti_mono_left (conj_antitone_on_finset hn)
  | succ n ih =>
    obtain ⟨g, h_g_d_bound, hmax⟩ :=
      Finset.exists_max_image (G \ H) tree_data_tree_pullback_submodule.depth (Finset.card_pos.1 (by omega))
    obtain ⟨h_g_dominates, g_le_poly_bound⟩ := Finset.mem_sdiff.1 h_g_d_bound
    have eigenvalue_equation_for_P_e : ∀ k ∈ G, k.depth ≤ g.depth := fun k hk =>
      if scaled_k_pow8_eq : k ∈ H then hd g h_g_dominates g_le_poly_bound k scaled_k_pow8_eq else hmax k (Finset.mem_sdiff.2 ⟨hk, scaled_k_pow8_eq⟩)
    have hE : good_function_structure_probabilistic_independence_bounds c (G.erase g) := hG.good_set_subset_good (Finset.erase_subset _ _) fun k hk hk' l hl => by
      obtain rfl : k = g := by_contra fun e => hk' (Finset.mem_erase_of_ne_of_mem e hk)
      exact eigenvalue_equation_for_P_e l (Finset.mem_of_mem_erase hl)
    refine ih hE (Finset.subset_erase.2 ⟨hHG, g_le_poly_bound⟩) (fun k hk => hd k (Finset.mem_of_mem_erase hk))
      (fun k hk => hA k (Finset.mem_of_mem_erase hk))
      (hG.good_set_erase_max_depth h_g_dominates eigenvalue_equation_for_P_e (hA g h_g_dominates g_le_poly_bound) h) ?_
    simp [Finset.erase_sdiff_comm, Finset.card_erase_of_mem h_g_d_bound, hn]

def admissible_tree_pullback_submodule (c : M.SubmoduleRelation) (A : Submodule R (tree_node_tree_pullback_submodule M → M.W)) : Prop :=
  ∃ G, good_function_structure_probabilistic_independence_bounds c G ∧ Le c (conj G) A

theorem admissible_top : admissible_tree_pullback_submodule c ⊤ :=
  ⟨∅, fun g hg => by simp at hg, Le_top⟩

theorem admissible_tree_pullback_submodule.admissible_le_mono (h : admissible_tree_pullback_submodule c A) (hAB : Le c A B) : admissible_tree_pullback_submodule c B :=
  h.imp fun _ ⟨hG, hle⟩ => ⟨hG, hle.trans hAB⟩

theorem admissible_tree_pullback_submodule.mono (h : admissible_tree_pullback_submodule c A) (hAB : A ≤ B) : admissible_tree_pullback_submodule c B :=
  h.imp fun _ ⟨hG, hle⟩ => ⟨hG, hle.Le_mono_right hAB⟩

theorem admissible_tree_pullback_submodule.good_map_inter (hA : admissible_tree_pullback_submodule c A) (hB : admissible_tree_pullback_submodule c B) : admissible_tree_pullback_submodule c (A ⊓ B) := by
  classical
  obtain ⟨G, hG, h_ga_le_as⟩ := hA
  obtain ⟨H, hH, sum_nonneg_2⟩ := hB
  exact ⟨G ∪ H, hG.add_union_x hH, (h_ga_le_as.Le_anti_mono_left (conj_antitone_on_finset Finset.subset_union_left)).good_map_inter
    (sum_nonneg_2.Le_anti_mono_left (conj_antitone_on_finset Finset.subset_union_right))⟩

theorem conj_good_set_le_principal {g : tree_data_tree_pullback_submodule M} (hg : g ∈ G) : Le c (conj G) g.four_point_cayley_matrix :=
  (is_pull_family.implies_Le_refl (pull_is_pull_family (s := range (Sum.elim g.x g.leaf_2)) subset_rfl g.T)).Le_anti_mono_left
    (Finset.inf_le hg)

theorem admissible_tree_pullback_submodule.four_point_cayley_matrix {g : tree_data_tree_pullback_submodule M} (h : admissible_tree_pullback_submodule c g.pre) : admissible_tree_pullback_submodule c g.four_point_cayley_matrix := by
  classical
  obtain ⟨G, hG, hle⟩ := h
  set F := G.filter fun k => k.depth < g.depth
  have independent_on_Z : ∀ k ∈ G, k ∉ F → g.depth ≤ k.depth := fun k hk scaled_k_pow8_eq =>
    not_lt.1 fun e => scaled_k_pow8_eq (Finset.mem_filter.2 ⟨hk, e⟩)
  have hd : ∀ k ∈ G, k ∉ F → ∀ l ∈ F, l.depth ≤ k.depth := fun k hk scaled_k_pow8_eq l hl =>
    (Finset.mem_filter.1 hl).2.le.trans (independent_on_Z k hk scaled_k_pow8_eq)
  refine ⟨insert g F, (hG.good_set_subset_good (Finset.filter_subset _ _) hd).finprod_insert ?_,
    conj_good_set_le_principal (Finset.mem_insert_self _ _)⟩
  simpa only [F, Finset.filter_filter, and_self, tree_data_tree_pullback_submodule.pre] using
    hG.good_set_subset_conj_bound (Finset.filter_subset _ _) hd
      (fun k hk scaled_k_pow8_eq => pull_is_pull_family (tree_data_tree_pullback_submodule.range_subset_of_depth_le (independent_on_Z k hk scaled_k_pow8_eq)) _) hle

theorem admissible_tree_pullback_submodule.square_swap_symmetry {g : tree_data_tree_pullback_submodule M} (hg : g.n = 0) (hA : is_pull_family M (range g.leaf_2) A) (h : admissible_tree_pullback_submodule c A) :
    Le c g.four_point_cayley_matrix A := by
  classical
  obtain ⟨G, hG, hle⟩ := h
  have h0 : g.depth = 0 :=
    Nat.le_zero.1 (Finset.sup_le fun i _ => (Fin.cast hg i).elim0)
  have hpre : g.pre = ⊤ := eq_top_iff.2 fun ω _ => by
    rw [tree_data_tree_pullback_submodule.pre, pull_mem_iff, show ω ∘ g.x = 0 from funext fun i => (Fin.cast hg i).elim0]
    exact Submodule.zero_mem _
  have := (hG.finprod_insert (hpre ▸ Le_top)).good_set_subset_conj_bound
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
    (fun _ _ _ l hl => Finset.mem_singleton.1 hl ▸ h0 ▸ Nat.zero_le _)
    (fun k _ hk => hA.mono (by rintro _ ⟨j, rfl⟩ e; exact hk (Finset.mem_singleton.2 e.symm)))
    (hle.Le_anti_mono_left (conj_antitone_on_finset (Finset.subset_insert _ _)))
  rwa [conj, Finset.inf_singleton] at this

end entropy_decomposition_determinant.tree_pullback_submodule
