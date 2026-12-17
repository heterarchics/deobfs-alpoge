module

public import Proofs.submodule_lattice_ops

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.tree_pullback_submodule
open matroid_structure_entropy_decomposition_determinant_2 Function Set
universe u v
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {X : Type v} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem finite_set_bijection_nat {t : Set X} (ht : t.Finite) : ∃ (n : ℕ) (w : Fin n → X), Injective w ∧ range w = t := by
  obtain ⟨n, w, hw⟩ := ht.fin_embedding
  exact ⟨n, w, w.injective, hw⟩

theorem evaluation_of_sl2_at_point {α β : Type} {x : α → X} {w : β → X} (h : range x ⊆ range w) : ∃ f : α → β, x = w ∘ f := by
  choose f hf using fun i => h (mem_range_self i)
  exact ⟨f, funext fun i => (hf i).symm⟩

theorem loc_finite_support (x : ι → X) (y : κ → X) :
    ∃ (n : ℕ) (w : Fin n → X) (f : ι → Fin n) (g : κ → Fin n), Injective w ∧ x = w ∘ f ∧ y = w ∘ g := by
  obtain ⟨n, w, hw, e⟩ := finite_set_bijection_nat ((finite_range x).union (finite_range y))
  obtain ⟨f, hf⟩ := evaluation_of_sl2_at_point (x := x) (w := w) (e ▸ subset_union_left)
  obtain ⟨g, hg⟩ := evaluation_of_sl2_at_point (x := y) (w := w) (e ▸ subset_union_right)
  exact ⟨n, w, f, g, hw, hf, hg⟩

theorem comap_map_id_of_injective {f : ι → κ} (hf : Injective f) (S : M.Sub ι) : (S.reindex_T (if_then_pick R f)).map (if_then_pick R f) = S := by
  refine Sub.ext fun y => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Sub.sub_map_of_linearMap_mem.1 h
    exact Sub.sub_comap_of_linearMap_mem.1 hx
  · have e : extend f y 0 ∘ f = y := extend_comp hf y 0
    exact Sub.sub_map_of_linearMap_mem.2 ⟨_, Sub.sub_comap_of_linearMap_mem.2 (e.symm ▸ h), e⟩

theorem comap_map_sum_commute (f : ι → κ) (T : M.Sub (ι ⊕ μ)) :
    (T.reindex_T (if_then_pick R (Sum.map f id))).map (if_then_pick R Sum.inl) = (T.map (if_then_pick R Sum.inl)).reindex_T (if_then_pick R f) := by
  refine Sub.ext fun y => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Sub.sub_map_of_linearMap_mem.1 h
    exact Sub.sub_comap_of_linearMap_mem.2 (Sub.sub_map_of_linearMap_mem.2 ⟨_, Sub.sub_comap_of_linearMap_mem.1 hx, rfl⟩)
  · obtain ⟨x, hx, e⟩ := Sub.sub_map_of_linearMap_mem.1 (Sub.sub_comap_of_linearMap_mem.1 h)
    refine Sub.sub_map_of_linearMap_mem.2 ⟨Sum.elim y (x ∘ Sum.inr), Sub.sub_comap_of_linearMap_mem.2 ?_, rfl⟩
    convert hx using 1
    funext k
    cases k with
    | inl i => exact (congrFun e i).symm
    | inr j => rfl

theorem le_inf_of_le_pairwise (c : M.sub_module_monotone_structure) {S T S' T' : M.Sub ι} (h : c.le S T) (h' : c.le S' T') : c.le (S ⊓ S') (T ⊓ T') := by
  refine c.trans (c.inf S' h) ?_
  rw [inf_comm T S', inf_comm T T']
  exact c.inf T h'

def pull {α : Type} (x : α → X) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (LinearMap.funLeft R M.W x)

theorem mem_pull_iff {α : Type} {x : α → X} {S : M.Sub α} {ω : X → M.W} : ω ∈ pull x S ↔ ω ∘ x ∈ S.1 := Iff.rfl

theorem pull_comp_eq_pull_comap (z : κ → X) (f : ι → κ) (S : M.Sub ι) : pull (z ∘ f) S = pull z (S.reindex_T (if_then_pick R f)) :=
  Submodule.ext fun _ => by rw [mem_pull_iff, mem_pull_iff, Sub.sub_comap_of_linearMap_mem]; rfl

theorem pull_inter_eq_inter_pull (x : ι → X) (S T : M.Sub ι) : pull x (S ⊓ T) = pull x S ⊓ pull x T := rfl

theorem pull_le_iff_of_injective {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : pull z S ≤ pull z T) : S ≤ T := by
  intro y hy
  have e : extend z y 0 ∘ z = y := extend_comp hz y 0
  have := mem_pull_iff.1 (h (mem_pull_iff.2 (e.symm ▸ hy)))
  rwa [e] at this

def is_pull_family (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) (s : Set X) (A : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S : M.Sub ι), range x ⊆ s ∧ A = pull x S

theorem pull_is_pull_family {s : Set X} {x : ι → X} (h : range x ⊆ s) (S : M.Sub ι) : is_pull_family M s (pull x S) :=
  ⟨ι, inferInstance, x, S, h, rfl⟩

theorem is_pull_family.mono {s t : Set X} {A} (h : is_pull_family M s A) (hst : s ⊆ t) : is_pull_family M t A := by
  obtain ⟨ι, _, x, S, hx, rfl⟩ := h
  exact pull_is_pull_family (hx.trans hst) S

theorem top_and (s : Set X) : is_pull_family M s ⊤ := ⟨Empty, inferInstance, Empty.elim, ⊤, fun _ ⟨e, _⟩ => e.elim, rfl⟩

theorem is_pull_family.combine_x {s : Set X} {A B} (hA : is_pull_family M s A) (hB : is_pull_family M s B) : is_pull_family M s (A ⊓ B) := by
  obtain ⟨ι, _, x, S, hx, rfl⟩ := hA
  obtain ⟨κ, _, y, T, hy, rfl⟩ := hB
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim x y, S.Sub_sum T, by simp [hx, hy], rfl⟩

theorem is_pull_family_finset_inf {J : Type*} {s : Set X} (G : Finset J) {A : J → Submodule R (X → M.W)}
    (h : ∀ j ∈ G, is_pull_family M s (A j)) : is_pull_family M s (G.inf A) :=
  Finset.inf_induction (top_and s) (fun _ a _ b => a.combine_x b) h

def Le (c : M.sub_module_monotone_structure) (A B : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S T : M.Sub ι), A ≤ pull x S ∧ c.le S T ∧ pull x T ≤ B

variable {c : M.sub_module_monotone_structure} {A B C : Submodule R (X → M.W)}

theorem le_of_le_pull (x : ι → X) {S T : M.Sub ι} (h : c.le S T) : Le c (pull x S) (pull x T) :=
  ⟨ι, _, x, S, T, le_rfl, h, le_rfl⟩

theorem Le.le_mono_left (h : Le c B C) (hAB : A ≤ B) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  exact ⟨ι, _, x, S, T, hAB.trans h₁, h₂, h₃⟩

theorem Le.le_mono_right (h : Le c A B) (hBC : B ≤ C) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  exact ⟨ι, _, x, S, T, h₁, h₂, h₃.trans hBC⟩

theorem is_pull_family.le_refl_of_support {s : Set X} (h : is_pull_family M s A) : Le c A A := by
  obtain ⟨ι, _, x, S, -, rfl⟩ := h
  exact le_of_le_pull x (c.of_le le_rfl)

theorem le_top_tree_pullback_submodule : Le c A ⊤ := (top_and univ).le_refl_of_support.le_mono_left le_top

theorem Le.trans (h : Le c A B) (h' : Le c B C) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  obtain ⟨κ, _, y, S', T', h₁', h₂', h₃'⟩ := h'
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := loc_finite_support x y
  simp only [pull_comp_eq_pull_comap] at h₁ h₃ h₁' h₃'
  have mid := c.of_le (pull_le_iff_of_injective hw (h₃.trans h₁'))
  exact ⟨_, _, w, _, _, h₁, c.trans (c.comap _ h₂) (c.trans mid (c.comap _ h₂')), h₃'⟩

theorem Le.combine_x (h : Le c A B) (h' : Le c A C) : Le c A (B ⊓ C) := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  obtain ⟨κ, _, y, S', T', h₁', h₂', h₃'⟩ := h'
  obtain ⟨n, w, f, g, -, rfl, rfl⟩ := loc_finite_support x y
  simp only [pull_comp_eq_pull_comap] at h₁ h₃ h₁' h₃'
  exact ((le_of_le_pull w (le_inf_of_le_pairwise c (c.comap _ h₂) (c.comap _ h₂'))).le_mono_left (le_inf h₁ h₁')).le_mono_right
    (inf_le_inf h₃ h₃')

theorem Le.congr {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : Le c (pull z S) (pull z T)) : c.le S T := by
  obtain ⟨κ, _, y, S', T', h₁, h₂, h₃⟩ := h
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := loc_finite_support z y
  simp only [pull_comp_eq_pull_comap] at h₁ h₃
  have h := c.trans (c.of_le (pull_le_iff_of_injective hw h₁)) (c.trans (c.comap _ h₂) (c.of_le (pull_le_iff_of_injective hw h₃)))
  simpa only [comap_map_id_of_injective hz.of_comp] using c.map (if_then_pick R f) h

theorem Le.elim {s : Set X} (hC : is_pull_family M s C) (hA : is_pull_family M s A) {x : ι → X} (hx : range x ⊆ s) {y : μ → X}
    (hy : Injective y) (unique_derivation_implies_homogeneous_irreducibility : ∀ j, y j ∉ s) {T : M.Sub (ι ⊕ μ)} (h : Le c (C ⊓ pull (Sum.elim x y) T) A) :
    Le c (C ⊓ pull x (T.map (if_then_pick R Sum.inl))) A := by
  obtain ⟨α, _, a, C', ha, rfl⟩ := hC
  obtain ⟨β, _, b, A', hb, rfl⟩ := hA
  obtain ⟨n, w, hw, e⟩ := finite_set_bijection_nat (((finite_range a).union (finite_range b)).union (finite_range x))
  have hws : range w ⊆ s := e ▸ union_subset (union_subset ha hb) hx
  obtain ⟨fa, rfl⟩ := evaluation_of_sl2_at_point (x := a) (w := w) (e ▸ subset_union_left.trans subset_union_left)
  obtain ⟨fb, rfl⟩ := evaluation_of_sl2_at_point (x := b) (w := w) (e ▸ subset_union_right.trans subset_union_left)
  obtain ⟨f, rfl⟩ := evaluation_of_sl2_at_point (x := x) (w := w) (e ▸ subset_union_right)
  have hwy : Injective (Sum.elim w y) := hw.sumElim hy fun i j h => unique_derivation_implies_homogeneous_irreducibility j (hws ⟨i, h⟩)
  have e₁ : ∀ S : M.Sub (Fin n), pull w S = pull (Sum.elim w y) (S.reindex_T (if_then_pick R Sum.inl)) := fun S =>
    pull_comp_eq_pull_comap (Sum.elim w y) Sum.inl S
  have e₂ : Sum.elim (w ∘ f) y = Sum.elim w y ∘ Sum.map f id := by rw [Sum.elim_comp_map]; rfl
  rw [e₂] at h
  simp only [pull_comp_eq_pull_comap] at h ⊢
  rw [e₁, e₁, ← pull_inter_eq_inter_pull] at h
  have h' := c.map (if_then_pick R Sum.inl) (h.congr hwy)
  rw [comap_map_id_of_injective Sum.inl_injective, inf_comm, Sub.sub_map_inf_comap, comap_map_sum_commute, inf_comm] at h'
  exact le_of_le_pull w h'

def ev (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) {α : Type} (v : α → X →₀ R) : (X → M.W) →ₗ[R] (α → M.W) where
  toFun ω i := Finsupp.linearCombination R ω (v i)
  map_add' ω ω' := by funext i; simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_add_distrib]
  map_smul' r ω := by funext i; simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum, smul_comm r]

theorem ev_entry_is_power {α : Type} (v : α → X →₀ R) (ω : X → M.W) (i : α) :
    ev M v ω i = Finsupp.linearCombination R ω (v i) := rfl

def single_family_tree_pullback_submodule (R : Type) [CommRing R] {α : Type} (x : α → X) : α → X →₀ R := fun i => Finsupp.single (x i) 1

theorem ev_single_family {α : Type} (x : α → X) (ω : X → M.W) : ev M (single_family_tree_pullback_submodule R x) ω = ω ∘ x := by
  funext i; simp [ev_entry_is_power, single_family_tree_pullback_submodule]

theorem ev_matrix_commute (t : Matrix κ ι R) (v : ι → X →₀ R) (ω : X → M.W) :
    ev M (base_tag_true (X →₀ R) t v) ω = base_tag_true M.W t (ev M v ω) := by
  funext k; simp [ev_entry_is_power, mulVec_apply_x]

theorem ev_add_tree_pullback_submodule {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) : ev M (v + v') ω = ev M v ω + ev M v' ω := by
  funext i; simp [ev_entry_is_power]

theorem map_evaluation_lemma {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) : ev M (v - v') ω = ev M v ω - ev M v' ω := by
  funext i; simp [ev_entry_is_power]

theorem ev_smul_tree_pullback_submodule_2 {α : Type} (r : R) (v : α → X →₀ R) (ω : X → M.W) : ev M (r • v) ω = r • ev M v ω := by
  funext i; simp [ev_entry_is_power]

theorem map_zero_index_is_bot {α : Type} (ω : X → M.W) : ev M (0 : α → X →₀ R) ω = 0 := by
  funext i; simp [ev_entry_is_power]

theorem equiv_between_generators (v : ι → X →₀ R) :
    ∃ (n : ℕ) (x : Fin n → X) (V : Matrix ι (Fin n) R), v = base_tag_true (X →₀ R) V (single_family_tree_pullback_submodule R x) := by
  classical
  obtain ⟨n, x, hx, e⟩ := finite_set_bijection_nat (finite_iUnion fun i => (v i).support.finite_toSet)
  refine ⟨n, x, Matrix.of fun i k => v i (x k), funext fun i => Finsupp.ext fun a => ?_⟩
  simp only [mulVec_apply_x, single_family_tree_pullback_submodule, Matrix.of_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply]
  by_cases ha : a ∈ range x
  · obtain ⟨k, rfl⟩ := ha
    simp [hx.eq_iff]
  · have h0 : v i a = 0 := by
      by_contra h
      exact ha (e ▸ mem_iUnion.2 ⟨i, Finsupp.mem_support_iff.2 h⟩)
    have : ∀ k, x k ≠ a := fun k h => ha ⟨k, h⟩
    simp [h0, this]

def sub_2 {α : Type} (v : α → X →₀ R) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (ev M v)

theorem mem_sub_eval {α : Type} {v : α → X →₀ R} {S : M.Sub α} {ω : X → M.W} : ω ∈ sub_2 v S ↔ ev M v ω ∈ S.1 := Iff.rfl

theorem sub_eval_basis_eq_pull {α : Type} (x : α → X) (S : M.Sub α) : sub_2 (single_family_tree_pullback_submodule R x) S = pull x S :=
  Submodule.ext fun ω => by rw [mem_sub_eval, ev_single_family, mem_pull_iff]

theorem sub_eval_matrix_compat (t : Matrix κ ι R) (v : ι → X →₀ R) (S : M.Sub κ) :
    sub_2 (base_tag_true (X →₀ R) t v) S = sub_2 v (S.reindex_T t) :=
  Submodule.ext fun ω => by rw [mem_sub_eval, ev_matrix_commute, mem_sub_eval, Sub.mem_sub_comap]

theorem sub_eval_monotone (v : ι → X →₀ R) {S T : M.Sub ι} (h : c.le S T) : Le c (sub_2 v S) (sub_2 v T) := by
  obtain ⟨n, x, V, rfl⟩ := equiv_between_generators v
  rw [sub_eval_matrix_compat, sub_eval_matrix_compat, sub_eval_basis_eq_pull, sub_eval_basis_eq_pull]
  exact le_of_le_pull x (c.comap V h)

end entropy_decomposition_determinant.tree_pullback_submodule
