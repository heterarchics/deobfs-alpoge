module

public import Proofs.submodule_lattice_operations_2

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.tree_pullback_submodule
open matroid_structure_entropy_decomposition_determinant_4 Function Set
universe u v

variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {X : Type v} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ]

theorem finite_set_as_injective_range {t : Set X} (ht : t.Finite) :
    ∃ (n : ℕ) (w : Fin n → X), Injective w ∧ range w = t := by
  obtain ⟨n, f, hf⟩ := ht.fin_embedding
  exact ⟨n, f, f.injective, hf⟩

theorem sl2_evaluation_decomposition {α β : Type} {x : α → X} {w : β → X} (h : range x ⊆ range w) :
    ∃ f : α → β, x = w ∘ f := by
  exact ⟨fun a => (h ⟨a, rfl⟩).choose, funext fun a => (h ⟨a, rfl⟩).choose_spec.symm⟩

theorem finite_support_union (x : ι → X) (y : κ → X) :
    ∃ (n : ℕ) (w : Fin n → X) (f : ι → Fin n) (g : κ → Fin n),
      Injective w ∧ x = w ∘ f ∧ y = w ∘ g := by
  obtain ⟨n, w, hw, hr⟩ := finite_set_as_injective_range ((finite_range x).union (finite_range y))
  obtain ⟨f, hf⟩ := sl2_evaluation_decomposition (x := x) (w := w) (hr ▸ subset_union_left)
  obtain ⟨g, hg⟩ := sl2_evaluation_decomposition (x := y) (w := w) (hr ▸ subset_union_right)
  exact ⟨n, w, f, g, hw, hf, hg⟩

theorem comap_map_inverse_of_injective {f : ι → κ} (hf : Injective f) (S : M.Sub ι) :
    (S.preimage_2 (ite_choice R f)).map (ite_choice R f) = S := by
  ext z
  rw [Sub.sub_map_pi_index_mem_iff]
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ Sub.sub_comap_of_linearMap_mem.1 hx,
    fun hz => ⟨extend f z 0, Sub.sub_comap_of_linearMap_mem.2 (by rwa [extend_comp hf]), extend_comp hf z 0⟩⟩

private theorem comap_map_sum_inl_commute {ν : Type} [Fintype ν] (f : ι → κ) {g : μ → ν} (hg : Injective g)
    (T : M.Sub (ι ⊕ μ)) :
    (T.preimage_2 (ite_choice R (Sum.map f g))).map (ite_choice R Sum.inl) =
      (T.map (ite_choice R Sum.inl)).preimage_2 (ite_choice R f) := by
  ext y
  simp only [Sub.sub_map_pi_index_mem_iff, Sub.sub_comap_of_linearMap_mem]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, rfl⟩
  · rintro ⟨x, hx, hxy⟩
    refine ⟨Sum.elim y (extend g (x ∘ Sum.inr) 0), ?_, rfl⟩
    rwa [Sum.elim_comp_map, extend_comp hg, ← hxy, Sum.elim_comp_inl_inr]

theorem comap_map_sum_inl_id_commute (f : ι → κ) (T : M.Sub (ι ⊕ μ)) :
    (T.preimage_2 (ite_choice R (Sum.map f id))).map (ite_choice R Sum.inl) =
      (T.map (ite_choice R Sum.inl)).preimage_2 (ite_choice R f) :=
  comap_map_sum_inl_commute f injective_id T

theorem le_preserved_under_inf (c : M.SubmoduleRelation) {S T S' T' : M.Sub ι} (h : c.le S T) (h' : c.le S' T') :
    c.le (S ⊓ S') (T ⊓ T') := by
  refine c.trans (c.inf S' h) ?_
  rw [inf_comm T, inf_comm T]
  exact c.inf T h'

def pull {α : Type} (x : α → X) (S : M.Sub α) : Submodule R (X → M.W) :=
  S.1.comap (LinearMap.funLeft R M.W x)

theorem pull_mem_iff {α : Type} {x : α → X} {S : M.Sub α} {ω : X → M.W} : ω ∈ pull x S ↔ ω ∘ x ∈ S.1 :=
  Iff.rfl

theorem pull_composition_identity (z : κ → X) (f : ι → κ) (S : M.Sub ι) :
    pull (z ∘ f) S = pull z (S.preimage_2 (ite_choice R f)) :=
  Submodule.ext fun ω => (Sub.sub_comap_of_linearMap_mem (x := ω ∘ z)).symm

theorem pull_inter_eq_inter_pull (x : ι → X) (S T : M.Sub ι) : pull x (S ⊓ T) = pull x S ⊓ pull x T := rfl

private theorem pull_top_is_top {α : Type} [Fintype α] (x : α → X) : pull x (⊤ : M.Sub α) = ⊤ :=
  Submodule.comap_top _

theorem pull_mono_iff {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : pull z S ≤ pull z T) :
    S ≤ T := by
  rw [Sub.le_iff_forall_b_le]
  intro x hx
  have hm := h (x := extend z x 0) (by rwa [pull_mem_iff, extend_comp hz])
  rwa [pull_mem_iff, extend_comp hz] at hm

def is_pull_family (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) (s : Set X) (A : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S : M.Sub ι), range x ⊆ s ∧ A = pull x S

theorem pull_is_pull_family {s : Set X} {x : ι → X} (h : range x ⊆ s) (S : M.Sub ι) : is_pull_family M s (pull x S) :=
  ⟨ι, inferInstance, x, S, h, rfl⟩

theorem is_pull_family.mono {s t : Set X} {A} (h : is_pull_family M s A) (hst : s ⊆ t) : is_pull_family M t A := by
  obtain ⟨ι', _, x, S, hx, rfl⟩ := h
  exact ⟨ι', inferInstance, x, S, hx.trans hst, rfl⟩

theorem top_tree_pullback_submodule (s : Set X) : is_pull_family M s ⊤ := by
  exact ⟨Empty, inferInstance, Empty.elim, ⊤, fun _ ⟨i, _⟩ => i.elim, (pull_top_is_top _).symm⟩

theorem is_pull_family.good_map_inter {s : Set X} {A B} (hA : is_pull_family M s A) (hB : is_pull_family M s B) : is_pull_family M s (A ⊓ B) := by
  obtain ⟨ι', _, x, S, hx, rfl⟩ := hA
  obtain ⟨κ', _, y, T, hy, rfl⟩ := hB
  refine ⟨ι' ⊕ κ', inferInstance, Sum.elim x y,
    S.preimage_2 (ite_choice R Sum.inl) ⊓ T.preimage_2 (ite_choice R Sum.inr), Sum.elim_range x y ▸ union_subset hx hy,
    by rw [pull_inter_eq_inter_pull, ← pull_composition_identity, ← pull_composition_identity]; rfl⟩

theorem finset_inf_x {J : Type*} {s : Set X} (G : Finset J) {A : J → Submodule R (X → M.W)}
    (h : ∀ j ∈ G, is_pull_family M s (A j)) : is_pull_family M s (G.inf A) := by
  exact Finset.inf_induction (p := is_pull_family M s) (top_tree_pullback_submodule s) (fun _ ha _ hb => ha.good_map_inter hb) h

def Le (c : M.SubmoduleRelation) (A B : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S T : M.Sub ι), A ≤ pull x S ∧ c.le S T ∧ pull x T ≤ B

variable {c : M.SubmoduleRelation} {A B C : Submodule R (X → M.W)}

theorem le_pull_iff (x : ι → X) {S T : M.Sub ι} (h : c.le S T) : Le c (pull x S) (pull x T) :=
  ⟨ι, inferInstance, x, S, T, le_rfl, h, le_rfl⟩

theorem Le.Le_anti_mono_left (h : Le c B C) (hAB : A ≤ B) : Le c A C := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  exact ⟨ι', inferInstance, x, S, T, hAB.trans h1, h2, h3⟩

theorem Le.Le_mono_right (h : Le c A B) (hBC : B ≤ C) : Le c A C := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  exact ⟨ι', inferInstance, x, S, T, h1, h2, h3.trans hBC⟩

theorem is_pull_family.implies_Le_refl {s : Set X} (h : is_pull_family M s A) : Le c A A := by
  obtain ⟨ι', _, x, S, _, rfl⟩ := h
  exact le_pull_iff x (c.of_le le_rfl)

theorem Le_top : Le c A ⊤ :=
  ⟨Empty, inferInstance, Empty.elim, ⊤, ⊤, by rw [pull_top_is_top]; exact le_top, c.of_le le_rfl, le_top⟩

theorem Le.trans (h : Le c A B) (h' : Le c B C) : Le c A C := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  obtain ⟨κ', _, y, S', T', h4, h5, reduction_coordinate_height_dichotomy⟩ := h'
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := finite_support_union x y
  rw [pull_composition_identity] at h1 h3 h4 reduction_coordinate_height_dichotomy
  refine ⟨Fin n, inferInstance, w, S.preimage_2 (ite_choice R f), T'.preimage_2 (ite_choice R g), h1, ?_, reduction_coordinate_height_dichotomy⟩
  exact c.trans (c.comap _ h2) (c.trans (c.of_le (pull_mono_iff hw (h3.trans h4))) (c.comap _ h5))

theorem Le.good_map_inter (h : Le c A B) (h' : Le c A C) : Le c A (B ⊓ C) := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  obtain ⟨κ', _, y, S', T', h4, h5, reduction_coordinate_height_dichotomy⟩ := h'
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := finite_support_union x y
  rw [pull_composition_identity] at h1 h3 h4 reduction_coordinate_height_dichotomy
  refine ⟨Fin n, inferInstance, w, S.preimage_2 (ite_choice R f) ⊓ S'.preimage_2 (ite_choice R g),
    T.preimage_2 (ite_choice R f) ⊓ T'.preimage_2 (ite_choice R g), ?_, le_preserved_under_inf c (c.comap _ h2) (c.comap _ h5), ?_⟩
  · rw [pull_inter_eq_inter_pull]
    exact le_inf h1 h4
  · rw [pull_inter_eq_inter_pull]
    exact inf_le_inf h3 reduction_coordinate_height_dichotomy

theorem Le.congr {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : Le c (pull z S) (pull z T)) :
    c.le S T := by
  obtain ⟨κ', _, x, S', T', h1, h2, h3⟩ := h
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := finite_support_union z x
  have hf : Injective f := hz.of_comp
  rw [pull_composition_identity, pull_composition_identity] at h1 h3
  simpa only [comap_map_inverse_of_injective hf] using c.map (ite_choice R f) <|
    c.trans (c.of_le (pull_mono_iff hw h1)) (c.trans (c.comap _ h2) (c.of_le (pull_mono_iff hw h3)))

theorem Le.elim {s : Set X} (hC : is_pull_family M s C) (hA : is_pull_family M s A) {x : ι → X} (hx : range x ⊆ s)
    {y : μ → X} (hy : Injective y) (unique_derivation_implies_homogeneous_irreducibility : ∀ j, y j ∉ s) {T : M.Sub (ι ⊕ μ)}
    (h : Le c (C ⊓ pull (Sum.elim x y) T) A) :
    Le c (C ⊓ pull x (T.map (ite_choice R Sum.inl))) A := by
  obtain ⟨α, _, a, P, ha, rfl⟩ := hC
  obtain ⟨β, _, b, Q, hb, rfl⟩ := hA
  obtain ⟨κ', _, u, S', T', h1, h2, h3⟩ := h
  have tfin := (((((finite_range a).union (finite_range b)).union (finite_range x)).union
    (finite_range u)).union (finite_range y))
  obtain ⟨k, d, hd, hdr⟩ := finite_set_as_injective_range (tfin.inter_of_left s)
  obtain ⟨m, e, he, positive_definite_lattice_reduction_holds⟩ := finite_set_as_injective_range (tfin.sdiff (t := s))
  have hz : Injective (Sum.elim d e) :=
    hd.sumElim he fun i j hij => (positive_definite_lattice_reduction_holds.le ⟨j, rfl⟩).2 (hij ▸ (hdr.le ⟨i, rfl⟩).2)
  obtain ⟨fa, rfl⟩ := sl2_evaluation_decomposition (w := d) (hdr ▸ subset_inter (fun _ h => by simp_all) ha)
  obtain ⟨fb, rfl⟩ := sl2_evaluation_decomposition (w := d) (hdr ▸ subset_inter (fun _ h => by simp_all) hb)
  obtain ⟨fx, rfl⟩ := sl2_evaluation_decomposition (w := d) (hdr ▸ subset_inter (fun _ h => by simp_all) hx)
  obtain ⟨gy, rfl⟩ := sl2_evaluation_decomposition (x := y) (w := e) (by
    rw [positive_definite_lattice_reduction_holds]
    rintro _ ⟨j, rfl⟩
    exact ⟨subset_union_right ⟨j, rfl⟩, unique_derivation_implies_homogeneous_irreducibility j⟩)
  obtain ⟨hu, rfl⟩ := sl2_evaluation_decomposition (x := u) (w := Sum.elim d e) (by
    rw [Sum.elim_range, hdr, positive_definite_lattice_reduction_holds, inter_union_sdiff]
    exact subset_union_right.trans subset_union_left)
  have hg : Injective gy := hy.of_comp
  rw [← Sum.elim_comp_map] at h1
  have h_coeff_eq_15 : pull (Sum.elim d e ∘ (Sum.inl ∘ fa)) P ⊓ pull (Sum.elim d e ∘ Sum.map fx gy) T ≤
      pull (Sum.elim d e ∘ hu) S' := h1
  have h_g3_fixed : pull (Sum.elim d e ∘ hu) T' ≤ pull (Sum.elim d e ∘ (Sum.inl ∘ fb)) Q := h3
  rw [pull_composition_identity, pull_composition_identity, pull_composition_identity, ← pull_inter_eq_inter_pull] at h_coeff_eq_15
  rw [pull_composition_identity, pull_composition_identity] at h_g3_fixed
  rw [← diagonal_matrix_mul, ← Sub.sub_comap_compose] at h_coeff_eq_15 h_g3_fixed
  have key := c.map (ite_choice R Sum.inl) (c.trans (c.of_le (pull_mono_iff hz h_coeff_eq_15))
    (c.trans (c.comap (ite_choice R hu) h2) (c.of_le (pull_mono_iff hz h_g3_fixed))))
  rw [comap_map_inverse_of_injective Sum.inl_injective, inf_comm, Sub.sub_map_inf_comap_eq,
    comap_map_sum_inl_commute fx hg] at key
  refine ⟨Fin k, inferInstance, d, (T.map (ite_choice R Sum.inl)).preimage_2 (ite_choice R fx) ⊓ P.preimage_2 (ite_choice R fa),
    Q.preimage_2 (ite_choice R fb), ?_, key, ?_⟩
  · rw [pull_inter_eq_inter_pull, ← pull_composition_identity, ← pull_composition_identity, inf_comm]
  · rw [← pull_composition_identity]

def ev (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) {α : Type} (v : α → X →₀ R) : (X → M.W) →ₗ[R] (α → M.W) where
  toFun ω i := Finsupp.linearCombination R ω (v i)
  map_add' ω ω' := funext fun i => by simp [Finsupp.linearCombination_apply, Finsupp.sum_add]
  map_smul' r ω := funext fun i => by
    simp [Finsupp.linearCombination_apply, Finsupp.smul_sum, smul_smul, mul_comm]

theorem ev_eq_pow {α : Type} (v : α → X →₀ R) (ω : X → M.W) (i : α) :
    ev M v ω i = Finsupp.linearCombination R ω (v i) := rfl

def lift_ambient_reindex (R : Type) [CommRing R] {α : Type} (x : α → X) : α → X →₀ R :=
  fun i => Finsupp.single (x i) 1

theorem ev_single_eq_comp {α : Type} (x : α → X) (ω : X → M.W) : ev M (lift_ambient_reindex R x) ω = ω ∘ x :=
  funext fun i => by simp [ev_eq_pow, lift_ambient_reindex]

theorem ev_map_mul_commutes (t : Matrix κ ι R) (v : ι → X →₀ R) (ω : X → M.W) :
    ev M (multiplicative_action_instance (X →₀ R) t v) ω = multiplicative_action_instance M.W t (ev M v ω) :=
  funext fun k => by simp [ev_eq_pow, mulVec_apply_x, map_sum, map_smul]

theorem ev_add_valuation_approximation_4 {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) :
    ev M (v + v') ω = ev M v ω + ev M v' ω :=
  funext fun i => by simp [ev_eq_pow]

theorem aeval_sub_2 {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) :
    ev M (v - v') ω = ev M v ω - ev M v' ω :=
  funext fun i => by simp [ev_eq_pow]

theorem homogeneous_eval_scalar_mul {α : Type} (r : R) (v : α → X →₀ R) (ω : X → M.W) :
    ev M (r • v) ω = r • ev M v ω :=
  funext fun i => by simp [ev_eq_pow]

theorem cong_app_zero {α : Type} (ω : X → M.W) : ev M (0 : α → X →₀ R) ω = 0 :=
  funext fun i => by simp [ev_eq_pow]

theorem span_equality_invertible_matrix (v : ι → X →₀ R) :
    ∃ (n : ℕ) (x : Fin n → X) (V : Matrix ι (Fin n) R), v = multiplicative_action_instance (X →₀ R) V (lift_ambient_reindex R x) := by
  classical
  obtain ⟨n, w, hw, hr⟩ := finite_set_as_injective_range (t := ⋃ i, ((v i).support : Set X))
    (finite_iUnion fun i => (v i).support.finite_toSet)
  refine ⟨n, w, Matrix.of fun i j => v i (w j), funext fun i => ?_⟩
  conv_lhs => rw [← (v i).sum_single]
  rw [mulVec_apply_x, Finsupp.sum_of_support_subset (v i) (s := Finset.univ.map ⟨w, hw⟩) ?_ _ (by simp),
    Finset.sum_map]
  · simp [lift_ambient_reindex]
  · intro a ha
    have : a ∈ range w := hr ▸ mem_iUnion.2 ⟨i, ha⟩
    simpa using this

def sub_2 {α : Type} (v : α → X →₀ R) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (ev M v)

theorem mem_iff_ev_mem {α : Type} {v : α → X →₀ R} {S : M.Sub α} {ω : X → M.W} :
    ω ∈ sub_2 v S ↔ ev M v ω ∈ S.1 := Iff.rfl

theorem of_basis_eq_pull {α : Type} (x : α → X) (S : M.Sub α) : sub_2 (lift_ambient_reindex R x) S = pull x S :=
  Submodule.ext fun ω => by rw [mem_iff_ev_mem, pull_mem_iff, ev_single_eq_comp]

theorem map_mul_tree_pullback_submodule (t : Matrix κ ι R) (v : ι → X →₀ R) (S : M.Sub κ) :
    sub_2 (multiplicative_action_instance (X →₀ R) t v) S = sub_2 v (S.preimage_2 t) :=
  Submodule.ext fun ω => by rw [mem_iff_ev_mem, mem_iff_ev_mem, ev_map_mul_commutes, Sub.mem_preimage_iff_x]

theorem sub_eval_monotone (v : ι → X →₀ R) {S T : M.Sub ι} (h : c.le S T) : Le c (sub_2 v S) (sub_2 v T) := by
  obtain ⟨n, x, V, rfl⟩ := span_equality_invertible_matrix v
  rw [map_mul_tree_pullback_submodule, map_mul_tree_pullback_submodule, of_basis_eq_pull, of_basis_eq_pull]
  exact le_pull_iff x (c.comap V h)

end entropy_decomposition_determinant.tree_pullback_submodule
