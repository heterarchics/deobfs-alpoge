import Mathlib
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.smooth_etale_schemes
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.scheme_tower_projection
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem comap_support_subset_preimage {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (D : X.IdealSheafData) :
    ((D.comap π).support : Set ↥X₁) ⊆ ⇑π ⁻¹' (D.support : Set ↥X) := by
  simp

theorem transform_support_subset_preimage {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    ((ideal_sheaf_data_ker_of_morphism π Z D).support : Set ↥X₁) ⊆ ⇑π ⁻¹' (D.support : Set ↥X) := by
  refine subset_trans ?_ (comap_support_subset_preimage π D)
  intro x hx
  have h1 : stalk_ideal (ideal_sheaf_data_ker_of_morphism π Z D) x ≠ ⊤ :=
    (mem_support_iff_stalk_ne_top (ideal_sheaf_data_ker_of_morphism π Z D) x).mp hx
  have h2 : stalk_ideal (D.comap π) x ≤ stalk_ideal (ideal_sheaf_data_ker_of_morphism π Z D) x :=
    stalk_ideal_monotone (comap_ideal_le_ideal_sheaf_map π Z D) x
  have h3 : stalk_ideal (D.comap π) x ≠ ⊤ := by
    intro htop
    rw [htop, top_le_iff] at h2
    exact h1 h2
  exact (mem_support_iff_stalk_ne_top (D.comap π) x).mpr h3

section Base

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}

@[simp]
theorem tale_chart_data.restriction_map_compatibility {U : X.Opens} {n : ℕ} (c : tale_chart_data p U n)
    {V : X.Opens} (hVU : V ≤ U) :
    (c.restrict_embedding_to_smaller_subalgebra hVU).map = X.homOfLE hVU ≫ c.map :=
  c.tale_chart_restrict_map_eq hVU

theorem tale_chart_data.chart_restrict_comap {U : X.Opens} {n : ℕ} (c : tale_chart_data p U n)
    {V : X.Opens} (hVU : V ≤ U) (S : Finset (Fin n)) :
    (c.restrict_embedding_to_smaller_subalgebra hVU).pullback_ideal S = (c.pullback_ideal S).comap (X.homOfLE hVU) := by
  rw [tale_chart_data.pullback_ideal_eq, tale_chart_data.pullback_ideal_eq, c.tale_chart_restrict_map_eq hVU]
  simp only [Scheme.IdealSheafData.comap_comp]

private theorem list_append_option_index.{v} {α : Type v} (L₂ : List α) :
    ∀ (L₁ : List α) (i : ℕ), (L₁ ++ L₂)[L₁.length + i]? = L₂[i]? := by
  intro L₁
  induction L₁ with
  | nil => intro i; simp
  | cons b L ih =>
      intro i
      have hlen : (b :: L).length + i = (L.length + i) + 1 := by
        simp only [List.length_cons]; omega
      rw [List.cons_append, hlen, List.getElem?_cons_succ]
      exact ih i

private theorem list_append_get_tail.{v} {α : Type v} (L₁ L₂ : List α) (i : ℕ)
    (hi : i < L₂.length) (hi' : L₁.length + i < (L₁ ++ L₂).length) :
    (L₁ ++ L₂)[L₁.length + i]'hi' = L₂[i]'hi := by
  have h1 := list_append_option_index L₂ L₁ i
  rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi] at h1
  exact Option.some.inj h1

theorem locally_generated_by_chart.relation_drop_prefix {Z : X.IdealSheafData} {L₁ L₂ : List X.IdealSheafData}
    (h : locally_generated_by_chart p Z (L₁ ++ L₂)) : locally_generated_by_chart p Z L₂ := by
  refine intro_3 ?_
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, morphism_evaluation_at_points⟩ := h.elim_2 hx
  refine ⟨U, hxU, m, c, fun i => a (L₁.length + i), S, ?_, ?_, ?_, morphism_evaluation_at_points⟩
  · intro i hi j hj t hti main_theorem_conjugation_vanishing
    have hi' : L₁.length + i < (L₁ ++ L₂).length := by
      rw [List.length_append]; omega
    have hj' : L₁.length + j < (L₁ ++ L₂).length := by
      rw [List.length_append]; omega
    have heq := hinj _ hi' _ hj' t hti main_theorem_conjugation_vanishing
    omega
  · intro i hi hni
    have hi' : L₁.length + i < (L₁ ++ L₂).length := by
      rw [List.length_append]; omega
    have h2 := hnone _ hi' hni
    rwa [list_append_get_tail L₁ L₂ i hi hi'] at h2
  · intro i hi t hti
    have hi' : L₁.length + i < (L₁ ++ L₂).length := by
      rw [List.length_append]; omega
    have h2 := hsome _ hi' t hti
    rwa [list_append_get_tail L₁ L₂ i hi hi'] at h2

private theorem relation_cons_disjoint_support {Z : X.IdealSheafData}
    {M : List X.IdealSheafData} (h : locally_generated_by_chart p Z M) {D : X.IdealSheafData}
    (hD : (D.support : Set ↥X) ∩ (Z.support : Set ↥X) = ∅) :
    locally_generated_by_chart p Z (D :: M) := by
  refine intro_3 ?_
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, hZU⟩ := h.elim_2 hx
  have hxD : x ∉ (D.support : Set ↥X) := by
    intro hxD
    have hmem : x ∈ (D.support : Set ↥X) ∩ (Z.support : Set ↥X) := ⟨hxD, hx⟩
    rw [hD] at hmem
    exact hmem
  obtain ⟨V, hVU, hxV, h_third_2⟩ :
      ∃ V : X.Opens, V ≤ U ∧ x ∈ V ∧ ∀ y : ↥X, y ∈ V → y ∉ D.support := by
    refine ⟨⟨(U : Set ↥X) ∩ ((D.support : Set ↥X))ᶜ,
        U.2.inter D.support.2.isOpen_compl⟩, ?_, ⟨hxU, hxD⟩, ?_⟩
    · intro y hy
      exact hy.1
    · intro y hy
      exact hy.2
  refine ⟨V, hxV, m, c.restrict_embedding_to_smaller_subalgebra hVU, fun i => if i = 0 then none else a (i - 1), S,
    ?_, ?_, ?_, ?_⟩
  · intro i hi j hj t hti main_theorem_conjugation_vanishing
    cases i with
    | zero => simp at hti
    | succ i' =>
      cases j with
      | zero => simp at main_theorem_conjugation_vanishing
      | succ j' =>
        have hi' : i' < M.length := by
          simp only [List.length_cons] at hi
          omega
        have hj' : j' < M.length := by
          simp only [List.length_cons] at hj
          omega
        have h_inv_bound_2 : a i' = some t := by simpa using hti
        have a_eq_some : a j' = some t := by simpa using main_theorem_conjugation_vanishing
        have heq := hinj i' hi' j' hj' t h_inv_bound_2 a_eq_some
        omega
  · intro i hi hni
    cases i with
    | zero =>
      refine (ideal_sheaf_localization_eq_top_iff _ V).mpr ?_
      intro y hy
      exact h_third_2 y hy
    | succ i' =>
      have hi' : i' < M.length := by
        simp only [List.length_cons] at hi
        omega
      have ha : a i' = none := by simpa using hni
      have key : ideal_sheaf_data_restrict (M[i']'hi') U = ⊤ := hnone i' hi' ha
      show ideal_sheaf_data_restrict (M[i']'hi') V = ⊤
      rw [ideal_sheaf_localization_compat _ hVU, key]
      simp
  · intro i hi t hti
    cases i with
    | zero => simp at hti
    | succ i' =>
      have hi' : i' < M.length := by
        simp only [List.length_cons] at hi
        omega
      have ha : a i' = some t := by simpa using hti
      have key : ideal_sheaf_data_restrict (M[i']'hi') U = c.pullback_ideal {t} := hsome i' hi' t ha
      show ideal_sheaf_data_restrict (M[i']'hi') V = (c.restrict_embedding_to_smaller_subalgebra hVU).pullback_ideal {t}
      rw [ideal_sheaf_localization_compat _ hVU, key, tale_chart_data.chart_restrict_comap]
  · rw [ideal_sheaf_localization_compat _ hVU, hZU, tale_chart_data.chart_restrict_comap]

theorem locally_generated_by_chart.relation_append_disjoint_support {Z : X.IdealSheafData} {N : List X.IdealSheafData}
    (h : locally_generated_by_chart p Z N) {L : List X.IdealSheafData}
    (hL : ∀ D ∈ L, (D.support : Set ↥X) ∩ (Z.support : Set ↥X) = ∅) :
    locally_generated_by_chart p Z (L ++ N) := by
  revert hL
  induction L with
  | nil =>
      intro _
      exact h
  | cons D L ih =>
      intro hL
      exact relation_cons_disjoint_support
        (ih fun E hE => hL E (List.mem_cons.mpr (Or.inr hE)))
        (hL D (List.mem_cons.mpr (Or.inl rfl)))

end Base

namespace deformation_data_ideal_sheaf_smooth_resolution

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem boundary_length_formula (u : deformation_data_ideal_sheaf_smooth_resolution p I m E) (t : ℕ) (ht : t ≤ u.length) :
    (u.boundary t).length = E.length + t := by
  revert ht
  induction t with
  | zero =>
      intro _
      simp [u.boundary_zero]
  | succ j ih =>
      intro ht
      have hj : j < u.length := ht
      rw [u.h_tower j hj, List.length_append, List.length_map, ih (le_of_lt hj)]
      simp only [List.length_cons, List.length_nil]
      omega

theorem boundary_index_lt_length (u : deformation_data_ideal_sheaf_smooth_resolution p I m E) {t : ℕ} (ht : t ≤ u.length)
    {i : ℕ} (hi : i < E.length) : i < (u.boundary t).length := by
  rw [u.boundary_length_formula t ht]
  omega

theorem boundary_succ_drop_decomposition (u : deformation_data_ideal_sheaf_smooth_resolution p I m E) {t : ℕ} (ht : t < u.length)
    (n : ℕ) (hn : n ≤ (u.boundary t).length) :
    (u.boundary (t + 1)).drop n =
      ((u.boundary t).drop n).map (ideal_sheaf_data_ker_of_morphism (u.map t) (u.center t)) ++
        [ideal_sheaf_data_comap (u.map t) (u.center t)] := by
  have hlen : n ≤ ((u.boundary t).map (ideal_sheaf_data_ker_of_morphism (u.map t) (u.center t))).length := by
    rw [List.length_map]
    exact hn
  rw [u.h_tower t ht, List.drop_append_of_le_length hlen, ← List.map_drop]

theorem boundary_support_preimage_subset (u : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (hN : ∀ i ≤ u.length, IsLocallyNoetherian (u.obj i)) {t : ℕ} (ht : t < u.length) :
    ⇑(u.map t) ⁻¹' (⋃ D ∈ u.boundary t, (D.support : Set ↥(u.obj t))) ⊆
      ⋃ D ∈ u.boundary (t + 1), (D.support : Set ↥(u.obj (t + 1))) := by
  have h_shift_integrality : IsLocallyNoetherian (u.obj (t + 1)) := hN (t + 1) ht
  intro x hx
  obtain ⟨D, hD, mem_preimage_witness⟩ := Set.mem_iUnion₂.mp (Set.mem_preimage.mp hx)
  have hxD : ⇑(u.map t) x ∈ ((D.support : Set ↥(u.obj t))) := mem_preimage_witness
  by_cases hc : ⇑(u.map t) x ∈ ((u.center t).support : Set ↥(u.obj t))
  · have hmem : ideal_sheaf_data_comap (u.map t) (u.center t) ∈ u.boundary (t + 1) := by
      rw [u.h_tower t ht, List.mem_append]
      exact Or.inr (List.mem_singleton_self _)
    have h2 : x ∈ ((ideal_sheaf_data_comap (u.map t) (u.center t)).support : Set ↥(u.obj (t + 1))) := by
      rw [ideal_sheaf_data_comap_eq]
      have q_exists : ((((u.center t).comap (u.map t)).support) : Set ↥(u.obj (t + 1)))
          = ⇑(u.map t) ⁻¹' ((u.center t).support : Set ↥(u.obj t)) := by
        simp
      rw [q_exists]
      exact hc
    exact Set.mem_iUnion₂.mpr ⟨_, hmem, h2⟩
  · have hmem : ideal_sheaf_data_ker_of_morphism (u.map t) (u.center t) D ∈ u.boundary (t + 1) := by
      rw [u.h_tower t ht, List.mem_append]
      refine Or.inl ?_
      rw [List.mem_map]
      exact ⟨D, hD, rfl⟩
    have h2 : x ∈ ((ideal_sheaf_data_ker_of_morphism (u.map t) (u.center t) D).support : Set ↥(u.obj (t + 1))) := by
      rw [ideal_sheaf_map_support_eq_closure (u.map t) (u.center t) D]
      exact subset_closure (Set.mem_preimage.mpr (Set.mem_sdiff_of_mem hxD hc))
    exact Set.mem_iUnion₂.mpr ⟨_, hmem, h2⟩

private theorem ideal_sheaf_data_cancel {Y Y' : Scheme.{u}} {π : Y' ⟶ Y}
    {Z : Y.IdealSheafData} (h : normalized_blowup π Z) (n : ℕ) {A B : Y'.IdealSheafData}
    (e : ideal_sheaf_data_comap π Z ^ n * A = ideal_sheaf_data_comap π Z ^ n * B) : A = B := by
  rw [ideal_sheaf_data_comap_eq] at e
  exact ideal_sheaf_pow_mul_cancel h.1 n e

private theorem proj_eq_tower_proj (u : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ) :
    u.proj i = u.toscheme_tower.proj i := by
  induction i with
  | zero => rw [u.proj_zero, scheme_tower.proj_zero_2]
  | succ j ih => rw [u.proj_succ j, scheme_tower.proj_succ, ih]

private theorem boundary_eq_tower_boundary_tower_step_data_construction (u : deformation_data_ideal_sheaf_smooth_resolution p I m E) :
    ∀ i, i ≤ u.length → u.toscheme_tower.iterated_boundary_list E i = u.boundary i := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [scheme_tower.iterated_boundary_list_zero, u.boundary_zero]
  | succ j ih =>
      intro hj
      have h_j_lt_w : j < u.length := hj
      rw [scheme_tower.iterated_boundary_list_succ, ih (le_of_lt h_j_lt_w), u.h_tower j h_j_lt_w]

private theorem ideal_eq_tower_ideal (u : deformation_data_ideal_sheaf_smooth_resolution p I m E) :
    ∀ i, i ≤ u.length → u.toscheme_tower.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m i = u.ideal i := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [scheme_tower.iterated_ideal_base_case, u.derivation_closed_ideal_is_zero]
  | succ j ih =>
      intro hj
      have h_j_lt_w : j < u.length := hj
      have h_bounded_growth_3 : u.toscheme_tower.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m j = u.ideal j := ih (le_of_lt h_j_lt_w)
      have hex : ∃ B : (u.obj (j + 1)).IdealSheafData,
          ideal_sheaf_data_comap (u.map j) (u.center j) ^ m * B =
            (u.toscheme_tower.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m j).comap (u.map j) := by
        refine ⟨u.ideal (j + 1), ?_⟩
        rw [h_bounded_growth_3]
        exact u.tower_index_bound j h_j_lt_w
      have key := u.toscheme_tower.iterated_ideal_divisibility I m j hex
      refine ideal_sheaf_data_cancel (u.blowup_map j h_j_lt_w) m ?_
      rw [key, h_bounded_growth_3]
      exact (u.tower_index_bound j h_j_lt_w).symm

theorem tower_satisfies_condition_tower_step_data_construction (u : deformation_data_ideal_sheaf_smooth_resolution p I m E) : u.toscheme_tower.tower_conditions p I m E := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨u.ideal (i + 1), ?_⟩
    rw [ideal_eq_tower_ideal u i (le_of_lt hi)]
    exact u.tower_index_bound i hi
  · intro i hi
    rw [ideal_eq_tower_ideal u i (le_of_lt hi)]
    exact u.h_tower_cond i hi
  · intro i hi
    have h := u.boundary_chart_smooth_morphism i hi
    rwa [proj_eq_tower_proj u i] at h
  · intro i hi
    have h := u.boundary_chart_satisfies_condition i hi
    rwa [proj_eq_tower_proj u i, ← boundary_eq_tower_boundary_tower_step_data_construction u i (le_of_lt hi)] at h

private theorem map_append_getElem_option.{v, w} {α : Type v} {β : Type w} (f : α → β) (T : List β) :
    ∀ (L : List α) (i : ℕ), i < L.length → (List.map f L ++ T)[i]? = Option.map f (L[i]?) := by
  intro L
  induction L with
  | nil =>
      intro i hi
      simp at hi
  | cons a L ih =>
      intro i hi
      cases i with
      | zero => simp
      | succ j =>
          have hj : j < L.length := by
            simp only [List.length_cons] at hi
            omega
          simp only [List.map_cons, List.cons_append, List.getElem?_cons_succ]
          exact ih j hj

private theorem map_append_getElem.{v, w} {α : Type v} {β : Type w} (f : α → β)
    (L : List α) (T : List β) (i : ℕ) (hi : i < L.length)
    (hi' : i < (List.map f L ++ T).length) :
    (List.map f L ++ T)[i]'hi' = f (L[i]'hi) := by
  have h := map_append_getElem_option f T L i hi
  rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi] at h
  simpa using h

theorem disjoint_support_persists (u : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (hdesc : ∀ t < u.length,
      ideal_sheaf_vanishing_set (u.ideal (t + 1)) m ⊆ ⇑(u.map t) ⁻¹' ideal_sheaf_vanishing_set (u.ideal t) m)
    {i : ℕ} (hi : i < E.length) {r : ℕ} (hr : r ≤ u.length)
    (hsep : ideal_sheaf_vanishing_set (u.ideal r) m ∩
        ((((u.boundary r)[i]'(u.boundary_index_lt_length hr hi)).support :
          Set ↥(u.obj r))) = ∅) :
    ∀ t, r ≤ t → ∀ ht : t ≤ u.length,
      ideal_sheaf_vanishing_set (u.ideal t) m ∩
        ((((u.boundary t)[i]'(u.boundary_index_lt_length ht hi)).support :
          Set ↥(u.obj t))) = ∅ := by
  intro t monic_root_height_bound
  induction t, monic_root_height_bound using Nat.le_induction with
  | base =>
      intro ht
      exact hsep
  | succ t monic_root_height_bound ih =>
      intro ht
      have t_lt_length : t < u.length := ht
      have ihy := ih (le_of_lt t_lt_length)
      have hxl : i < (u.boundary t).length :=
        u.boundary_index_lt_length (le_of_lt t_lt_length) hi
      have h_drop_len : i < (List.map (ideal_sheaf_data_ker_of_morphism (u.map t) (u.center t)) (u.boundary t)
          ++ [ideal_sheaf_data_comap (u.map t) (u.center t)]).length := by
        rw [List.length_append, List.length_map]
        omega
      have rank_composition_eq : (u.boundary (t + 1))[i]'(u.boundary_index_lt_length ht hi)
          = ideal_sheaf_data_ker_of_morphism (u.map t) (u.center t) ((u.boundary t)[i]'hxl) := by
        refine Eq.trans (List.getElem_of_eq (u.h_tower t t_lt_length)
          (u.boundary_index_lt_length ht hi)) ?_
        exact map_append_getElem (ideal_sheaf_data_ker_of_morphism (u.map t) (u.center t))
          (u.boundary t) [ideal_sheaf_data_comap (u.map t) (u.center t)] i hxl h_drop_len
      refine Set.eq_empty_of_subset_empty ?_
      rintro x ⟨hx1, hx2⟩
      rw [rank_composition_eq] at hx2
      have j_inv_variant_div : ⇑(u.map t) x ∈ ideal_sheaf_vanishing_set (u.ideal t) m :=
        Set.mem_preimage.mp (hdesc t t_lt_length hx1)
      have h_mem_support : ⇑(u.map t) x ∈ ((((u.boundary t)[i]'hxl).support : Set ↥(u.obj t))) :=
        Set.mem_preimage.mp
          (transform_support_subset_preimage (u.map t) (u.center t)
            ((u.boundary t)[i]'hxl) hx2)
      have hfalse : (⇑(u.map t) x) ∈ (∅ : Set ↥(u.obj t)) := by
        rw [← ihy]
        exact Set.mem_inter j_inv_variant_div h_mem_support
      simp at hfalse

end deformation_data_ideal_sheaf_smooth_resolution

end ideal_sheaf_smooth_resolution

end
