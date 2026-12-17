import Mathlib
import Background.smooth_subscheme_covering
import Background.affine_open_ideal_vars
import Background.smooth_etale_schemes
import Background.ideal_sheaf_localization_4

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

private def add_one_index (j i : ℕ) : ℕ := if i < j then i else i + 1

private theorem skip_index_ne_j (j i : ℕ) : add_one_index j i ≠ j := by
  unfold add_one_index
  split_ifs with h <;> omega

private theorem erase_index_injective (j i i' : ℕ) (h : add_one_index j i = add_one_index j i') : i = i' := by
  unfold add_one_index at h
  split_ifs at h <;> omega

private theorem erase_index_nth_eq {α : Type u} (l : List α) (j i : ℕ)
    (hi : i < (l.eraseIdx j).length) (hs : add_one_index j i < l.length) :
    (l.eraseIdx j)[i]'hi = l[add_one_index j i]'hs := by
  unfold add_one_index at hs ⊢
  rw [List.getElem_eraseIdx]
  split <;> simp [*]

private def complement_index (m : ℕ) (S : Finset (Fin m)) (s : Fin m) : Option (Fin (m - S.card)) :=
  if hs : s ∈ S then none else some (Classical.choose (fin_compl_order_embedding_surjective_onto_compl m S hs))

private theorem complement_index_none_iff_mem (m : ℕ) (S : Finset (Fin m)) (s : Fin m)
    (h : complement_index m S s = none) : s ∈ S := by
  by_contra hs
  unfold complement_index at h
  rw [dif_neg hs] at h
  simp at h

private theorem complement_index_inverse (m : ℕ) (S : Finset (Fin m)) (s : Fin m)
    (u : Fin (m - S.card)) (h : complement_index m S s = some u) : fin_compl_order_embedding m S u = s := by
  by_cases hs : s ∈ S
  · exfalso
    unfold complement_index at h
    rw [dif_pos hs] at h
    simp at h
  · unfold complement_index at h
    rw [dif_neg hs] at h
    have hu : Classical.choose (fin_compl_order_embedding_surjective_onto_compl m S hs) = u := Option.some.inj h
    rw [← hu]
    exact Classical.choose_spec (fin_compl_order_embedding_surjective_onto_compl m S hs)

private def complement_index_compose {m : ℕ} (S : Finset (Fin m)) (j : ℕ) (a : ℕ → Option (Fin m))
    (i : ℕ) : Option (Fin (m - S.card)) :=
  (a (add_one_index j i)).bind (complement_index m S)

private theorem complement_index_compose_some {m : ℕ} (S : Finset (Fin m)) (j : ℕ)
    (a : ℕ → Option (Fin m)) (i : ℕ) (u : Fin (m - S.card))
    (h : complement_index_compose S j a i = some u) : a (add_one_index j i) = some (fin_compl_order_embedding m S u) := by
  rcases hs : a (add_one_index j i) with _ | s
  · exfalso
    unfold complement_index_compose at h
    rw [hs] at h
    simp at h
  · have h' : complement_index m S s = some u := by
      unfold complement_index_compose at h
      rw [hs] at h
      exact h
    rw [complement_index_inverse m S s u h']

private theorem complement_index_compose_none {m : ℕ} (S : Finset (Fin m)) (j : ℕ)
    (a : ℕ → Option (Fin m)) (i : ℕ) (h : complement_index_compose S j a i = none) :
    a (add_one_index j i) = none ∨ ∃ s, a (add_one_index j i) = some s ∧ s ∈ S := by
  rcases hs : a (add_one_index j i) with _ | s
  · exact Or.inl rfl
  · refine Or.inr ⟨s, rfl, ?_⟩
    have h' : complement_index m S s = none := by
      unfold complement_index_compose at h
      rw [hs] at h
      exact h
    exact complement_index_none_iff_mem m S s h'

theorem well_behaved_ideal_sheaf_data_intro {Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (L : List Y.IdealSheafData)
    (h : ∀ x : ↥Y, ∃ (U : Y.Opens) (_ : x ∈ U) (m : ℕ) (c : tale_chart_data q U m)
      (a : ℕ → Option (Fin m)),
      (∀ i < L.length, ∀ i' < L.length, ∀ t : Fin m, a i = some t → a i' = some t → i = i') ∧
      (∀ (i : ℕ) (hi : i < L.length), a i = none → ideal_sheaf_data_restrict L[i] U = ⊤) ∧
      (∀ (i : ℕ) (hi : i < L.length) (t : Fin m),
        a i = some t → ideal_sheaf_data_restrict L[i] U = c.pullback_ideal {t})) :
    tale_covering_condition q L := by
  refine (tale_covering_condition_iff q L).mpr ⟨?_, fun x => intro_2 (h x)⟩
  intro D hD
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hD
  refine ideal_sheaf_data_property_from_local_condition _ ?_
  intro x
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := h x
  refine ⟨U, hxU, m, c, ?_⟩
  rcases hai : a i with _ | t
  · exact Or.inl (h2 i hi hai)
  · exact Or.inr ⟨t, h3 i hi t hai⟩

theorem well_behaved_ideal_sheaf_data_subscheme {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : tale_covering_condition p E)
    (j : ℕ) (hj : j < E.length) (z : ↥((E[j]'hj).subscheme)) :
    ∃ (U : ((E[j]'hj).subscheme).Opens) (_ : z ∈ U) (m : ℕ)
      (c : tale_chart_data ((E[j]'hj).subschemeι ≫ p) U m) (a : ℕ → Option (Fin m)),
      (∀ i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length,
        ∀ i' < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length,
        ∀ t : Fin m, a i = some t → a i' = some t → i = i') ∧
      (∀ (i : ℕ) (hi : i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length),
        a i = none →
          ideal_sheaf_data_restrict (((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι)[i]) U = ⊤) ∧
      (∀ (i : ℕ) (hi : i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length)
        (t : Fin m), a i = some t →
          ideal_sheaf_data_restrict (((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι)[i]) U =
            c.pullback_ideal {t}) := by
  classical
  obtain ⟨-, hpos⟩ := (tale_covering_condition_iff p E).mp hE
  have hx : (E[j]'hj).subschemeι.base z ∈ (E[j]'hj).support := by
    have hmem : (E[j]'hj).subschemeι.base z ∈ Set.range (E[j]'hj).subschemeι.base :=
      Set.mem_range_self z
    simpa using hmem
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := (hpos ((E[j]'hj).subschemeι.base z)).elim_2
  obtain ⟨V, bounded_analytic, hxV, hVU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxU
  have hV : IsAffineOpen V := bounded_analytic
  rcases haj : a j with _ | t
  · refine absurd hx ?_
    refine AlgebraicGeometry.Scheme.IdealSheafData.comap_top_not_mem_support _ ?_ hxU
    rw [← ideal_sheaf_data_restrict_eq_comap]
    exact h2 j hj haj
  · have hz_span : z ∈ (E[j]'hj).subschemeι ⁻¹ᵁ V := hxV
    have h_sum_ne_top : ∀ (i : ℕ) (hi : i < E.length), a i = none → ideal_sheaf_data_restrict (E[i]'hi) V = ⊤ :=
      fun i hi hn => section_top_restriction_top _ hVU (h2 i hi hn)
    have h_injective_map : ∀ (i : ℕ) (hi : i < E.length) (s : Fin m), a i = some s →
        ideal_sheaf_data_restrict (E[i]'hi) V = (c.restrict_embedding_to_smaller_subalgebra hVU).pullback_ideal {s} :=
      fun i hi s aeval_homogeneous_scaling_span_integrality_transcendence => section_restriction_compat hVU c (E[i]'hi) {s} (h3 i hi s aeval_homogeneous_scaling_span_integrality_transcendence)
    have h_proper_analytic : ideal_sheaf_data_restrict (E[j]'hj) V = (c.restrict_embedding_to_smaller_subalgebra hVU).pullback_ideal {t} := h_injective_map j hj t haj
    have hlen : ∀ i, i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length →
        add_one_index j i < E.length := by
      intro i hi
      rw [List.length_map] at hi
      have h0 := List.length_eraseIdx_add_one hj
      unfold add_one_index
      split_ifs with hc <;> omega
    have helem : ∀ (i : ℕ)
        (hi : i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length),
        ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι)[i]'hi =
          (E[add_one_index j i]'(hlen i hi)).comap (E[j]'hj).subschemeι := by
      intro i hi
      have hi' : i < (E.eraseIdx j).length := by
        rw [List.length_map] at hi
        exact hi
      have he : (E.eraseIdx j)[i]'hi' = E[add_one_index j i]'(hlen i hi) :=
        erase_index_nth_eq E j i hi' (hlen i hi)
      rw [List.getElem_map]
      exact congrArg (fun D => D.comap (E[j]'hj).subschemeι) he
    refine ⟨(E[j]'hj).subschemeι ⁻¹ᵁ V, hz_span, m - ({t} : Finset (Fin m)).card,
      (c.restrict_embedding_to_smaller_subalgebra hVU).chart_restrict_ideal_sheaf_smooth_resolution_3 hV (E[j]'hj) {t} h_proper_analytic,
      complement_index_compose {t} j a, ?_, ?_, ?_⟩
    · intro i hi i' hi' u hu hu'
      exact erase_index_injective j i i'
        (h1 (add_one_index j i) (hlen i hi) (add_one_index j i') (hlen i' hi')
          (fin_compl_order_embedding m {t} u) (complement_index_compose_some {t} j a i u hu)
          (complement_index_compose_some {t} j a i' u hu'))
    · intro i hi hn
      rw [helem i hi]
      rcases complement_index_compose_none {t} j a i hn with hnone | ⟨s, hsome, aeval_membership_2⟩
      · exact comap_preserves_trivial_ideal (E[j]'hj) V _
          (h_sum_ne_top (add_one_index j i) (hlen i hi) hnone)
      · exfalso
        have h0 : a (add_one_index j i) = some t := by
          rw [hsome, Finset.mem_singleton.mp aeval_membership_2]
        exact skip_index_ne_j j i (h1 (add_one_index j i) (hlen i hi) j hj t h0 haj)
    · intro i hi u hu
      rw [helem i hi]
      exact (c.restrict_embedding_to_smaller_subalgebra hVU).comap_ideal_sheaf_singleton hV (E[j]'hj) {t} h_proper_analytic u
        (E[add_one_index j i]'(hlen i hi))
        (h_injective_map (add_one_index j i) (hlen i hi) (fin_compl_order_embedding m {t} u)
          (complement_index_compose_some {t} j a i u hu))

theorem well_behaved_ideal_sheaf_data_erase {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : tale_covering_condition p E)
    (j : ℕ) (hj : j < E.length) :
    tale_covering_condition ((E[j]'hj).subschemeι ≫ p)
      ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι) :=
  well_behaved_ideal_sheaf_data_intro ((E[j]'hj).subschemeι ≫ p)
    ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι)
    (well_behaved_ideal_sheaf_data_subscheme p E hE j hj)

theorem well_behaved_ideal_sheaf_data_take {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : tale_covering_condition p E)
    (n : ℕ) : tale_covering_condition p (E.take n) := by
  obtain ⟨aeval_homogeneous_scaling_span_integrality_transcendence, hpos⟩ := (tale_covering_condition_iff p E).mp hE
  have hlen : (E.take n).length ≤ E.length := List.length_take_le' ..
  refine (tale_covering_condition_iff p (E.take n)).mpr
    ⟨fun D hD => aeval_homogeneous_scaling_span_integrality_transcendence D (List.mem_of_mem_take hD), fun x => ?_⟩
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := (hpos x).elim_2
  refine intro_2 ⟨U, hxU, m, c, a, ?_, ?_, ?_⟩
  · intro i hi i' hi' t hai h_eq_5
    exact h1 i (lt_of_lt_of_le hi hlen) i' (lt_of_lt_of_le hi' hlen) t hai h_eq_5
  · intro i hi hn
    rw [List.getElem_take]
    exact h2 i _ hn
  · intro i hi t hai
    rw [List.getElem_take]
    exact h3 i _ t hai

theorem well_behaved_ideal_sheaf_data_erase_eq {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : tale_covering_condition p E)
    (j : ℕ) (hj : j < E.length) (D : X.IdealSheafData) (hD : E[j]'hj = D) :
    tale_covering_condition (D.subschemeι ≫ p)
      ((E.eraseIdx j).map fun F => F.comap D.subschemeι) := by
  subst hD
  exact well_behaved_ideal_sheaf_data_erase p E hE j hj

theorem well_behaved_ideal_sheaf_data_erase_take {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : tale_covering_condition p E)
    (j : ℕ) (hj : j < E.length) (n : ℕ) :
    tale_covering_condition ((E[j]'hj).subschemeι ≫ p)
      (((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).take n) :=
  well_behaved_ideal_sheaf_data_take _ _ (well_behaved_ideal_sheaf_data_erase p E hE j hj) n

end ideal_sheaf_smooth_resolution

end
