import Mathlib
import Background.blowup_factorization
import Background.closed_immersion_pullback
import Background.ideal_sheaf_cover_invariants
import Background.irreducible_decomp_ideal_sheaf
import Background.finset_lex_order_preservation
import Background.iso_comap_blowup
import Background.scheme_dim_torsion_data

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

namespace ideal_sheaf_list_equivalence

structure IdealSheafDataListEquiv {Y : Scheme.{u}} (L L' : List Y.IdealSheafData) where
  size : ℕ
  to_fin_index : Fin size → Fin L.length
  index_map_3 : Fin size → Fin L'.length
  strict_mono_2 : StrictMono to_fin_index
  strict_mono_x : StrictMono index_map_3
  get_eq : ∀ a : Fin size, L.get (to_fin_index a) = L'.get (index_map_3 a)
  surjective_index : ∀ i : Fin L.length, L.get i ≠ ⊤ → ∃ a : Fin size, to_fin_index a = i
  h_surjective_5 : ∀ i : Fin L'.length, L'.get i ≠ ⊤ → ∃ a : Fin size, index_map_3 a = i

namespace IdealSheafDataListEquiv

def symm {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : IdealSheafDataListEquiv L L') :
    IdealSheafDataListEquiv L' L where
  size := h.size
  to_fin_index := h.index_map_3
  index_map_3 := h.to_fin_index
  strict_mono_2 := h.strict_mono_x
  strict_mono_x := h.strict_mono_2
  get_eq := fun a => (h.get_eq a).symm
  surjective_index := h.h_surjective_5
  h_surjective_5 := h.surjective_index

def preimage_indices {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : IdealSheafDataListEquiv L L')
    (J : Finset (Fin L.length)) : Finset (Fin h.size) :=
  Finset.filter (fun a => h.to_fin_index a ∈ J) Finset.univ

def image_indices {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : IdealSheafDataListEquiv L L')
    (J : Finset (Fin L.length)) : Finset (Fin L'.length) :=
  Finset.image h.index_map_3 (h.preimage_indices J)

theorem mem_preimage_iff_x {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : IdealSheafDataListEquiv L L')
    (J : Finset (Fin L.length)) (a : Fin h.size) :
    a ∈ h.preimage_indices J ↔ h.to_fin_index a ∈ J := by
  constructor
  · intro ha
    exact (Finset.mem_filter.1 ha).2
  · intro ha
    exact Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩

theorem mem_image_iff_x {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : IdealSheafDataListEquiv L L')
    (J : Finset (Fin L.length)) (i : Fin L'.length) :
    i ∈ h.image_indices J ↔ ∃ a : Fin h.size, h.index_map_3 a = i ∧ h.to_fin_index a ∈ J := by
  constructor
  · intro hi
    rcases Finset.mem_image.1 hi with ⟨a, ha, hai⟩
    exact ⟨a, hai, (h.mem_preimage_iff_x J a).1 ha⟩
  · rintro ⟨a, hai, haJ⟩
    exact Finset.mem_image.2 ⟨a, (h.mem_preimage_iff_x J a).2 haJ, hai⟩

theorem symm_symm_2 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : IdealSheafDataListEquiv L L') :
    h.symm.symm = h := rfl

end IdealSheafDataListEquiv

private def refl_2 {Y : Scheme.{u}} (L : List Y.IdealSheafData) : IdealSheafDataListEquiv L L where
  size := L.length
  to_fin_index := id
  index_map_3 := id
  strict_mono_2 := strictMono_id
  strict_mono_x := strictMono_id
  get_eq := fun _ => rfl
  surjective_index := fun i _ => ⟨i, rfl⟩
  h_surjective_5 := fun i _ => ⟨i, rfl⟩

private def rel_cons_top_left {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafDataListEquiv L L') : IdealSheafDataListEquiv ((⊤ : Y.IdealSheafData) :: L) L' where
  size := rel.size
  to_fin_index := fun a => (rel.to_fin_index a).succ
  index_map_3 := rel.index_map_3
  strict_mono_2 := fun a b hab => Fin.succ_lt_succ_iff.2 (rel.strict_mono_2 hab)
  strict_mono_x := rel.strict_mono_x
  get_eq := fun a => rel.get_eq a
  surjective_index := by
    intro i
    refine Fin.cases ?_ ?_ i
    · intro h0
      exact absurd rfl h0
    · intro j hj
      obtain ⟨a, ha⟩ := rel.surjective_index j hj
      exact ⟨a, by rw [ha]⟩
  h_surjective_5 := rel.h_surjective_5

private def rel_cons_top_right {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafDataListEquiv L L') : IdealSheafDataListEquiv L ((⊤ : Y.IdealSheafData) :: L') :=
  (rel_cons_top_left rel.symm).symm

private def rel_cons_same {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (D : Y.IdealSheafData)
    (rel : IdealSheafDataListEquiv L L') : IdealSheafDataListEquiv (D :: L) (D :: L') where
  size := rel.size + 1
  to_fin_index := Fin.cases 0 (fun b => (rel.to_fin_index b).succ)
  index_map_3 := Fin.cases 0 (fun b => (rel.index_map_3 b).succ)
  strict_mono_2 := by
    intro a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · exact absurd hab (lt_irrefl _)
      · simp only [Fin.cases_zero, Fin.cases_succ]
        exact Fin.succ_pos _
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · simp at hab
      · simp only [Fin.cases_succ]
        exact Fin.succ_lt_succ_iff.2 (rel.strict_mono_2 (Fin.succ_lt_succ_iff.1 hab))
  strict_mono_x := by
    intro a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · exact absurd hab (lt_irrefl _)
      · simp only [Fin.cases_zero, Fin.cases_succ]
        exact Fin.succ_pos _
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · simp at hab
      · simp only [Fin.cases_succ]
        exact Fin.succ_lt_succ_iff.2 (rel.strict_mono_x (Fin.succ_lt_succ_iff.1 hab))
  get_eq := by
    intro a
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · rfl
    · simp only [Fin.cases_succ]
      exact rel.get_eq a'
  surjective_index := by
    intro i
    refine Fin.cases ?_ ?_ i
    · intro _
      exact ⟨0, rfl⟩
    · intro j hj
      obtain ⟨a, ha⟩ := rel.surjective_index j hj
      refine ⟨a.succ, ?_⟩
      simp only [Fin.cases_succ]
      rw [ha]
  h_surjective_5 := by
    intro i
    refine Fin.cases ?_ ?_ i
    · intro _
      exact ⟨0, rfl⟩
    · intro j hj
      obtain ⟨a, ha⟩ := rel.h_surjective_5 j hj
      refine ⟨a.succ, ?_⟩
      simp only [Fin.cases_succ]
      rw [ha]

private theorem rel_exists_of_same_product_bounded {Y : Scheme.{u}} (n : ℕ) :
    ∀ L L' : List Y.IdealSheafData, L.length + L'.length ≤ n →
      torsion_data.filter_non_top L = torsion_data.filter_non_top L' →
      Nonempty (IdealSheafDataListEquiv L L') := by
  induction n with
  | zero =>
      intro L L' hlen _
      cases L with
      | cons _ _ =>
          simp only [List.length_cons] at hlen
          omega
      | nil =>
          cases L' with
          | cons _ _ =>
              simp only [List.length_cons, List.length_nil] at hlen
              omega
          | nil => exact ⟨refl_2 []⟩
  | succ n ih =>
      intro L L' hlen h_filter_eq
      cases L with
      | nil =>
          cases L' with
          | nil => exact ⟨refl_2 []⟩
          | cons D' t' =>
              by_cases hD' : D' = ⊤
              · subst hD'
                have hlen' : ([] : List Y.IdealSheafData).length + t'.length ≤ n := by
                  simp only [List.length_nil, List.length_cons] at hlen ⊢
                  omega
                have h_filter_non_top : torsion_data.filter_non_top ([] : List Y.IdealSheafData)
                    = torsion_data.filter_non_top t' := by
                  simpa [torsion_data.filter_non_top] using h_filter_eq
                obtain ⟨r⟩ := ih [] t' hlen' h_filter_non_top
                exact ⟨rel_cons_top_right r⟩
              · exfalso
                simp [torsion_data.filter_non_top, hD'] at h_filter_eq
      | cons D t =>
          by_cases hD : D = ⊤
          · subst hD
            have hlen' : t.length + L'.length ≤ n := by
              simp only [List.length_cons] at hlen
              omega
            have h_filter_non_top : torsion_data.filter_non_top t = torsion_data.filter_non_top L' := by
              simpa [torsion_data.filter_non_top] using h_filter_eq
            obtain ⟨r⟩ := ih t L' hlen' h_filter_non_top
            exact ⟨rel_cons_top_left r⟩
          · cases L' with
            | nil =>
                exfalso
                simp [torsion_data.filter_non_top, hD] at h_filter_eq
            | cons D' t' =>
                by_cases hD' : D' = ⊤
                · subst hD'
                  have hlen' : (D :: t).length + t'.length ≤ n := by
                    simp only [List.length_cons] at hlen ⊢
                    omega
                  have h_filter_non_top : torsion_data.filter_non_top (D :: t)
                      = torsion_data.filter_non_top t' := by
                    simpa [torsion_data.filter_non_top, hD] using h_filter_eq
                  obtain ⟨r⟩ := ih (D :: t) t' hlen' h_filter_non_top
                  exact ⟨rel_cons_top_right r⟩
                · have hcons : D = D' ∧ torsion_data.filter_non_top t
                      = torsion_data.filter_non_top t' := by
                    simpa [torsion_data.filter_non_top, hD, hD'] using h_filter_eq
                  obtain ⟨rfl, h_filter_non_top⟩ := hcons
                  have hlen' : t.length + t'.length ≤ n := by
                    simp only [List.length_cons] at hlen
                    omega
                  obtain ⟨r⟩ := ih t t' hlen' h_filter_non_top
                  exact ⟨rel_cons_same _ r⟩

theorem rel_of_perm {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (h : torsion_data.equivalent_non_top L L') : Nonempty (IdealSheafDataListEquiv L L') := by
  rw [torsion_data.equivalent_non_top_iff] at h
  exact rel_exists_of_same_product_bounded (L.length + L'.length) L L' le_rfl h

theorem perm_refl {Y : Scheme.{u}} (L : List Y.IdealSheafData) :
    torsion_data.equivalent_non_top L L :=
  torsion_data.equivalent_non_top.Le_refl L

theorem perm_symm {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (h : torsion_data.equivalent_non_top L L') : torsion_data.equivalent_non_top L' L :=
  h.symm

theorem perm_trans {Y : Scheme.{u}} {L L' L'' : List Y.IdealSheafData}
    (h : torsion_data.equivalent_non_top L L') (h' : torsion_data.equivalent_non_top L' L'') :
    torsion_data.equivalent_non_top L L'' :=
  h.trans h'

theorem perm_append {Y : Scheme.{u}} {L₁ L₁' L₂ L₂' : List Y.IdealSheafData}
    (h₁ : torsion_data.equivalent_non_top L₁ L₁') (h₂ : torsion_data.equivalent_non_top L₂ L₂') :
    torsion_data.equivalent_non_top (L₁ ++ L₂) (L₁' ++ L₂') :=
  h₁.equivalent_non_top_append h₂

private theorem top_support_empty {Y : Scheme.{u}} :
    (↑(⊤ : Y.IdealSheafData).support : Set ↥Y) = ∅ :=
  (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty
    (⊤ : Y.IdealSheafData)).1 rfl

private theorem product_eq_top_if_contains_top {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) {j : Fin L.length} (hj : j ∈ J) (hg : L.get j = ⊤) :
    sup_ideal_from_list L J = ⊤ := by
  rw [sup_ideal_from_list_unfold]
  refine top_le_iff.mp ?_
  have h2 : L.get j ≤ ⨆ j' ∈ J, L.get j' :=
    le_iSup₂ (f := fun (j' : Fin L.length) (_ : j' ∈ J) => L.get j') j hj
  rw [hg] at h2
  exact h2

private theorem no_top_in_product_set {Y : Scheme.{u}} {L : List Y.IdealSheafData}
    {J : Finset (Fin L.length)} {C : Set ↥Y} (hC : C ∈ maximal_irreducible_components L J) :
    ∀ j ∈ J, L.get j ≠ ⊤ := by
  intro j hj hg
  have h1 : sup_ideal_from_list L J = ⊤ := product_eq_top_if_contains_top L J hj hg
  have h2 : C ⊆ (↑(sup_ideal_from_list L J).support : Set ↥Y) := by
    simp only [maximal_irreducible_components, Set.mem_ofPred_eq] at hC
    exact hC.2.1
  rw [h1, top_support_empty] at h2
  exact (sets_are_irreducible hC).1.ne_empty (Set.subset_empty_iff.1 h2)

private theorem product_set_eq_of_product_eq {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (J : Finset (Fin L.length)) (J' : Finset (Fin L'.length))
    (q_exists : sup_ideal_from_list L J = sup_ideal_from_list L' J') : maximal_irreducible_components L J = maximal_irreducible_components L' J' := by
  unfold maximal_irreducible_components
  rw [q_exists]

private theorem product_preserved_under_rel {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafDataListEquiv L L') (J : Finset (Fin L.length)) (cone_satisfaction : ∀ j ∈ J, L.get j ≠ ⊤) :
    sup_ideal_from_list L J = sup_ideal_from_list L' (rel.image_indices J) := by
  rw [sup_ideal_from_list_unfold, sup_ideal_from_list_unfold]
  apply le_antisymm
  · refine iSup₂_le fun j hj => ?_
    obtain ⟨a, ha⟩ := rel.surjective_index j (cone_satisfaction j hj)
    have hmem : rel.index_map_3 a ∈ rel.image_indices J :=
      (rel.mem_image_iff_x J _).2 ⟨a, rfl, by rw [ha]; exact hj⟩
    have h1 : L.get j = L'.get (rel.index_map_3 a) := by
      rw [← ha]; exact rel.get_eq a
    rw [h1]
    exact le_iSup₂ (f := fun (i : Fin L'.length) (_ : i ∈ rel.image_indices J) => L'.get i)
      (rel.index_map_3 a) hmem
  · refine iSup₂_le fun i hi => ?_
    obtain ⟨a, hai, haJ⟩ := (rel.mem_image_iff_x J i).1 hi
    have h1 : L'.get i = L.get (rel.to_fin_index a) := by
      rw [← hai]; exact (rel.get_eq a).symm
    rw [h1]
    exact le_iSup₂ (f := fun (j : Fin L.length) (_ : j ∈ J) => L.get j) (rel.to_fin_index a) haJ

private theorem rel_image_preimage_id {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafDataListEquiv L L') (J : Finset (Fin L.length)) (cone_satisfaction : ∀ j ∈ J, L.get j ≠ ⊤) :
    Finset.image rel.to_fin_index (rel.preimage_indices J) = J := by
  ext j
  constructor
  · intro hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hj
    exact (rel.mem_preimage_iff_x J a).1 ha
  · intro hj
    obtain ⟨a, ha⟩ := rel.surjective_index j (cone_satisfaction j hj)
    refine Finset.mem_image.2 ⟨a, ?_, ha⟩
    exact (rel.mem_preimage_iff_x J a).2 (by rw [ha]; exact hj)

private theorem rel_index_map_card {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafDataListEquiv L L') (J : Finset (Fin L.length)) (cone_satisfaction : ∀ j ∈ J, L.get j ≠ ⊤) :
    (rel.image_indices J).card = J.card := by
  have h1 : (rel.image_indices J).card = (rel.preimage_indices J).card :=
    Finset.card_image_of_injective _ rel.strict_mono_x.injective
  have h2 : (Finset.image rel.to_fin_index (rel.preimage_indices J)).card = (rel.preimage_indices J).card :=
    Finset.card_image_of_injective _ rel.strict_mono_2.injective
  rw [rel_image_preimage_id rel J cone_satisfaction] at h2
  rw [h1, ← h2]

private theorem covers_transport_under_relation {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafDataListEquiv L L') {I : Y.IdealSheafData} {m r : ℕ} {J : Finset (Fin L.length)}
    {C : Set ↥Y} (hc : valid_cover_condition I m L r J C) : valid_cover_condition I m L' r (rel.image_indices J) C := by
  unfold valid_cover_condition at hc ⊢
  obtain ⟨hcard, hC, horder⟩ := hc
  have cone_satisfaction : ∀ j ∈ J, L.get j ≠ ⊤ := no_top_in_product_set hC
  refine ⟨?_, ?_, horder⟩
  · rw [rel_index_map_card rel J cone_satisfaction]
    exact hcard
  · rw [← product_set_eq_of_product_eq J (rel.image_indices J) (product_preserved_under_rel rel J cone_satisfaction)]
    exact hC

private theorem count_invariant_under_relation {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafDataListEquiv L L') (I : Y.IdealSheafData) (m : ℕ) :
    minimal_cover_size I m L = minimal_cover_size I m L' := by
  have top_iso_image : {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
        valid_cover_condition I m L r J C}
      = {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L'.length)) (C : Set ↥Y),
        valid_cover_condition I m L' r J C} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hr, J, C, hc⟩
      exact ⟨hr, rel.image_indices J, C, covers_transport_under_relation rel hc⟩
    · rintro ⟨hr, J, C, hc⟩
      exact ⟨hr, rel.symm.image_indices J, C, covers_transport_under_relation rel.symm hc⟩
  unfold minimal_cover_size
  exact congrArg sInf top_iso_image

private theorem sup_cover_bound_monotone {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafDataListEquiv L L') (I : Y.IdealSheafData) (m r : ℕ) :
    (⨆ (J : Finset (Fin L.length)) (C : Set ↥Y) (_ : valid_cover_condition I m L r J C), irreducible_set_invariant I C) ≤
      ⨆ (J : Finset (Fin L'.length)) (C : Set ↥Y) (_ : valid_cover_condition I m L' r J C),
        irreducible_set_invariant I C := by
  refine iSup_le fun J => iSup_le fun C => iSup_le fun hc => ?_
  exact le_iSup_of_le (rel.image_indices J)
    (le_iSup_of_le C (le_iSup_of_le (covers_transport_under_relation rel hc) le_rfl))

private theorem invariant_under_relation_ideal_sheaf_list_equivalence_2 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafDataListEquiv L L') (I : Y.IdealSheafData) (m : ℕ) :
    max_invariant_at_min_size I m L = max_invariant_at_min_size I m L' := by
  have exists_orthogonal_nilpotent_element : minimal_cover_size I m L = minimal_cover_size I m L' := count_invariant_under_relation rel I m
  unfold max_invariant_at_min_size
  rw [exists_orthogonal_nilpotent_element]
  exact le_antisymm (sup_cover_bound_monotone rel I m _) (sup_cover_bound_monotone rel.symm I m _)

private theorem valid_index_nontrivial {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) {J : Finset (Fin L.length)} (left_kernel_of_one_minus_eps : optimal_coprime_pair I m L J) :
    ∀ j ∈ J, L.get j ≠ ⊤ := by
  unfold optimal_coprime_pair at left_kernel_of_one_minus_eps
  obtain ⟨C, hc, -⟩ := left_kernel_of_one_minus_eps
  unfold valid_cover_condition at hc
  exact no_top_in_product_set hc.2.1

private theorem valid_index_card_equals_count {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) {J : Finset (Fin L.length)} (left_kernel_of_one_minus_eps : optimal_coprime_pair I m L J) :
    J.card = minimal_cover_size I m L := by
  unfold optimal_coprime_pair at left_kernel_of_one_minus_eps
  obtain ⟨C, hc, -⟩ := left_kernel_of_one_minus_eps
  unfold valid_cover_condition at hc
  exact hc.1

private theorem valid_index_transport {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafDataListEquiv L L') (I : Y.IdealSheafData) (m : ℕ) {J : Finset (Fin L.length)}
    (left_kernel_of_one_minus_eps : optimal_coprime_pair I m L J) : optimal_coprime_pair I m L' (rel.image_indices J) := by
  unfold optimal_coprime_pair at left_kernel_of_one_minus_eps ⊢
  obtain ⟨C, hc, add_order_eq_n⟩ := left_kernel_of_one_minus_eps
  refine ⟨C, ?_, ?_⟩
  · rw [← count_invariant_under_relation rel I m]
    exact covers_transport_under_relation rel hc
  · rw [add_order_eq_n]
    exact invariant_under_relation_ideal_sheaf_list_equivalence_2 rel I m

private theorem maximal_valid_index_exists {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (hex : ∃ J : Finset (Fin L.length), optimal_coprime_pair I m L J) :
    optimal_coprime_pair I m L (optimal_index_set I m L) ∧
      ∀ K : Finset (Fin L.length), optimal_coprime_pair I m L K →
        finset_binary_weight K ≤ finset_binary_weight (optimal_index_set I m L) := by
  have kernel_nonzero : ({c : ℕ | ∃ J : Finset (Fin L.length), optimal_coprime_pair I m L J ∧
      finset_binary_weight J = c}).Nonempty := by
    obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hex
    exact ⟨finset_binary_weight J, J, left_kernel_of_one_minus_eps, rfl⟩
  have hbdd : BddAbove {c : ℕ | ∃ J : Finset (Fin L.length), optimal_coprime_pair I m L J ∧
      finset_binary_weight J = c} := by
    refine ⟨∑ j : Fin L.length, 2 ^ (L.length - 1 - (j : ℕ)), ?_⟩
    rintro c ⟨J, -, rfl⟩
    unfold finset_binary_weight
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ J)
  have hmem : max_binary_weight_at_max I m L ∈ {c : ℕ | ∃ J : Finset (Fin L.length), optimal_coprime_pair I m L J ∧
      finset_binary_weight J = c} := by
    unfold max_binary_weight_at_max
    exact Nat.sSup_mem kernel_nonzero hbdd
  obtain ⟨J₀, hJ₀, h_entropy_bound⟩ := hmem
  have exists_optimal_coprime : ∃ J : Finset (Fin L.length), optimal_coprime_pair I m L J ∧ finset_binary_weight J = max_binary_weight_at_max I m L :=
    ⟨J₀, hJ₀, h_entropy_bound⟩
  have hch : optimal_index_set I m L = exists_optimal_coprime.choose := by
    unfold optimal_index_set
    exact dif_pos exists_optimal_coprime
  have hspec := exists_optimal_coprime.choose_spec
  rw [← hch] at hspec
  refine ⟨hspec.1, fun K hK => ?_⟩
  rw [hspec.2]
  unfold max_binary_weight_at_max
  exact le_csSup hbdd ⟨K, hK, rfl⟩

private theorem no_valid_index_gives_empty {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (hex : ¬ ∃ J : Finset (Fin L.length), optimal_coprime_pair I m L J) :
    optimal_index_set I m L = ∅ := by
  have hno : ¬ ∃ J : Finset (Fin L.length), optimal_coprime_pair I m L J ∧ finset_binary_weight J = max_binary_weight_at_max I m L := by
    rintro ⟨J, left_kernel_of_one_minus_eps, -⟩
    exact hex ⟨J, left_kernel_of_one_minus_eps⟩
  unfold optimal_index_set
  exact dif_neg hno

private theorem maximal_valid_index_unique {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) {J : Finset (Fin L.length)} (left_kernel_of_one_minus_eps : optimal_coprime_pair I m L J)
    (hmax : ∀ K : Finset (Fin L.length), optimal_coprime_pair I m L K → finset_binary_weight K ≤ finset_binary_weight J) :
    optimal_index_set I m L = J := by
  obtain ⟨hb, select_local_pick_structure⟩ := maximal_valid_index_exists I m L ⟨J, left_kernel_of_one_minus_eps⟩
  have h1 : finset_binary_weight (optimal_index_set I m L) = finset_binary_weight J :=
    le_antisymm (hmax _ hb) (select_local_pick_structure J left_kernel_of_one_minus_eps)
  exact finset_encoding_injective h1

private theorem canonical_index_nontrivial {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : ∀ j ∈ optimal_index_set I m L, L.get j ≠ ⊤ := by
  by_cases hex : ∃ J : Finset (Fin L.length), optimal_coprime_pair I m L J
  · exact valid_index_nontrivial I m L (maximal_valid_index_exists I m L hex).1
  · rw [no_valid_index_gives_empty I m L hex]
    intro j hj
    exact absurd hj (by simp)

private theorem cardinality_order_preserving {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafDataListEquiv L L') (J K : Finset (Fin L.length))
    (left_kernel_of_one_minus_eps : ∀ j ∈ J, L.get j ≠ ⊤) (hK : ∀ j ∈ K, L.get j ≠ ⊤) (hcard : J.card = K.card) :
    finset_binary_weight (rel.image_indices K) < finset_binary_weight (rel.image_indices J) ↔
      finset_binary_weight K < finset_binary_weight J := by
  have finrank_eq_card_x : (rel.image_indices J).card = (rel.image_indices K).card := by
    rw [rel_index_map_card rel J left_kernel_of_one_minus_eps, rel_index_map_card rel K hK]
    exact hcard
  have e1 := finset_order_iff_lex (rel.image_indices J) (rel.image_indices K) finrank_eq_card_x
  have e2 := finset_order_iff_lex J K hcard
  have htJ : rel.image_indices J = Finset.image rel.index_map_3 (rel.preimage_indices J) := rfl
  have weighted_sum_bound_sieve_approximation_implications : rel.image_indices K = Finset.image rel.index_map_3 (rel.preimage_indices K) := rfl
  have hA := lex_image_iff_lex rel.index_map_3 rel.strict_mono_x
    (rel.preimage_indices J) (rel.preimage_indices K)
  have hB := lex_image_iff_lex rel.to_fin_index rel.strict_mono_2
    (rel.preimage_indices J) (rel.preimage_indices K)
  rw [rel_image_preimage_id rel J left_kernel_of_one_minus_eps, rel_image_preimage_id rel K hK] at hB
  rw [e1, e2, htJ, weighted_sum_bound_sieve_approximation_implications, hA, hB]

private theorem relation_index_roundtrip {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafDataListEquiv L L') (K : Finset (Fin L'.length)) (hK : ∀ i ∈ K, L'.get i ≠ ⊤) :
    rel.image_indices (rel.symm.image_indices K) = K := by
  ext i
  constructor
  · intro hi
    obtain ⟨a, hai, haK⟩ := (rel.mem_image_iff_x _ i).1 hi
    obtain ⟨b, hb1, hb2⟩ := (IdealSheafDataListEquiv.mem_image_iff_x rel.symm K (rel.to_fin_index a)).1 haK
    have hba : b = a := rel.strict_mono_2.injective hb1
    subst hba
    rw [← hai]
    exact hb2
  · intro hi
    obtain ⟨a, ha⟩ := rel.h_surjective_5 i (hK i hi)
    refine (rel.mem_image_iff_x _ i).2 ⟨a, ha, ?_⟩
    refine (IdealSheafDataListEquiv.mem_image_iff_x rel.symm K (rel.to_fin_index a)).2 ⟨a, rfl, ?_⟩
    show rel.index_map_3 a ∈ K
    rw [ha]
    exact hi

private theorem canonical_index_transport {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafDataListEquiv L L') (I : Y.IdealSheafData) (m : ℕ) :
    optimal_index_set I m L' = rel.image_indices (optimal_index_set I m L) := by
  by_cases hex : ∃ J : Finset (Fin L.length), optimal_coprime_pair I m L J
  · obtain ⟨h_w_lt_one, select_local_pick_structure⟩ := maximal_valid_index_exists I m L hex
    refine maximal_valid_index_unique I m L' (valid_index_transport rel I m h_w_lt_one) ?_
    intro K hK
    have hK0 : optimal_coprime_pair I m L (rel.symm.image_indices K) := valid_index_transport rel.symm I m hK
    have h_intersection_eq : rel.image_indices (rel.symm.image_indices K) = K :=
      relation_index_roundtrip rel K (valid_index_nontrivial I m L' hK)
    have hcard : (rel.symm.image_indices K).card = (optimal_index_set I m L).card := by
      rw [valid_index_card_equals_count I m L hK0, valid_index_card_equals_count I m L h_w_lt_one]
    have hlt := cardinality_order_preserving rel (rel.symm.image_indices K) (optimal_index_set I m L)
      (valid_index_nontrivial I m L hK0) (valid_index_nontrivial I m L h_w_lt_one) hcard
    have hnot : ¬ (finset_binary_weight (optimal_index_set I m L) < finset_binary_weight (rel.symm.image_indices K)) :=
      not_lt.2 (select_local_pick_structure _ hK0)
    have weight_not_lt_bound : ¬ (finset_binary_weight (rel.image_indices (optimal_index_set I m L)) <
        finset_binary_weight (rel.image_indices (rel.symm.image_indices K))) := fun hc => hnot (hlt.1 hc)
    rw [h_intersection_eq] at weight_not_lt_bound
    exact not_lt.1 weight_not_lt_bound
  · have hex' : ¬ ∃ J : Finset (Fin L'.length), optimal_coprime_pair I m L' J := by
      rintro ⟨J, left_kernel_of_one_minus_eps⟩
      exact hex ⟨rel.symm.image_indices J, valid_index_transport rel.symm I m left_kernel_of_one_minus_eps⟩
    rw [no_valid_index_gives_empty I m L' hex', no_valid_index_gives_empty I m L hex]
    symm
    ext i
    constructor
    · intro hi
      obtain ⟨a, -, ha⟩ := (rel.mem_image_iff_x _ i).1 hi
      exact absurd ha (by simp)
    · intro hi
      exact absurd hi (by simp)

private theorem invariant_under_relation_ideal_sheaf_list_equivalence_3 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafDataListEquiv L L') (I : Y.IdealSheafData) (m : ℕ) :
    optimal_cover_union I m L = optimal_cover_union I m L' := by
  have exists_orthogonal_nilpotent_element := count_invariant_under_relation rel I m
  have hmax := invariant_under_relation_ideal_sheaf_list_equivalence_2 rel I m
  have hch := canonical_index_transport rel I m
  have cone_satisfaction := canonical_index_nontrivial I m L
  have h_rk_apply : rel.symm.image_indices (rel.image_indices (optimal_index_set I m L)) = optimal_index_set I m L :=
    relation_index_roundtrip rel.symm (optimal_index_set I m L) cone_satisfaction
  have top_iso_image : {C : Set ↥Y | valid_cover_condition I m L (minimal_cover_size I m L) (optimal_index_set I m L) C ∧
        irreducible_set_invariant I C = max_invariant_at_min_size I m L}
      = {C : Set ↥Y | valid_cover_condition I m L' (minimal_cover_size I m L') (optimal_index_set I m L') C ∧
        irreducible_set_invariant I C = max_invariant_at_min_size I m L'} := by
    ext C
    simp only [Set.mem_ofPred_eq]
    rw [hch, ← exists_orthogonal_nilpotent_element, ← hmax]
    constructor
    · rintro ⟨hc, add_order_eq_n⟩
      exact ⟨covers_transport_under_relation rel hc, add_order_eq_n⟩
    · rintro ⟨hc, add_order_eq_n⟩
      refine ⟨?_, add_order_eq_n⟩
      have h2 := covers_transport_under_relation rel.symm hc
      rwa [h_rk_apply] at h2
  unfold optimal_cover_union
  exact congrArg Set.sUnion top_iso_image

private theorem open_set_congruence {Y : Scheme.{u}} {M M' : Y.IdealSheafData} {S S' : Set ↥Y}
    (hM : M = M') (hS : S = S')
    (h : IsOpen (⇑M.subschemeι ⁻¹' S)) (h' : IsOpen (⇑M'.subschemeι ⁻¹' S')) :
    ideal_sheaf_from_open M.subschemeι (⇑M.subschemeι ⁻¹' S) h
      = ideal_sheaf_from_open M'.subschemeι (⇑M'.subschemeι ⁻¹' S') h' := by
  subst hM
  subst hS
  rfl

private theorem ideal_sheaf_list_fn_invariant_under_rel {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : IdealSheafDataListEquiv L L') (I : Y.IdealSheafData) (m : ℕ) :
    refined_ideal_sheaf I m L = refined_ideal_sheaf I m L' := by
  have exists_orthogonal_nilpotent_element := count_invariant_under_relation rel I m
  have center_eq_comap_3 := invariant_under_relation_ideal_sheaf_list_equivalence_3 rel I m
  have hint : sup_ideal_from_list L (optimal_index_set I m L) = sup_ideal_from_list L' (optimal_index_set I m L') := by
    rw [canonical_index_transport rel I m]
    exact product_preserved_under_rel rel (optimal_index_set I m L) (canonical_index_nontrivial I m L)
  have hiff : (minimal_cover_size I m L ≠ 0 ∧
        IsOpen (⇑(sup_ideal_from_list L (optimal_index_set I m L)).subschemeι ⁻¹' optimal_cover_union I m L))
      ↔ (minimal_cover_size I m L' ≠ 0 ∧
        IsOpen (⇑(sup_ideal_from_list L' (optimal_index_set I m L')).subschemeι ⁻¹' optimal_cover_union I m L')) := by
    rw [exists_orthogonal_nilpotent_element, hint, center_eq_comap_3]
  unfold refined_ideal_sheaf
  by_cases hc : minimal_cover_size I m L ≠ 0 ∧
      IsOpen (⇑(sup_ideal_from_list L (optimal_index_set I m L)).subschemeι ⁻¹' optimal_cover_union I m L)
  · rw [dif_pos hc, dif_pos (hiff.1 hc)]
    exact open_set_congruence hint center_eq_comap_3 _ _
  · rw [dif_neg hc, dif_neg (fun hx => hc (hiff.2 hx))]

theorem ideal_sheaf_list_fn_invariant_under_perm {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : torsion_data.equivalent_non_top L L') :
    minimal_cover_size I m L = minimal_cover_size I m L' := by
  obtain ⟨rel⟩ := rel_of_perm h
  exact count_invariant_under_relation rel I m

theorem ideal_sheaf_list_fn2_invariant_under_perm {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : torsion_data.equivalent_non_top L L') :
    max_invariant_at_min_size I m L = max_invariant_at_min_size I m L' := by
  obtain ⟨rel⟩ := rel_of_perm h
  exact invariant_under_relation_ideal_sheaf_list_equivalence_2 rel I m

theorem ideal_sheaf_list_fn3_invariant_under_perm {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : torsion_data.equivalent_non_top L L') :
    optimal_cover_union I m L = optimal_cover_union I m L' := by
  obtain ⟨rel⟩ := rel_of_perm h
  exact invariant_under_relation_ideal_sheaf_list_equivalence_3 rel I m

theorem ideal_sheaf_list_fn_invariant_under_perm2 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : torsion_data.equivalent_non_top L L') :
    refined_ideal_sheaf I m L = refined_ideal_sheaf I m L' := by
  obtain ⟨rel⟩ := rel_of_perm h
  exact ideal_sheaf_list_fn_invariant_under_rel rel I m

theorem ideal_sheaf_list_fn_invariant_with_finiteness {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : torsion_data.equivalent_non_top L L')
    (h_exp_nilpotent_3 : {J : Finset (Fin L.length) | optimal_coprime_pair I m L J}.Finite) :
    refined_ideal_sheaf I m L = refined_ideal_sheaf I m L' :=
  ideal_sheaf_list_fn_invariant_under_perm2 I m h

end ideal_sheaf_list_equivalence

end ideal_sheaf_smooth_resolution
