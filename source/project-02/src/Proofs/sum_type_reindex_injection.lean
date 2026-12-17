import Proofs.valuation_chart_existence

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open scoped Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F]

def reindex_sum_type (S : galois_frame_structure L) (E : Finset S.dependent_pair_type) (C : E → is_data_bundle L Ω F) :
    (Σ i, valuation_subring_data_reduced_basis_valuation L (S.indexed_field_family C i)) → Σ i, valuation_subring_data_reduced_basis_valuation L (S.indexed_field_family C i)
  | ⟨.inl i, P⟩ =>
    if h : (⟨i, P⟩ : S.dependent_pair_type) ∈ E then S.inject_extended_element C ⟨⟨i, P⟩, h⟩ none
    else if h' : S.H_dominates_image ⟨i, P⟩ ∈ E then S.inject_extended_element C ⟨S.H_dominates_image ⟨i, P⟩, h'⟩ (some 0)
    else S.sum_map_inl_x C (S.H_dominates_image ⟨i, P⟩)
  | ⟨.inr e, P⟩ =>
    if P = (C e).pt none then S.sum_map_inl_x C e.1
    else if P = (C e).pt (some 0) then S.sum_map_inl_x C (S.H_dominates_image e.1)
    else ⟨.inr e, P⟩

section
variable (S : galois_frame_structure L) (E : Finset S.dependent_pair_type) (C : E → is_data_bundle L Ω F)

theorem reindex_sum_type_on_inl (β : S.dependent_pair_type) : reindex_sum_type S E C (S.sum_map_inl_x C β) =
    if h : β ∈ E then S.inject_extended_element C ⟨β, h⟩ none
    else if h' : S.H_dominates_image β ∈ E then S.inject_extended_element C ⟨S.H_dominates_image β, h'⟩ (some 0)
    else S.sum_map_inl_x C (S.H_dominates_image β) := rfl

theorem reindex_sum_type_on_inr (e : E) (l : Option L) : reindex_sum_type S E C (S.inject_extended_element C e l) =
    if (C e).pt l = (C e).pt none then S.sum_map_inl_x C e.1
    else if (C e).pt l = (C e).pt (some 0) then S.sum_map_inl_x C (S.H_dominates_image e.1)
    else S.inject_extended_element C e l := rfl

def extract_inl_component : (Σ i, valuation_subring_data_reduced_basis_valuation L (S.indexed_field_family C i)) → Option S.dependent_pair_type
  | ⟨.inl i, P⟩ => some ⟨i, P⟩
  | ⟨.inr _, _⟩ => none

def extract_inr_component : (Σ i, valuation_subring_data_reduced_basis_valuation L (S.indexed_field_family C i)) → Option (Σ e : E, valuation_subring_data_reduced_basis_valuation L (C e).K)
  | ⟨.inl _, _⟩ => none
  | ⟨.inr e, P⟩ => some ⟨e, P⟩

theorem inl_injective_2 {β β' : S.dependent_pair_type} (h : S.sum_map_inl_x C β = S.sum_map_inl_x C β') : β = β' := by
  have := congrArg (extract_inl_component S E C) h
  simpa [extract_inl_component, galois_frame_structure.sum_map_inl_x] using this

theorem inr_injective_2 {e e' : E} {l l' : Option L} (h : S.inject_extended_element C e l = S.inject_extended_element C e' l') : e = e' ∧ l = l' := by
  have h1 := congrArg (extract_inr_component S E C) h
  simp only [extract_inr_component, galois_frame_structure.inject_extended_element, Option.some.injEq] at h1
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h1
  exact ⟨rfl, (C e).line.bij.1 (eq_of_heq h2)⟩

theorem inl_ne_inr_2 (β : S.dependent_pair_type) (e : E) (l : Option L) : S.sum_map_inl_x C β ≠ S.inject_extended_element C e l := by
  intro h
  have := congrArg (extract_inl_component S E C) h
  simp [extract_inl_component, galois_frame_structure.sum_map_inl_x, galois_frame_structure.inject_extended_element] at this

theorem inl_first_component (β : S.dependent_pair_type) : (S.sum_map_inl_x C β).1 = .inl β.1 := rfl
theorem inr_first_component (e : E) (l : Option L) : (S.inject_extended_element C e l).1 = .inr e := rfl

end

theorem mem_iff_conj_ne (S : galois_frame_structure L) (β : S.dependent_pair_type) : β ∈ S.count_in_N ↔ S.H_dominates_image β ≠ β := by
  simp [galois_frame_structure.count_in_N]

theorem finite_set_chart_nonempty_result : finite_set_chart_nonempty_prop := by
  intro L Ω F _ _ _ _ S E C hE
  have h_pt_injective : ∀ e : E, Function.Injective (C e).pt := fun e => (C e).line.bij.1
  have quadratic_form_real_part_nonnegativity : ∀ e : E, (C e).pt (some 0) ≠ (C e).pt none := fun e h => by simpa using h_pt_injective e h
  have h_le_two_s_minus_t : ∀ e : E, S.H_dominates_image e.1 ∉ E := fun e => (hE e.1 e.2).2
  have h_reindex_sum : ∀ e : E, reindex_sum_type S E C (S.inject_extended_element C e none) = S.sum_map_inl_x C e.1 := by
    intro e; rw [reindex_sum_type_on_inr]; simp
  have h_vanishing_fiber : ∀ e : E, reindex_sum_type S E C (S.inject_extended_element C e (some 0)) = S.sum_map_inl_x C (S.H_dominates_image e.1) := by
    intro e; rw [reindex_sum_type_on_inr]; simp [quadratic_form_real_part_nonnegativity e]
  have reindex_sum_fixed : ∀ (e : E) l, l ≠ 0 → reindex_sum_type S E C (S.inject_extended_element C e (some l)) = S.inject_extended_element C e (some l) := by
    intro e l hl; rw [reindex_sum_type_on_inr]
    have h1 : (C e).pt (some l) ≠ (C e).pt none := fun h => by simpa using h_pt_injective e h
    have h2 : (C e).pt (some l) ≠ (C e).pt (some 0) := fun h => hl (by simpa using h_pt_injective e h)
    simp [h1, h2]
  have reindex_sum_eq_inject : ∀ β (h : β ∈ E), reindex_sum_type S E C (S.sum_map_inl_x C β) = S.inject_extended_element C ⟨β, h⟩ none := by
    intro β h; rw [reindex_sum_type_on_inl]; simp [h]
  have h_reindex_sum_2 : ∀ β, β ∉ E → ∀ h' : S.H_dominates_image β ∈ E, reindex_sum_type S E C (S.sum_map_inl_x C β) = S.inject_extended_element C ⟨S.H_dominates_image β, h'⟩ (some 0) := by
    intro β h h'; rw [reindex_sum_type_on_inl]; simp [h, h']
  have h_reindex_sum_eq : ∀ β, β ∉ E → S.H_dominates_image β ∉ E → reindex_sum_type S E C (S.sum_map_inl_x C β) = S.sum_map_inl_x C (S.H_dominates_image β) := by
    intro β h h'; rw [reindex_sum_type_on_inl]; simp [h, h']
  have cases : ∀ β' : Σ i, valuation_subring_data_reduced_basis_valuation L (S.indexed_field_family C i), (∃ β, β' = S.sum_map_inl_x C β) ∨ ∃ e l, β' = S.inject_extended_element C e l := by
    rintro ⟨i | e, P⟩
    · exact Or.inl ⟨⟨i, P⟩, rfl⟩
    · obtain ⟨l, hl⟩ := (C e).line.bij.2 P
      exact Or.inr ⟨e, l, by rw [galois_frame_structure.inject_extended_element, hl]⟩
  have h_option_cases : ∀ (e : E) (l : Option L), l = none ∨ l = some 0 ∨ ∃ l', l = some l' ∧ l' ≠ 0 := by
    intro e l
    rcases l with _ | l'
    · exact Or.inl rfl
    · by_cases h : l' = 0
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inr (Or.inr ⟨l', rfl, h⟩)
  refine ⟨⟨reindex_sum_type S E C, ?_, ?_, ?_, h_reindex_sum_eq, fun e => reindex_sum_eq_inject e.1 e.2, ?_, reindex_sum_fixed⟩⟩
  · intro β'
    rcases cases β' with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
    · by_cases h : β ∈ E
      · rw [reindex_sum_eq_inject β h, h_reindex_sum]
      · by_cases h' : S.H_dominates_image β ∈ E
        · rw [h_reindex_sum_2 β h h', h_vanishing_fiber, S.involution_is_identity]
        · rw [h_reindex_sum_eq β h h', h_reindex_sum_eq _ h' (by rwa [S.involution_is_identity]), S.involution_is_identity]
    · rcases h_option_cases e l with rfl | rfl | ⟨l', rfl, hl⟩
      · rw [h_reindex_sum, reindex_sum_eq_inject e.1 e.2]
      · rw [h_vanishing_fiber, h_reindex_sum_2 _ (h_le_two_s_minus_t e) (by rw [S.involution_is_identity]; exact e.2)]
        simp only [S.involution_is_identity]
      · rw [reindex_sum_fixed e l' hl, reindex_sum_fixed e l' hl]
  · apply Set.Finite.subset ((S.fin.image (S.sum_map_inl_x C)).union
      (Set.finite_range fun p : E × Bool => S.inject_extended_element C p.1 (if p.2 then none else some 0)))
    intro β' hβ'
    simp only [Set.mem_setOf_eq] at hβ'
    rcases cases β' with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
    · left
      refine ⟨β, ?_, rfl⟩
      show S.H_dominates_image β ≠ β
      intro hb
      by_cases h : β ∈ E
      · exact (hE β h).2 (by rwa [hb])
      · exact hβ' (by rw [h_reindex_sum_eq β h (by rwa [hb]), hb])
    · right
      rcases h_option_cases e l with rfl | rfl | ⟨l', rfl, hl⟩
      · exact ⟨(e, true), rfl⟩
      · exact ⟨(e, false), rfl⟩
      · exact (hβ' (reindex_sum_fixed e l' hl)).elim
  · intro β' hβ'
    rcases cases β' with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
    · by_cases h : β ∈ E
      · rw [reindex_sum_eq_inject β h, inr_first_component, inl_first_component]; simp
      · by_cases h' : S.H_dominates_image β ∈ E
        · rw [h_reindex_sum_2 β h h', inr_first_component, inl_first_component]; simp
        · rw [h_reindex_sum_eq β h h'] at hβ' ⊢
          rw [inl_first_component, inl_first_component]
          have hb : S.H_dominates_image β ≠ β := fun hb => hβ' (by rw [hb])
          have := S.other β hb
          intro h2; exact this (Sum.inl_injective h2)
    · rcases h_option_cases e l with rfl | rfl | ⟨l', rfl, hl⟩
      · rw [h_reindex_sum, inr_first_component, inl_first_component]; simp
      · rw [h_vanishing_fiber, inr_first_component, inl_first_component]; simp
      · exact (hβ' (reindex_sum_fixed e l' hl)).elim
  · intro e
    have := h_reindex_sum_2 (S.H_dominates_image e.1) (h_le_two_s_minus_t e) (by rw [S.involution_is_identity]; exact e.2)
    rw [this]
    simp only [S.involution_is_identity]

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
