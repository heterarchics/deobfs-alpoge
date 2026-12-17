import Proofs.sum_type_reindex_injection

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open scoped Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def section_extension_from_cover {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) (E : Finset S.dependent_pair_type) (C : E → is_data_bundle L Ω F) (x : valuation_subring_data_reduced_basis_valuation Ω F) :
    Σ i, valuation_subring_data_reduced_basis_valuation L (S.indexed_field_family C i) :=
  if h : ∃ e : E, M.Over x e.1 then S.inject_extended_element C h.choose ((C h.choose).τ x) else S.sum_map_inl_x C (M.sp x)

def valuation_extension_map {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) (E : Finset S.dependent_pair_type) (C : E → is_data_bundle L Ω F) :
    (Σ i, valuation_subring_data_reduced_basis_valuation L (S.indexed_field_family C i)) → F
  | ⟨.inl i, P⟩ => M.par ⟨i, P⟩
  | ⟨.inr e, P⟩ => if P = (C e).pt none then (C e).z⁻¹
    else (C e).z - algebraMap Ω F (algebraMap L Ω ((Function.surjInv (C e).line.bij.2 P).getD 0))

theorem index_injective_valuation_chart_existence (S : galois_frame_structure L) {β β' : S.dependent_pair_type} (h : S.H_dominates_image β = S.H_dominates_image β') : β = β' := by
  rw [← S.involution_is_identity β, h, S.involution_is_identity]

theorem chart_splitting_property_holds_valuation_chart_existence : chart_splitting_property_prop := by
  intro L Ω F _ _ _ _ _ S E C hE I M
  have h_pt_injective : ∀ e : E, Function.Injective (C e).pt := fun e => (C e).line.bij.1
  have h_le_two_s_minus_t : ∀ e : E, S.H_dominates_image e.1 ∉ E := fun e => (hE e.1 e.2).2
  have is_match_at : ∀ x (e : E) (β : S.dependent_pair_type), M.Over x e.1 → M.Over x β → β = e.1 ∨ S.H_dominates_image β = e.1 := by
    intro x e β h h'
    unfold reduction_problem_data.Over at h h'
    rcases h with h | h <;> rcases h' with h' | h'
    · exact Or.inl (h'.symm.trans h)
    · exact Or.inr (h'.symm.trans h)
    · exact Or.inr (by rw [← h', h, S.involution_is_identity])
    · exact Or.inl (index_injective_valuation_chart_existence S (h'.symm.trans h))
  have uniq : ∀ x (e e' : E), M.Over x e.1 → M.Over x e'.1 → e = e' := by
    intro x e e' h h'
    rcases is_match_at x e e'.1 h h' with h2 | h2
    · exact (Subtype.ext h2).symm
    · exact absurd (h2 ▸ e.2) (h_le_two_s_minus_t e')
  have section_ext_eq : ∀ x (e : E), M.Over x e.1 → section_extension_from_cover M E C x = S.inject_extended_element C e ((C e).τ x) := by
    intro x e h
    have hh : ∃ e : E, M.Over x e.1 := ⟨e, h⟩
    have he : hh.choose = e := uniq x _ _ hh.choose_spec h
    unfold section_extension_from_cover
    rw [dif_pos hh]
    rw [he]
  have h_section_extension : ∀ x, (¬∃ e : E, M.Over x e.1) → section_extension_from_cover M E C x = S.sum_map_inl_x C (M.sp x) := by
    intro x h
    unfold section_extension_from_cover
    rw [dif_neg h]
  have ih_dominates_image : ∀ e : E, I.H_dominates_image (S.inject_extended_element C e none) = S.sum_map_inl_x C e.1 := by
    intro e; rw [← I.head e, I.involution_is_identity]
  have dominates_image : ∀ e : E, I.H_dominates_image (S.inject_extended_element C e (some 0)) = S.sum_map_inl_x C (S.H_dominates_image e.1) := by
    intro e; rw [← I.tail e, I.involution_is_identity]
  have cases : ∀ β' : Σ i, valuation_subring_data_reduced_basis_valuation L (S.indexed_field_family C i), (∃ β, β' = S.sum_map_inl_x C β) ∨ ∃ e l, β' = S.inject_extended_element C e l := by
    rintro ⟨i | e, P⟩
    · exact Or.inl ⟨⟨i, P⟩, rfl⟩
    · obtain ⟨l, hl⟩ := (C e).line.bij.2 P
      exact Or.inr ⟨e, l, by rw [galois_frame_structure.inject_extended_element, hl]⟩
  have h_option_cases : ∀ (l : Option L), l = none ∨ l = some 0 ∨ ∃ l', l = some l' ∧ l' ≠ 0 := by
    intro l
    rcases l with _ | l'
    · exact Or.inl rfl
    · by_cases h : l' = 0
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inr (Or.inr ⟨l', rfl, h⟩)
  refine ⟨section_extension_from_cover M E C, valuation_extension_map M E C, ⟨?_, ?_, fun β => rfl, fun e => ?_, fun e l => ?_, ⟨?_, ?_⟩, cases⟩⟩
  ·
    intro β h h' x
    show section_extension_from_cover M E C x = S.sum_map_inl_x C β ∨ section_extension_from_cover M E C x = I.H_dominates_image (S.sum_map_inl_x C β) ↔ _
    rw [I.keep β h h']
    by_cases hx : ∃ e : E, M.Over x e.1
    · obtain ⟨e, he⟩ := hx
      rw [section_ext_eq x e he]
      constructor
      · rintro (h2 | h2)
        · exact absurd h2.symm (inl_ne_inr_2 S E C _ _ _)
        · exact absurd h2.symm (inl_ne_inr_2 S E C _ _ _)
      · intro h2
        rcases is_match_at x e β he h2 with h3 | h3
        · exact absurd (h3 ▸ e.2) h
        · exact absurd (h3 ▸ e.2) h'
    · rw [h_section_extension x hx]
      constructor
      · rintro (h2 | h2)
        · exact Or.inl (inl_injective_2 S E C h2)
        · exact Or.inr (inl_injective_2 S E C h2)
      · rintro (h2 | h2)
        · exact Or.inl (by rw [h2])
        · exact Or.inr (by rw [h2])
  ·
    intro e l x
    show section_extension_from_cover M E C x = S.inject_extended_element C e l ∨ section_extension_from_cover M E C x = I.H_dominates_image (S.inject_extended_element C e l) ↔ _
    by_cases hx : ∃ e : E, M.Over x e.1
    · obtain ⟨e', coroot_commutes_with_other_e⟩ := hx
      rw [section_ext_eq x e' coroot_commutes_with_other_e]
      constructor
      · intro h2
        have main : S.inject_extended_element C e' ((C e').τ x) = S.inject_extended_element C e l → M.Over x e.1 ∧ (C e).τ x = l := by
          intro h3
          obtain ⟨rfl, h4⟩ := inr_injective_2 S E C h3
          exact ⟨coroot_commutes_with_other_e, h4⟩
        rcases h2 with h2 | h2
        · exact main h2
        · rcases h_option_cases l with rfl | rfl | ⟨l', rfl, hl⟩
          · rw [ih_dominates_image] at h2; exact absurd h2.symm (inl_ne_inr_2 S E C _ _ _)
          · rw [dominates_image] at h2; exact absurd h2.symm (inl_ne_inr_2 S E C _ _ _)
          · rw [I.free e l' hl] at h2; exact main h2
      · rintro ⟨h2, h3⟩
        have := uniq x e' e coroot_commutes_with_other_e h2
        subst this
        exact Or.inl (by rw [h3])
    · rw [h_section_extension x hx]
      constructor
      · intro h2
        exfalso
        rcases h2 with h2 | h2
        · exact inl_ne_inr_2 S E C _ _ _ h2
        · rcases h_option_cases l with rfl | rfl | ⟨l', rfl, hl⟩
          · rw [ih_dominates_image] at h2
            exact hx ⟨e, Or.inl (inl_injective_2 S E C h2)⟩
          · rw [dominates_image] at h2
            exact hx ⟨e, Or.inr (inl_injective_2 S E C h2)⟩
          · rw [I.free e l' hl] at h2
            exact inl_ne_inr_2 S E C _ _ _ h2
      · rintro ⟨h2, -⟩
        exact absurd ⟨e, h2⟩ hx
  ·
    show (if (C e).pt none = (C e).pt none then (C e).z⁻¹ else _) = _
    rw [if_pos rfl]
  ·
    show (if (C e).pt (some l) = (C e).pt none then (C e).z⁻¹ else _) = _
    have h1 : (C e).pt (some l) ≠ (C e).pt none := fun h => by simpa using h_pt_injective e h
    rw [if_neg h1]
    have h2 : Function.surjInv (C e).line.bij.2 ((C e).pt (some l)) = some l :=
      h_pt_injective e (Function.surjInv_eq (C e).line.bij.2 _)
    rw [h2]
    rfl
  ·
    intro β
    refine (mem_iff_conj_ne I.extend_system _).trans ?_
    show I.H_dominates_image (S.sum_map_inl_x C β) ≠ S.sum_map_inl_x C β ↔ _
    rw [mem_iff_conj_ne]
    by_cases h : β ∈ E
    · rw [I.head ⟨β, h⟩]
      have := (hE β h).1
      rw [mem_iff_conj_ne] at this
      exact ⟨fun _ => this, fun _ h2 => inl_ne_inr_2 S E C _ _ _ h2.symm⟩
    · by_cases h' : S.H_dominates_image β ∈ E
      · have t := I.tail ⟨S.H_dominates_image β, h'⟩
        simp only [S.involution_is_identity] at t
        rw [t]
        have := (hE _ h').1
        rw [mem_iff_conj_ne, S.involution_is_identity] at this
        exact ⟨fun _ h2 => this h2.symm, fun _ h2 => inl_ne_inr_2 S E C _ _ _ h2.symm⟩
      · rw [I.keep β h h']
        exact ⟨fun h2 h3 => h2 (by rw [h3]), fun h2 h3 => h2 (inl_injective_2 S E C h3)⟩
  ·
    intro e l
    refine (mem_iff_conj_ne I.extend_system _).trans ?_
    show I.H_dominates_image (S.inject_extended_element C e l) ≠ S.inject_extended_element C e l ↔ _
    rcases h_option_cases l with rfl | rfl | ⟨l', rfl, hl⟩
    · rw [ih_dominates_image]
      simp only [true_or, iff_true]
      exact inl_ne_inr_2 S E C _ _ _
    · rw [dominates_image]
      simp only [or_true, iff_true]
      exact inl_ne_inr_2 S E C _ _ _
    · rw [I.free e l' hl]
      simp [hl]

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
