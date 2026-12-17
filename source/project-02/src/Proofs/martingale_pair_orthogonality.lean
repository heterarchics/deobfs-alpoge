import Proofs.valuation_chart_existence
import Proofs.valuation_reduction_map_2

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open scoped Classical

namespace special_set_pair_structure

variable {L : Type} [Field L] (S : galois_frame_structure L) (T : Set S.ι)

theorem double_projection_first_component (β : S.dependent_pair_type) : (S.H_dominates_image (S.tail_span β)).1 = (S.H_dominates_image β).1 := by
  unfold galois_frame_structure.tail_span
  split_ifs with h
  · exact h.choose_spec.2.2
  · rfl

theorem fixed_or_in_special_set (β : S.dependent_pair_type) : S.tail_span β = β ∨ S.tail_span β ∈ S.count_in_N := by
  unfold galois_frame_structure.tail_span
  split_ifs with h
  · exact Or.inr h.choose_spec.1
  · exact Or.inl rfl

theorem changed_first_component_implies_special {γ : S.dependent_pair_type} (h : (S.H_dominates_image γ).1 ≠ γ.1) : γ ∈ S.count_in_N :=
  S.mem_onepoint_image_iff.mpr fun e => h (by rw [e])

variable {S T}

theorem special_set_pair_uniqueness (hK : skeleton_axioms) (hT : S.small_set_condition T) {η γ : S.dependent_pair_type} (hη : η ∈ S.count_in_N) (hj : (S.H_dominates_image η).1 ∈ T)
    (hγ : γ ∈ S.count_in_N) (he : (S.H_dominates_image γ).1 = (S.H_dominates_image η).1) : γ = η ∨ γ = S.tail_span η := by
  rcases (hT.small _ hj).2 with h1 | h2
  · left
    have h_coeff_eq_15 : S.val (S.H_dominates_image η).1 ≤ 1 := by omega
    unfold galois_frame_structure.val at h_coeff_eq_15
    exact S.conjugation_injective (Finset.card_le_one.mp h_coeff_eq_15 _ (Finset.mem_filter.mpr ⟨S.action_membership_equiv.mpr hγ, he⟩) _
      (Finset.mem_filter.mpr ⟨S.action_membership_equiv.mpr hη, rfl⟩))
  · obtain ⟨-, -, -, hiff⟩ := (hK L S).2.2.2.1 η hη h2
    rcases (hiff (S.H_dominates_image γ) (S.action_membership_equiv.mpr hγ)).mp he with h | h
    · exact Or.inl (S.conjugation_injective h)
    · exact Or.inr (S.conjugation_injective h)

theorem special_set_covers_T (hT : S.small_set_condition T) {i : S.ι} (hi : i ∈ T) : ∃ γ ∈ S.count_in_N, γ.1 = i := by
  have h : 0 < S.val i := by
    have := (hT.small i hi).2
    omega
  unfold galois_frame_structure.val at h
  obtain ⟨γ, hγ⟩ := Finset.card_pos.mp h
  exact ⟨γ, (Finset.mem_filter.mp hγ).1, (Finset.mem_filter.mp hγ).2⟩

theorem outside_T_when_source_outside (hT : S.small_set_condition T) {η : S.dependent_pair_type} (hη : η.1 ∉ T) (hj : (S.H_dominates_image η).1 ∈ T) :
    (S.tail_span η).1 ∉ T := by
  rcases fixed_or_in_special_set S η with h | h
  · rw [h]; exact hη
  · intro hf
    have := hT.union_translated_tiles (S.H_dominates_image (S.tail_span η)) (S.action_membership_equiv.mpr h) (by rw [double_projection_first_component]; exact hj)
    rw [S.involution_is_identity] at this
    exact this hf

theorem next_preserves_outside_T (hT : S.small_set_condition T) {η : S.dependent_pair_type} (hη : η.1 ∉ T) : (S.next T η).1 ∉ T := by
  unfold galois_frame_structure.next
  split_ifs with hj
  · exact outside_T_when_source_outside hT hη hj
  · exact hj

theorem projected_in_T_implies_special {η : S.dependent_pair_type} (hη : η.1 ∉ T) (hj : (S.H_dominates_image η).1 ∈ T) : η ∈ S.count_in_N :=
  changed_first_component_implies_special S fun e => hη (by rw [← e]; exact hj)

theorem next_equals_when_projected_in_T {η : S.dependent_pair_type} (hj : (S.H_dominates_image η).1 ∈ T) : S.next T η = S.tail_span η := by
  unfold galois_frame_structure.next; rw [if_pos hj]

theorem next_equals_when_projected_outside_T {η : S.dependent_pair_type} (hj : (S.H_dominates_image η).1 ∉ T) : S.next T η = S.H_dominates_image η := by
  unfold galois_frame_structure.next; rw [if_neg hj]

theorem next_composition (hK : skeleton_axioms) (hT : S.small_set_condition T) {η : S.dependent_pair_type} (hη : η.1 ∉ T) :
    S.next T (S.next T η) = η := by
  by_cases hj : (S.H_dominates_image η).1 ∈ T
  · have h2 : (S.H_dominates_image (S.tail_span η)).1 ∈ T := by rw [double_projection_first_component]; exact hj
    rw [next_equals_when_projected_in_T hj, next_equals_when_projected_in_T h2]
    rcases fixed_or_in_special_set S η with h | h
    · rw [h, h]
    · rcases special_set_pair_uniqueness hK hT h h2 (projected_in_T_implies_special             hη hj) (double_projection_first_component S η).symm with h' | h'
      · rw [← h', ← h']
      · exact h'.symm
  · rw [next_equals_when_projected_outside_T hj, next_equals_when_projected_outside_T (by rw [S.involution_is_identity]; exact hη), S.involution_is_identity]

def lift_to_non_T_sigma {γ : S.dependent_pair_type} (h : γ.1 ∉ T) : Σ i : {i // i ∉ T}, valuation_subring_data_reduced_basis_valuation L (S.K i.1) := ⟨⟨γ.1, h⟩, γ.2⟩

theorem next_map_injective : Function.Injective (S.subtype_to_base T) := by
  rintro ⟨⟨i, hi⟩, P⟩ ⟨⟨j, hj⟩, Q⟩ h
  simp only [galois_frame_structure.subtype_to_base, Sigma.mk.inj_iff] at h
  obtain ⟨rfl, h⟩ := h
  cases h
  rfl

def next_on_sigma (hT : S.small_set_condition T) (β : Σ i : {i // i ∉ T}, valuation_subring_data_reduced_basis_valuation L (S.K i.1)) : Σ i : {i // i ∉ T}, valuation_subring_data_reduced_basis_valuation L (S.K i.1) :=
  lift_to_non_T_sigma (next_preserves_outside_T hT (η := S.subtype_to_base T β) β.1.2)

def minimal_poly_product (hK : skeleton_axioms) (hT : S.small_set_condition T) : S.restricted_involution_structure T where
  H_dominates_image := next_on_sigma hT
  pos := by
    obtain ⟨i⟩ := S.pos
    by_cases hi : i ∈ T
    · obtain ⟨γ, hγ, rfl⟩ := special_set_covers_T hT hi
      exact ⟨⟨_, hT.union_translated_tiles γ hγ hi⟩⟩
    · exact ⟨⟨i, hi⟩⟩
  involution_is_identity β := by
    apply next_map_injective
    exact next_composition hK hT (η := S.subtype_to_base T β) β.1.2
  fin := by
    refine (Set.Finite.preimage (f := S.subtype_to_base T) (Set.injOn_of_injective next_map_injective)
      S.count_in_N.finite_toSet).subset fun β hβ => ?_
    by_contra hn
    apply hβ
    have h0 : S.H_dominates_image (S.subtype_to_base T β) = S.subtype_to_base T β := S.not_mem_ramification_iff_fixed.mp hn
    apply next_map_injective
    show S.next T (S.subtype_to_base T β) = S.subtype_to_base T β
    rw [next_equals_when_projected_outside_T (by rw [h0]; exact β.1.2), h0]
  other β h hc := by
    have frame_derivative_formula : (S.next T (S.subtype_to_base T β)).1 = (S.subtype_to_base T β).1 := congrArg Subtype.val hc
    have kernel_nonzero : S.next T (S.subtype_to_base T β) ≠ S.subtype_to_base T β := fun e => h (next_map_injective e)
    by_cases hj : (S.H_dominates_image (S.subtype_to_base T β)).1 ∈ T
    · rw [next_equals_when_projected_in_T hj] at frame_derivative_formula kernel_nonzero
      exact hT.two_element_finset _ (projected_in_T_implies_special (η := S.subtype_to_base T β) β.1.2 hj) hj kernel_nonzero frame_derivative_formula
    · rw [next_equals_when_projected_outside_T hj] at frame_derivative_formula kernel_nonzero
      exact S.other _ kernel_nonzero frame_derivative_formula
  spec _ := rfl

theorem iff_sp_or_next {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (M : reduction_problem_data Ω F S) (i : S.ι) (x : valuation_subring_data_reduced_basis_valuation Ω F) :
    M.involution_group i x ↔ (M.sp x).1 = i ∨ (S.H_dominates_image (M.sp x)).1 = i := by
  constructor
  · rintro ⟨γ, rfl, h | h⟩
    · exact Or.inl (by rw [h])
    · right; rw [h, S.involution_is_identity]
  · rintro (h | h)
    · exact ⟨M.sp x, h, Or.inl rfl⟩
    · exact ⟨S.H_dominates_image (M.sp x), h, Or.inr (S.involution_is_identity _).symm⟩

theorem frame_K_nonzero (hK : skeleton_axioms) (hT : S.small_set_condition T) {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]
    (M : reduction_problem_data Ω F S) (x : valuation_subring_data_reduced_basis_valuation Ω F) : ∃ s : S.dependent_pair_type, s.1 ∉ T ∧ ∀ η : S.dependent_pair_type, η.1 ∉ T →
      ((s = η ∨ s = S.next T η) ↔ if (S.H_dominates_image η).1 ∈ T then M.involution_group (S.H_dominates_image η).1 x else M.Over x η) := by
  by_cases h0 : (M.sp x).1 ∈ T
  · obtain ⟨δ, hδ, h_delta_nonneg⟩ := special_set_covers_T hT h0
    have delta_in_t : δ.1 ∈ T := by rw [h_delta_nonneg]; exact h0
    refine ⟨S.H_dominates_image δ, hT.union_translated_tiles δ hδ delta_in_t, fun η hη => ?_⟩
    by_cases hj : (S.H_dominates_image η).1 ∈ T
    · rw [if_pos hj, iff_sp_or_next, next_equals_when_projected_in_T hj]
      constructor
      · rintro (h | h)
        · left; rw [← h_delta_nonneg, ← h, S.involution_is_identity]
        · left; rw [← h_delta_nonneg, ← double_projection_first_component S η, ← h, S.involution_is_identity]
      · intro h
        have hd : (S.H_dominates_image (S.H_dominates_image δ)).1 = (S.H_dominates_image η).1 := by
          rw [S.involution_is_identity, h_delta_nonneg]
          rcases h with h | h
          · exact h
          · by_cases hm : M.sp x ∈ S.count_in_N
            · have : (S.H_dominates_image (M.sp x)).1 ∈ T := by rw [h]; exact hj
              exact absurd this (hT.union_translated_tiles _ hm h0)
            · rw [S.not_mem_ramification_iff_fixed.mp hm] at h; exact h
        exact special_set_pair_uniqueness hK hT (projected_in_T_implies_special hη hj) hj (S.action_membership_equiv.mpr hδ) hd
    · rw [if_neg hj, next_equals_when_projected_outside_T hj]
      show _ ↔ (M.sp x = η ∨ M.sp x = S.H_dominates_image η)
      constructor
      · rintro (h | h)
        · exact absurd (by rw [← h, S.involution_is_identity]; exact delta_in_t) hj
        · exact absurd (by rw [← S.conjugation_injective h]; exact delta_in_t) hη
      · rintro (h | h)
        · exact absurd (by rw [← h]; exact h0) hη
        · exact absurd (by rw [← h]; exact h0) hj
  · refine ⟨M.sp x, h0, fun η hη => ?_⟩
    by_cases hj : (S.H_dominates_image η).1 ∈ T
    · rw [if_pos hj, iff_sp_or_next, next_equals_when_projected_in_T hj]
      constructor
      · rintro (h | h)
        · right; rw [h]
        · right; rw [h, double_projection_first_component]
      · rintro (h | h)
        · exact absurd (by rw [h]; exact hj) h0
        · exact special_set_pair_uniqueness hK hT (projected_in_T_implies_special hη hj) hj (projected_in_T_implies_special h0 (by rw [h]; exact hj)) h
    · rw [if_neg hj, next_equals_when_projected_outside_T hj]
      exact Iff.rfl

end special_set_pair_structure

open special_set_pair_structure in
theorem main_prop_implication_chain_10 : prop_implication_chain_10_valuation_chart_existence := by
  intro hK L Ω F _ _ _ _ S T hT
  refine ⟨minimal_poly_product hK hT, fun i hi => ?_, fun M => ?_⟩
  · obtain ⟨γ, hγ, rfl⟩ := special_set_covers_T hT hi
    exact ⟨lift_to_non_T_sigma (γ := S.H_dominates_image γ) (hT.union_translated_tiles γ hγ hi), by show (S.H_dominates_image (S.H_dominates_image γ)).1 = γ.1; rw [S.involution_is_identity]⟩
  · have h := fun x => frame_K_nonzero hK hT M x
    choose s hs h_choice_6 using h
    refine ⟨fun x => lift_to_non_T_sigma (hs x), fun p β x => ?_⟩
    show lift_to_non_T_sigma (hs x) = β ∨ lift_to_non_T_sigma (hs x) = next_on_sigma hT β ↔ _
    rw [← h_choice_6 x (S.subtype_to_base T β) β.1.2]
    constructor
    · rintro (h | h)
      · left; exact congrArg (S.subtype_to_base T) h
      · right; exact congrArg (S.subtype_to_base T) h
    · rintro (h | h)
      · left; exact next_map_injective h
      · right; exact next_map_injective h

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
