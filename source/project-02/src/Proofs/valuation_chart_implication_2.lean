import Proofs.sum_type_reindex_injection
import Proofs.valuation_reduction_map_2

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.valuation_chart_existence

open scoped Classical

theorem main_result_implication_chain_valuation_chart_existence : valuation_chart_bound_implication := by
  intro G K hMI intro_hypothesis_7 L Ω F _ _ _ _ _ _ t hB X b S M hM E c C I sp p hE h_zero_locus_line h_ideal_6
  have h_le_two_s_minus_t : ∀ e : E, S.H_dominates_image e.1 ∉ E := fun e => (hE e.1 e.2).2
  have hc : ∀ e : E, c e.1 ≠ 0 := by
    intro e h0
    have := (h_zero_locus_line e).max_distance.2 (hE _ e.2).1
    rw [h0, map_zero] at this
    simp at this
  have sigma_fst_is_nat_fn := fun e : E => hMI L Ω F t hB X b S M hM e.1 (c e.1) (C e).m (hc e) (h_zero_locus_line e).max_distance (h_zero_locus_line e).mid
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro (i | e) c0
    · exact hM.ext i c0
    · exact (h_zero_locus_line e).verts.ext () c0
  · rintro (i | e) (i' | e') h
    · exact congrArg Sum.inl (hM.inj h)
    · exact absurd h.symm ((sigma_fst_is_nat_fn e').2.1 i)
    · exact absurd h ((sigma_fst_is_nat_fn e).2.1 i')
    · have h2 : M.par_valuation_condition b.1 e'.1 (c e'.1) (C e).m := by
        have := (h_zero_locus_line e').mid
        change (C e).m = (C e').m at h
        rw [h]
        exact this
      rcases (sigma_fst_is_nat_fn e).2.2.1 e'.1 (c e'.1) (hc e') (h_zero_locus_line e').max_distance h2 with h3 | h3
      · exact congrArg Sum.inr (Subtype.ext h3.symm)
      · exact absurd (h3 ▸ e'.2) (h_le_two_s_minus_t e)
  · rintro (i | e)
    · exact hM.cast_zmod_add i
    · exact (h_zero_locus_line e).verts.cast_zmod_add ()
  · rintro (i | e)
    · exact hM.cast_zmod_mul i
    · exact (h_zero_locus_line e).verts.cast_zmod_mul ()
  · rintro (i | e)
    · exact hM.extend_valuation_algebra_map i
    · exact (h_zero_locus_line e).verts.extend_valuation_algebra_map ()
  · rintro (i | e)
    · exact hM.extend_valuation_zero i
    · exact (h_zero_locus_line e).verts.extend_valuation_zero ()
  · rintro (i | e)
    · exact hM.reduced_surjective i
    · exact (h_zero_locus_line e).verts.reduced_surjective ()
  · rintro (i | e)
    · exact hM.frame i
    · exact (h_zero_locus_line e).verts.frame ()
  · intro w hw
    obtain ⟨β, hβ⟩ := hM.centre w hw
    have edge : ∀ e : E, (∀ a ∈ M.computable_with_exp_bound e.1, w a ≤ 1) → ∃ β' : I.extend_system.dependent_pair_type, ∀ a ∈ (M.extend_model_from_indexed_family I sp p).computable_with_exp_bound β', w a ≤ 1 := by
      intro e he
      obtain ⟨l, hl⟩ := intro_hypothesis_7 L Ω F t hB X b S M hM e.1 (hE _ e.2).1 (c e.1) (C e) (h_zero_locus_line e) w hw he
      refine ⟨S.inject_extended_element C e l, fun a ha => hl a (fun x hx hτ => ha.1 x ((h_ideal_6.cut e l x).2 ⟨hx, hτ⟩)) ha.2.1 ?_ ?_⟩
      · rintro rfl
        have k : I.extend_system.H_dominates_image (S.inject_extended_element C e none) = S.sum_map_inl_x C e.1 := by
          show I.H_dominates_image (S.inject_extended_element C e none) = S.sum_map_inl_x C e.1
          rw [← I.head e, I.involution_is_identity]
        have := ha.2.2
        rw [k] at this
        exact this
      · rintro rfl
        have k : I.extend_system.H_dominates_image (S.inject_extended_element C e (some 0)) = S.sum_map_inl_x C (S.H_dominates_image e.1) := by
          show I.H_dominates_image (S.inject_extended_element C e (some 0)) = S.sum_map_inl_x C (S.H_dominates_image e.1)
          rw [← I.tail e, I.involution_is_identity]
        have := ha.2.2
        rw [k] at this
        exact this
    by_cases h1 : β ∈ E
    · exact edge ⟨β, h1⟩ hβ
    · by_cases h2 : S.H_dominates_image β ∈ E
      · exact edge ⟨S.H_dominates_image β, h2⟩ (by rw [M.module_map_invariance]; exact hβ)
      · refine ⟨S.sum_map_inl_x C β, fun a ha => hβ a ⟨fun x hx => ha.1 x ((h_ideal_6.keep β h1 h2 x).2 hx), ha.2.1, ?_⟩⟩
        have k : I.extend_system.H_dominates_image (S.sum_map_inl_x C β) = S.sum_map_inl_x C (S.H_dominates_image β) := I.keep β h1 h2
        have := ha.2.2
        rw [k] at this
        exact this

end bounded_height_framework.reduced_basis_valuation.valuation_chart_existence
