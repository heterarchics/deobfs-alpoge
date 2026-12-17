import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem loc_prop_5_localization_main_results_3 : loc_prop_5_localization_main_results_2 := by
  intro T hb h1 h2 L Ω F _ _ _ _ _ _ t₀ hB X b S M hM P c hP hE hm
  choose C hc using fun e : P => T.valuation_chart L Ω F t₀ hB X b S M hM e.1 (hE _ e.2).1 (c e.1) (hm _ e.2)
  obtain ⟨I⟩ := T.reindex_sum_type L Ω F S P C hE
  obtain ⟨sp, p, hs⟩ := T.chart_splitting_prop L Ω F S P C hE I M
  have a1 := T.valuation_tower_property L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs
  have hM' : good_model b.1 (M.extend_model_from_indexed_family I sp p) := ⟨a1.1, T.valuation_chart_prop L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs,
    T.valuation_extension_map L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs, a1.2⟩
  obtain ⟨g1, g2⟩ := h1 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs hM'
  have interleaved_element_construction := fun n => (hb L Ω F t₀ hB X b S M hM n).1
  have inj : ∀ β β', S.sum_map_inl_x C β = S.sum_map_inl_x C β' → β = β' := by
    rintro ⟨i, Q⟩ ⟨j, Q'⟩ h
    obtain ⟨h3, h4⟩ := Sigma.mk.inj h
    obtain rfl := Sum.inl.inj h3
    obtain rfl := eq_of_heq h4
    rfl
  refine ⟨I.extend_system, M.extend_model_from_indexed_family I sp p, P.image (S.sum_map_inl_x C), ⟨T.loc.fill L Ω F t₀ hB X b _ _ hM', ?_, fun β => ?_, ?_⟩,
    fun φ => ?_⟩
  · exact Finset.forall_mem_image.mpr fun β h => (hs.nodes.1 β).mpr (hP.sub h)
  · rcases hs.cases β with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
    · rw [g1]
      exact hP.gen β
    · obtain ⟨s, s1, s2, main_theorem_chain_2_main_implication_chains⟩ := hP.gen e.1
      exact ⟨s, s1, s2, h2 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs e l 3 s ((interleaved_element_construction 3 s).mp ⟨s1, s2⟩ _) main_theorem_chain_2_main_implication_chains⟩
  · refine Finset.forall_mem_image.mpr fun β h => ?_
    obtain ⟨s, s1, s2, main_theorem_chain_2_main_implication_chains⟩ := hP.free β h
    refine ⟨s, s1, s2, Finset.forall_mem_image.mpr fun β' h' => ?_⟩
    rw [g1]
    refine (main_theorem_chain_2_main_implication_chains β' h').trans ?_
    by_cases h3 : β' = β
    · exact (if_pos h3).trans (if_pos (congrArg (S.sum_map_inl_x C) h3)).symm
    · exact (if_neg h3).trans (if_neg (mt (inj _ _) h3)).symm
  · rw [membership_characterization_localization_main_results]
    refine and_congr_right fun h => Finset.forall_mem_image.trans (forall₂_congr fun β hβ => ?_)
    rw [g1]
    exact g2 ⟨β, hβ⟩ _ ((interleaved_element_construction 2 φ).mp h β)

end bounded_height_framework.scheme_height_bounds.Loc
