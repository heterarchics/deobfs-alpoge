import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

theorem trivial_implication_chain_placeholder : herbrand_decomposition_complexity_implies_bounded_complexity := by
  intro height_with_unity_prepended h_analytic_solution h_hahn_valuation h_intro_109 intro_5 h_extra_49 F _ _ C
  obtain ⟨hff, h_bound_97, -, -⟩ := h_extra_49 F C
  obtain ⟨hfd, hH⟩ := (height_with_unity_prepended F C.field).2 hff
  refine ⟨h_bound_97 ▸ hfd, ?_, fun U V hUV => ?_⟩
  · obtain ⟨φ, hφ, -⟩ := hff.1
    obtain ⟨G⟩ := h_intro_109 F C.field φ hφ.ne_zero
    obtain ⟨C', -, -, ⟨e⟩, U', V', hU', hV', hcov⟩ := intro_5 F C.field φ G hff hφ
    obtain ⟨i, -⟩ := (h_hahn_valuation F C C').2 ⟨e.symm⟩
    open AlgebraicGeometry in
    refine ⟨i.hom ⁻¹ᵁ U', i.hom ⁻¹ᵁ V', hU'.preimage_of_isIso i.hom,
      hV'.preimage_of_isIso i.hom, ?_⟩
    open AlgebraicGeometry in
    rw [← Scheme.Hom.preimage_sup, hcov, Scheme.Hom.preimage_top]
  · obtain ⟨A, B, hAB, hA, hB, hAB'⟩ := h_analytic_solution F C U V hUV
    obtain ⟨h1, h2⟩ := hH A B hAB
    unfold hahn_series_homogeneous
    rw [hA, hB, hAB']
    refine ⟨h1, ?_⟩
    rw [h2, genus_2, h_bound_97]

end bounded_height_framework.smooth_proper_integral_curve
