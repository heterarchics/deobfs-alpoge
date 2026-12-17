import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

theorem prop_implication_g_field_extension_valuation_3 : uniform_domain_and_canonical_model_implies_curve_existence := by
  intro h_intro_109 intro_5 F K _ _ _ _ hK
  obtain ⟨t, ht, -⟩ := hK.1
  have height_of_finite_family_nonneg : t ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  obtain ⟨G⟩ := h_intro_109 F K t height_of_finite_family_nonneg
  obtain ⟨C, -, -, hC, -⟩ := intro_5 F K t G hK ht
  exact ⟨C, hC⟩

end bounded_height_framework.smooth_proper_integral_curve
