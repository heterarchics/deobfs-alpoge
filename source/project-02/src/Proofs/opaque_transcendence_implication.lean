import Proofs.valuation_subring_correspondence
import Proofs.integral_closure_valuation_5

namespace bounded_height_framework.filter_structure_shift_lift_convexity
open integral_closure_valuation_correspondence

theorem opaque_implication_from_basic_property (h : basic_property_axiom) : frame_element_transcendence := by
  intro K L _ _ _ _ _ _ W hW f hf
  have hb := (h.basic K L W hW).2.2.1
  have g : good_valuation_subring_property W f := fun V hV => ⟨(hb V).2.1, ((hb V).2.2.2 f hV).2⟩
  have ne := valuation_subring_set_nonempty h.finite_cover_val_subring W hf
  have := valuation_derivation_degree.V.transcendental_finite_dimensional_valuation_derivation_degree hf
  obtain ⟨R, hR⟩ := exists_valuation_matching_gauss_norm hf g ne
  have g' : integral_closure_condition_integral_closure_valuation_correspondence W f R := ⟨ne.imp fun V hV => ⟨hV, (hR _).2 ⟨V, hV, rfl⟩⟩, fun x => (integral_iff_in_all_valuations hR).2⟩
  refine ⟨set_S_is_finite hR, ne, valuation_set_invariant_under_inverse h hW f, adjoin_top_iff_valuation_bound f, adjoin_W_char_through_valuations h hW hf g', exists_poly_rep_with_coeffs_in_W h hW hf g', exists_denominator_in_adjoin_integral_closure_valuation_correspondence h hW hf g',
    fun V hV x hx => ?_, tensor_product_residue_map hR⟩
  obtain ⟨s, h1, h2, h3⟩ := exists_unit_times_element_in_all_valuations hR hV hx
  exact exists_subring_element_with_valuation_one g (exists_denominator_in_adjoin_integral_closure_valuation_correspondence h hW hf g') hV h1 h2 h3

end bounded_height_framework.filter_structure_shift_lift_convexity
