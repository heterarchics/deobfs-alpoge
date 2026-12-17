import Proofs.approximation_divisibility

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data smooth_proper_integral_curve.extended_curve_data
open approximation_divisibility_specialization

theorem condition_level_7_implies_bounded_set_with_height_condition (h : condition_level_7) : high_rank_index_type := by
  intro K L _ _ _ _ Φ d S W U hW index_map_fin2_to_fin7
  obtain ⟨γ, g⟩ := h.span_cone_pairing K L Φ d S
  obtain ⟨τ, c⟩ := h.special_inverse_2 K L Φ d S W hW
  obtain ⟨y, n, -, e⟩ := c U fun a => (index_map_fin2_to_fin7 a).2
  obtain ⟨m, hm, V, s, construction_exists, u, r⟩ := Φ.composition_is_well_behaved ⊤ y trivial
  obtain ⟨v, frame_derivative_formula⟩ := ex (valuation_unit_if_both_le_one n.1 u).2.1
  refine ⟨m, hm, v * γ y ^ m, γ y, size g n, by rw [map_mul, valuation_eq_one_from_data n u frame_derivative_formula, one_mul, map_pow], fun U' c' => ?_⟩
  obtain ⟨z, n', sp, -⟩ := c U' c'
  refine ⟨γ z, size g n', ?_⟩
  have w := mul frame_derivative_formula (pow ((g y n.1).2.1 z n'.1) m)
  rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero _ (function_field_nonzero (f_is_additive _).2.1 y))] at w
  have := (U'.valuation_le_one_iff _).2 (ring_hom_maps_into_subfield (n'.2 _ (r z (sp.mem_open V.2 (e index_map_fin2_to_fin7 ▸ construction_exists))).1) w)
  rwa [div_pow, ← mul_div_assoc, map_div₀, map_pow,
    div_le_one₀ (pow_pos (zero_lt_iff.2 (by simpa using (g z n'.1).1)) _)] at this

end bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
