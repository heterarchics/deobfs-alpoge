import Proofs.manifold_chart_structure
import Proofs.complex_structure_linearity

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem subst_identities_imply_compatible_shifts : extended_hypotheses_spectral_sl2_analytic_3 → family_moment_map_linearity_conditions := by
  intro C n Z₀ B _ _ _ O Z Φ μ 𝓢 m t
  obtain ⟨a1, -, -, -, iterated_double_bound_ackermann_five, -⟩ := C.D1 n Z₀
  obtain ⟨box_power, -, card_le_two_pow_threshold, complex_expression_le_bound, -⟩ := C.D1 n (Z t)
  refine ⟨fun z => iterated_double_bound_ackermann_five _ fun x hx => ?_, fun v z => ?_, fun a v w z => ?_⟩
  · obtain ⟨D, c₀, c, φ, L, h1, h2⟩ := m.loc x t t.2
    obtain ⟨field_extension_valuation_closure, existence_of_t_and_pi, -⟩ := complex_expression_le_bound (c t) _ (box_power _ (L.c_prime_is_valid t)).1 (box_power _ ((Z t).c_prime_is_valid z)).1 (Φ t x) ⟨(complex_structure_transfer.weighted_pair_construction L t h1 h2).1, (complex_structure_transfer.conditional_mid _ _ _).1 hx⟩
    exact ⟨c₀, (a1 _ L.h_diff_chart).1, h1, complex_structure_transfer.triple_span_set L t h1 h2 field_extension_valuation_closure existence_of_t_and_pi⟩
  · obtain ⟨x, rfl⟩ := (Φ t).surjective z
    obtain ⟨D, c₀, c, φ, L, h1, h2⟩ := m.loc x t t.2
    exact ⟨c t, complex_structure_transfer.submodule_filter_set L t h1 h2 v⟩
  · obtain ⟨x, rfl⟩ := (Φ t).surjective z
    obtain ⟨D, c₀, c, φ, L, h1, h2⟩ := m.loc x t t.2
    have p := (c t).map_source (complex_structure_transfer.weighted_pair_construction L t h1 h2).1
    exact complex_structure_transfer.linear_map_preserves_reduction L t h1 h2 ((box_power _ (L.c_prime_is_valid t)).2 _ p).1 (card_le_two_pow_threshold _ (box_power _ (L.c_prime_is_valid t)).1 _ p).1 a v w

end ideal_saturation_main_theorems.spectral_sl2_analytic
