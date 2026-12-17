import Proofs.padic_norm_bounds
import Proofs.additive_spec_hom

namespace axiom_bundle.valuation_integrality_spectral

open NumberField galois_stabilizer_arithmetic IsDedekindDomain WithZero
variable {K : field_structure_def} [NumberField K] {w : rule_entry K}

theorem valuation_composition_identity_valuation_norm_equivalences (E : padic_data w) : padic_norm_roots_of_unity.height_one_ideal (E.e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) = w :=
  HeightOneSpectrum.ext (Ideal.ext fun z => (E.above z).symm)

theorem valuation_span_power_bound_generic_point_valuation (E : padic_data w) {a : K} : w.valuation K a ≤ 1 ↔ ‖E.e a‖ ≤ 1 := by
  have := padic_norm_roots_of_unity.valuation_le_one_iff_norm_le_one_padic_norm_bounds_and_embeddings (E.e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) (z := a)
  rwa [valuation_composition_identity_valuation_norm_equivalences] at this

theorem valuation_lt_one_iff_norm_lt_one_valuation_norm_equivalences (E : padic_data w) {a : K} : w.valuation K a < 1 ↔ ‖E.e a‖ < 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h := valuation_span_power_bound_generic_point_valuation E (a := a⁻¹)
  have h1 : 0 < w.valuation K a := zero_lt_iff.2 ((map_ne_zero _).2 ha)
  have h2 : 0 < ‖E.e a‖ := by simpa using ha
  rw [map_inv₀, inv_le_one₀ h1, IntermediateField.coe_inv, map_inv₀, norm_inv, inv_le_one₀ h2] at h
  rw [← not_le, ← not_le, h]

end axiom_bundle.valuation_integrality_spectral
