import Proofs.iterated_ackermann_growth
import Proofs.transcendental_place_correspondence

namespace bounded_height_framework.smooth_proper_integral_curve
open valuation_height_bounds_4.heights_valuations_kahler Module NumberField Polynomial

def bounded_degree_polynomial_existence_field_extension_valuation (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F), 2 ≤ C.complexity_degree →
  G C.complexity_degree < ENat.card C.valuation_data_diophantine_approximation_framework_2 → ∃ (P : F[X][X]) (t y : C.field), entropy_axioms_full P t y ∧ valuation_height_bounds_4.heights_valuations_kahler.bounded_bivariate_polynomial P (G C.complexity_degree) ∧
    bounded_level_bound P ≤ G (C.complexity_degree + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem evaluation_continuity_factorization.number_field_data_extraction (w : evaluation_continuity_factorization) {F : Type} [Field F] [NumberField F] (C : smooth_proper_integral_curve F) : transcendental_extension_with_trivial_residues_heights_valuations_kahler F C.field ∧
    C.complexity_degree = valuation_height_bounds_4.heights_valuations_kahler.complexity_degree F C.field ∧ ENat.card C.valuation_data_diophantine_approximation_framework_2 = (upper_range_set F C.field).encard := by
  obtain ⟨h, triple_from_pair, -, e, -⟩ := w F C
  exact ⟨h, congrArg (fun N : Submodule F _ => finrank F N) triple_from_pair, ENat.card_congr e⟩

theorem property_G_implies_property_H (w : evaluation_continuity_factorization) {G : ℕ → ℕ} (h : fiber_count_bound_heights_valuations_kahler G) : bounded_sections_by_function G := fun F _ _ C two => by
  obtain ⟨to_multilinear_map, gen, card⟩ := w.number_field_data_extraction C
  rw [gen] at two ⊢
  exact card ▸ h F _ to_multilinear_map two

theorem property_implies_property (w : evaluation_continuity_factorization) {G : ℕ → ℕ} (h : polynomial_factorization_bound_heights_valuations_kahler G) : bounded_degree_polynomial_existence_field_extension_valuation G := fun F _ _ C two many => by
  obtain ⟨to_multilinear_map, gen, card⟩ := w.number_field_data_extraction C
  rw [gen] at two many ⊢
  exact h F _ to_multilinear_map two (card ▸ many)

end bounded_height_framework.smooth_proper_integral_curve
