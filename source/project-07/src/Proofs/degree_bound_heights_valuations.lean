module
public import Proofs.integral_lift_descent_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_4.matrix_filtration_data

def degree_bound_existence_heights_valuations_kahler (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K]
  [Algebra F K], transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → 2 ≤ kaehler_differential_rank F K → G (kaehler_differential_rank F K) < (upper_range_set F K).encard →
    ∃ (P : F[X][X]) (t y : K), entropy_axioms_full P t y ∧ bounded_bivariate_polynomial P (12 * kaehler_differential_rank F K ^ 3) ∧
      max_coeff_nat_abs P ≤ G (kaehler_differential_rank F K + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def height_nonneg_and_iterate_bounds : Prop := existence_of_special_polynomials g_cubed_times_twelve → ∀ G G', Lift G G' → cardinality_bound_statement G → combined_bound_statement G →
  unconditional_height_bound_implicit_height_bound_framework G → degree_bound_existence_heights_valuations_kahler G'

end valuation_height_bounds_4.heights_valuations_kahler
