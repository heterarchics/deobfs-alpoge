module
public import Proofs.kahler_differential_rank
public import Proofs.implicit_height_bound

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_4.matrix_filtration_data

def fiber_count_bound_heights_valuations_kahler (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K],
  transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → 2 ≤ kaehler_differential_rank F K → (upper_range_set F K).encard ≤ G (kaehler_differential_rank F K + finrank ℚ F)

def polynomial_factorization_bound_heights_valuations_kahler (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K],
  transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → 2 ≤ kaehler_differential_rank F K → G (kaehler_differential_rank F K) < (upper_range_set F K).encard →
    ∃ (P : F[X][X]) (t y : K), entropy_axioms_full P t y ∧ bounded_bivariate_polynomial P (G (kaehler_differential_rank F K)) ∧
      max_coeff_nat_abs P ≤ G (kaehler_differential_rank F K + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def zero_set_cardinality_bound_heights_valuations_kahler (G : ℕ → ℕ) : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (K : Type) [Field K]
  [Algebra F K] (P : F[X][X]) (t y : K), transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → 2 ≤ kaehler_differential_rank F K → entropy_axioms_full P t y → bounded_bivariate_polynomial P n → P.IsPrimitive →
    {p : F × F | P.evalEval p.1 p.2 = 0}.encard ≤ G (n + finrank ℚ F)

def discriminant_and_height_bound (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (T : Set F) (H : ℝ), IntermediateField.adjoin ℚ T = ⊤ → 0 ≤ H → (∀ x ∈ T, diophantine_approximation_height_bounds.ht x ≤ H) →
    Real.log |(discr F : ℝ)| ≤ G (finrank ℚ F) * (1 + H)) ∧
  ∀ H : ℕ, {x : F | diophantine_approximation_height_bounds.ht x ≤ H}.encard ≤ G (finrank ℚ F + H)

def discriminant_log_height_bounds : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → discriminant_and_height_bound G'

def lift_implies_all_bounds : Prop := ∀ G G' : ℕ → ℕ, level_relation 5 G G' →
  (unconditional_height_bound_implicit_height_bound_framework G → polynomial_factorization_bound_heights_valuations_kahler G') ∧ (degree_constrained_height_bound G → fiber_count_bound_heights_valuations_kahler G' ∧ zero_set_cardinality_bound_heights_valuations_kahler G')

end valuation_height_bounds_4.heights_valuations_kahler
