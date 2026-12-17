module
public import Proofs.valuation_transcendence_6

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open NumberField Module Polynomial valuation_height_bounds_4.heights_valuations_kahler

def unique_factorization_implies_field_isomorphism : Prop := ∀ (F K K' : Type) [Field F] [Field K] [Algebra F K] [Field K'] [Algebra F K']
  (G : F[X][X]) (t y : K) (t' y' : K'), valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t y → valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t' y' →
    Nonempty (K ≃ₐ[F] K')

def bounded_elements_finite_implies_bounded_polys_finite : Prop := ∀ (F : Type) [Field F] [NumberField F], (∀ H : ℝ, {a : F | diophantine_approximation_height_bounds.ht a ≤ H}.Finite) →
  ∀ (n : ℕ) (H : ℝ), {G : F[X][X] | bounded_bivariate_polynomial G n ∧ log_height_with_one G ≤ H}.Finite

def facts_to_conclusion : Prop := height_bound_for_good_polynomials → bounded_height_finiteness_valuation_transcendence_main → bounded_elements_finite_implies_bounded_polys_finite → unique_factorization_implies_field_isomorphism → many_isomorphic_extensions

def kahler_differential_main : Prop := ∀ n : ℕ, ∃ γ : ℕ, ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (G : F[X][X]) (t y : K), transcendental_extension_class_derivation_conductor_valuation F K → valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t y → bounded_bivariate_polynomial G n → valuation_height_bounds_4.heights_valuations_kahler.defect_of_curve F K ≤ γ

def bivariate_polynomial_divisibility : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K] (G : F[X][X])
  (t y : K), transcendental_extension_class_derivation_conductor_valuation F K → valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t y → G.IsPrimitive → ∀ a b : F, G.evalEval a b = 0 →
    (derivative G).evalEval a b ≠ 0 → ∃ O ∈ morphism_group F K, t ∈ O ∧ y ∈ O ∧
      O.valuation (t - algebraMap F K a) < 1 ∧ O.valuation (y - algebraMap F K b) < 1

def resultant_degree_bounds_2 : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K] (G : F[X][X]) (t y : K)
  (n : ℕ), valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t y → bounded_bivariate_polynomial G n → G.IsPrimitive →
    {p : F × F | G.evalEval p.1 p.2 = 0 ∧ (derivative G).evalEval p.1 p.2 = 0}.encard ≤ n ^ 2 * (2 * n - 1)

def approximation_smooth_points : Prop := bounded_valuation_count_by_degree → kahler_differential_main → bivariate_polynomial_divisibility → resultant_degree_bounds_2 → bounded_rational_points_on_curves

end bounded_height_framework.valuation_transcendence_main
