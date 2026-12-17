module
public import Proofs.valuation_transcendence_3

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open NumberField Module Polynomial valuation_height_bounds_4.heights_valuations_kahler

def unique_factorization_implies_field_isomorphism : Prop := ∀ (F K K' : Type) [Field F] [Field K] [Algebra F K] [Field K'] [Algebra F K']
  (G : F[X][X]) (t y : K) (t' y' : K'), valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t y → valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t' y' →
    Nonempty (K ≃ₐ[F] K')

def bounded_elements_finite_implies_bounded_polys_finite : Prop := ∀ (F : Type) [Field F] [NumberField F], (∀ H : ℝ, {a : F | diophantine_approximation_height_bounds.ht a ≤ H}.Finite) →
  ∀ (n : ℕ) (H : ℝ), {G : F[X][X] | bounded_bivariate_polynomial G n ∧ max_coeff_nat_abs G ≤ H}.Finite

def facts_to_conclusion : Prop := height_bound_for_good_polynomials → bounded_height_finiteness_valuation_transcendence_main → bounded_elements_finite_implies_bounded_polys_finite → unique_factorization_implies_field_isomorphism → many_isomorphic_extensions

def kahler_differential_main : Prop := ∀ n : ℕ, ∃ γ : ℕ, ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (G : F[X][X]) (t y : K), transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t y → bounded_bivariate_polynomial G n → valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank F K ≤ γ

def bivariate_polynomial_divisibility : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K] (G : F[X][X])
  (t y : K), transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t y → G.IsPrimitive → ∀ a b : F, G.evalEval a b = 0 →
    (derivative G).evalEval a b ≠ 0 → ∃ O ∈ upper_range_set F K, t ∈ O ∧ y ∈ O ∧
      O.valuation (t - algebraMap F K a) < 1 ∧ O.valuation (y - algebraMap F K b) < 1

def resultant_degree_bounds_2 : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K] (G : F[X][X]) (t y : K)
  (n : ℕ), valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t y → bounded_bivariate_polynomial G n → G.IsPrimitive →
    {p : F × F | G.evalEval p.1 p.2 = 0 ∧ (derivative G).evalEval p.1 p.2 = 0}.encard ≤ n ^ 2 * (2 * n - 1)

def main_conjecture_chain_two_height_bound_conjecture_chain_3 : Prop := bounded_valuation_count_by_degree → kahler_differential_main → bivariate_polynomial_divisibility → resultant_degree_bounds_2 → bounded_rational_points_on_curves

end bounded_height_framework.valuation_transcendence_main
