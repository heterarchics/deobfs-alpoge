module
public import Proofs.kahler_differential_rank
public import Proofs.valuation_transcendence_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open NumberField Module Polynomial valuation_height_bounds_4.heights_valuations_kahler

def height_bound_transcendence : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n : ℕ, ∀ (F : Type) [Field F] [CharZero F] (K : Type) [Field K]
  [Algebra F K], transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank F K = g → ∃ (G : F[X][X]) (t y : K), valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t y ∧ bounded_bivariate_polynomial G n

def intermediate_field_finite_generation : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → intermediate_field_condition F K

def bounded_counting_property_valuation_transcendence_main (𝒟 : Set ℕ) : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ d ∈ 𝒟, ∃ C : ℝ, 0 ≤ C ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank F K = g → ∀ (G : F[X][X]) (t y : K), valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t y → bounded_bivariate_polynomial G n →
      {O ∈ upper_range_set F K | ¬ ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
        diophantine_approximation_height_bounds.ht a ≤ A * (normalized_sum_all_places G + 1 + C * (1 + Real.log |(discr F : ℝ)|))}.encard ≤ N

def descent_property_valuation_transcendence_main (𝒟 : Set ℕ) : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n₀ : ℕ, ∀ (n : ℕ) (A η : ℝ), 0 < η → ∃ N : ℕ, ∀ d ∈ 𝒟,
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank F K = g → ∀ (G : F[X][X]) (t y : K), valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t y → bounded_bivariate_polynomial G n →
      ∀ J : ℝ, normalized_sum_all_places G ≤ J →
        (N : ℕ∞) < {O ∈ upper_range_set F K | ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
          diophantine_approximation_height_bounds.ht a ≤ A * J}.encard →
        ∃ (G' : F[X][X]) (t' y' : K), valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G' t' y' ∧ bounded_bivariate_polynomial G' n₀ ∧
          normalized_sum_all_places G' ≤ η * J + C * (1 + Real.log |(discr F : ℝ)|)

def transcendental_place_bound : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], transcendental_extension_with_trivial_residues_heights_valuations_kahler F K →
  ∀ t : K, Transcendental F t → ∀ Z : Set F,
    {O ∈ upper_range_set F K | ∃ a ∈ Z, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1}.encard ≤
      finrank (IntermediateField.adjoin F {t}) K * Z.encard

def main_implication_transcendental : Prop := intermediate_field_finite_generation → transcendental_exceptional_bound → transcendental_place_bound

def bounded_height_finiteness_valuation_transcendence_main : Prop := ∀ (d : ℕ) (B : ℝ), ∃ k : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  {a : F | diophantine_approximation_height_bounds.ht a ≤ B}.encard ≤ k

def bounded_height_implication : Prop := bounded_height_framework.height_conjectures_and_cross_ratio.bounded_log_height_finite → bounded_height_finiteness_valuation_transcendence_main

def main_theorem_conditional_valuation_transcendence_main : Prop := height_bound_transcendence → transcendental_place_bound → bounded_height_finiteness_valuation_transcendence_main → (∀ d : ℕ, bounded_counting_property_valuation_transcendence_main {d}) →
  (∀ d : ℕ, descent_property_valuation_transcendence_main {d}) → bounded_small_valuation_count

def uniform_main_theorem_conditional : Prop := height_bound_transcendence → bounded_counting_property_valuation_transcendence_main Set.univ → descent_property_valuation_transcendence_main Set.univ → height_bound_for_good_polynomials

end bounded_height_framework.valuation_transcendence_main
