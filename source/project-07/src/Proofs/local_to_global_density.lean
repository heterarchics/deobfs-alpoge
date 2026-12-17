module
public import Proofs.nullstellensatz_transcendence

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open NumberField Module Polynomial valuation_height_bounds_4.heights_valuations_kahler

def many_small_vanishing_exists (𝒟 : Set ℕ) (g n₀ n : ℕ) (A η : ℝ) (I : Ideal (mv_poly_ring_valuation_transcendence_main n)) (f : mv_poly_ring_valuation_transcendence_main n) : Prop :=
  ∃ N : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (K : Type) [Field K] [Algebra F K], transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank F K = g →
      ∀ (G : F[X][X]) (t y : K), entropy_axioms_full G t y → bounded_bivariate_polynomial G n → weak_nullstellensatz_condition I f (coeff_pair_eval n G) →
        ∀ J : ℝ, max_coeff_nat_abs G ≤ J →
          (N : ℕ∞) < {O ∈ upper_range_set F K | ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
            diophantine_approximation_height_bounds.ht a ≤ A * J}.encard →
          ∃ (G' : F[X][X]) (t' y' : K), entropy_axioms_full G' t' y' ∧ bounded_bivariate_polynomial G' n₀ ∧
            max_coeff_nat_abs G' ≤ η * J + C * (1 + Real.log |(discr F : ℝ)|)

def bounded_bad_places_count (𝒟 : Set ℕ) (g n N : ℕ) (A : ℝ) (I : Ideal (mv_poly_ring_valuation_transcendence_main n)) (f : mv_poly_ring_valuation_transcendence_main n) : Prop :=
  ∀ d ∈ 𝒟, ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (K : Type) [Field K] [Algebra F K], transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank F K = g →
      ∀ (G : F[X][X]) (t y : K), entropy_axioms_full G t y → bounded_bivariate_polynomial G n → weak_nullstellensatz_condition I f (coeff_pair_eval n G) →
        {O ∈ upper_range_set F K | ¬ ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
          diophantine_approximation_height_bounds.ht a ≤ A * (max_coeff_nat_abs G + 1 + C * (1 + Real.log |(discr F : ℝ)|))}.encard ≤ N

def local_to_global_prime_ideal_property : Prop := ∀ (𝒟 : Set ℕ) (g n₀ n : ℕ) (A η : ℝ),
  (∀ ℘ : Ideal (mv_poly_ring_valuation_transcendence_main n), ℘.IsPrime → ∃ f ∉ ℘, many_small_vanishing_exists 𝒟 g n₀ n A η ℘ f) → many_small_vanishing_exists 𝒟 g n₀ n A η ⊥ 1

def local_to_global_bound_property : Prop := ∀ (𝒟 : Set ℕ) (g n : ℕ),
  (∀ ℘ : Ideal (mv_poly_ring_valuation_transcendence_main n), ℘.IsPrime → ∃ f ∉ ℘, ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ bounded_bad_places_count 𝒟 g n N A ℘ f) →
    ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ bounded_bad_places_count 𝒟 g n N A ⊥ 1

def uniform_local_density_property (𝒟 : Set ℕ) : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n₀ : ℕ, ∀ (n : ℕ) (A η : ℝ), 0 < η →
  ∀ ℘ : Ideal (mv_poly_ring_valuation_transcendence_main n), ℘.IsPrime → ∃ f ∉ ℘, many_small_vanishing_exists 𝒟 g n₀ n A η ℘ f

def padic_norm_height_bounds (𝒟 : Set ℕ) : Prop := ∀ g n : ℕ, 2 ≤ g → ∀ ℘ : Ideal (mv_poly_ring_valuation_transcendence_main n), ℘.IsPrime →
  ∃ f ∉ ℘, ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ bounded_bad_places_count 𝒟 g n N A ℘ f

def field_ideal_alternative : Prop := ∀ g n : ℕ, ∀ ℘ : Ideal (mv_poly_ring_valuation_transcendence_main n), ∀ [℘.IsPrime],
  (∃ f ∉ ℘, ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K] (G : F[X][X]) (t y : K),
    transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank F K = g → entropy_axioms_full G t y → bounded_bivariate_polynomial G n → ¬ weak_nullstellensatz_condition ℘ f (coeff_pair_eval n G)) ∨
  ∃ (K : Type) (_ : Field K) (_ : Algebra (residue_field_valuation_transcendence_main ℘) K) (t y : K), transcendental_extension_with_trivial_residues_heights_valuations_kahler (residue_field_valuation_transcendence_main ℘) K ∧
    valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank (residue_field_valuation_transcendence_main ℘) K = g ∧ entropy_axioms_full (generic_polynomial ℘) t y

def uniform_local_density_with_field (𝒟 : Set ℕ) : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n₀ : ℕ, ∀ (n : ℕ) (A η : ℝ), 0 < η →
  ∀ ℘ : Ideal (mv_poly_ring_valuation_transcendence_main n), ∀ [℘.IsPrime], ∀ (K : Type) [Field K] [Algebra (residue_field_valuation_transcendence_main ℘) K] (t y : K),
    transcendental_extension_with_trivial_residues_heights_valuations_kahler (residue_field_valuation_transcendence_main ℘) K → valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank (residue_field_valuation_transcendence_main ℘) K = g → entropy_axioms_full (generic_polynomial ℘) t y →
      ∃ f ∉ ℘, many_small_vanishing_exists 𝒟 g n₀ n A η ℘ f

def uniform_local_bound_with_field (𝒟 : Set ℕ) : Prop := ∀ g n : ℕ, 2 ≤ g → ∀ ℘ : Ideal (mv_poly_ring_valuation_transcendence_main n), ∀ [℘.IsPrime],
  ∀ (K : Type) [Field K] [Algebra (residue_field_valuation_transcendence_main ℘) K] (t y : K),
    transcendental_extension_with_trivial_residues_heights_valuations_kahler (residue_field_valuation_transcendence_main ℘) K → valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank (residue_field_valuation_transcendence_main ℘) K = g → entropy_axioms_full (generic_polynomial ℘) t y →
      ∃ f ∉ ℘, ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ bounded_bad_places_count 𝒟 g n N A ℘ f

def field_dichotomy_implies_density : Prop := ∀ 𝒟 : Set ℕ, field_ideal_alternative → uniform_local_density_with_field 𝒟 → uniform_local_density_property 𝒟

def field_dichotomy_implies_bound : Prop := ∀ 𝒟 : Set ℕ, field_ideal_alternative → uniform_local_bound_with_field 𝒟 → padic_norm_height_bounds 𝒟

end bounded_height_framework.valuation_transcendence_main
