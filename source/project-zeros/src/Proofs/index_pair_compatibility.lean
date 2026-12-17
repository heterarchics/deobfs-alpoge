module

public import Proofs.diophantine_approximation_stability
public import Proofs.galois_field_decomposition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_extension_fiber_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def diophantine_approximation_triple (E : main_structure_spectral_character_approximation L) (m r₁ r₂ : ℕ) (F F' : ℕ → quotient_valid_sections L) : Prop :=
  1 ≤ m ∧ (m : ℝ) ≤ E.Z ∧ m ≤ E.sc.n ∧ ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 ∧ E.bounded_increment_path m r₁ F ∧ E.bounded_increment_path m r₂ F' ∧
    E.distinct_indexed_pairs (F r₁) (F' r₂)

def valuation_transfer_main (E : main_structure_spectral_character_approximation L) (m r₁ r₂ : ℕ) {ι : Type} (t : ι → ℕ × ℕ) (q : ι → ℕ) : Prop :=
  (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) ∧ (∀ z, E.good_norm_condition m (r₁ + r₂) (q z)) ∧ ∀ z, is_admissible_packing E.w E.sc m (q z)

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_extension_fiber_decomposition

end
