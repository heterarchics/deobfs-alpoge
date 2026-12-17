module

public import Proofs.sieve_cone_construction
public import Proofs.p_adic_cone_construction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def slice (D : ℕ) (Θ : ℝ) (a : ℕ → ℝ → ℝ≥0) (α : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  min 1 (Real.toNNReal ((D : ℝ) * a j μ / Θ - α))

open Classical in
def count_active_slices (s : ℕ → ℝ → ℝ≥0) (h η : ℝ) (m : ℕ) : ℤ → ℕ := fun k' =>
  ((Finset.range m).filter fun j =>
    ∀ μ : ℝ, h * Real.exp (k' * η) < μ → μ ≤ h * Real.exp ((k' + 1) * η) → s j μ = 1).card

def integrated_slice_sum (s : ℕ → ℝ → ℝ≥0) (h β₀ : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, ∫ μ in Set.Ioc h (h * Real.exp β₀), (s j μ : ℝ) / h

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
