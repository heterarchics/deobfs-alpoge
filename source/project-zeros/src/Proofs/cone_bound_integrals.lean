module
public import Proofs.binomial_cone_transform

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.cone_pairing_nonnegativity
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations spectral_character_approximation.cone_evaluation_bounds

def linear_weight_family (r : ℕ) (ω c : ℕ → ℝ → ℝ≥0) : mono_data r := fun i j => (r - (i : ℕ)) • ω j + c j

def bound (p r : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (j : ℕ) : ℝ :=
  ∫ μ in open_interval_one_to_p p, ∑ i : Fin (r + 1), ((additive_combinatorics_sieve.Cone.cone_scaled_sum N ω j μ : ℝ) * density_x r i +
    ∑ v ∈ N, ((c v j μ : ℝ) + r * (ω v j μ : ℝ) / 2)) ^ 2 ∂inverse_measure_on_Ico p

def cone_indicator_family (r : ℕ) (U : Set ℝ) (δ σ : ℝ≥0) : mono_data r :=
  fun i => additive_combinatorics_sieve.Cone.truncate_at_j 1 ((δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2)) • combined_subspace U)

end spectral_character_approximation.cone_evaluation_bounds.cone_pairing_nonnegativity
