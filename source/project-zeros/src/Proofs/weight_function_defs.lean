module

public import Proofs.binomial_cone_transform

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

def weight_function_linear (r : ℕ) (b c : ℕ → ℝ → ℝ≥0) : mono_data r := fun i j μ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * b j μ + c j μ

def weight_function_adjusted (r : ℕ) (a : ℝ) (b c : ℕ → ℝ → ℝ≥0) : mono_data r :=
  fun i j μ => c j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * density_x r i).toNNReal * b j μ

def one_point_to_int {p : ℕ} : OnePoint (ZMod p) → ℤ := fun v => OnePoint.elim v 0 fun k => ((k.val : ℕ) : ℤ)

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
