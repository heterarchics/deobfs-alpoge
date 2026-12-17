module
public import Proofs.sieve_equidistribution_estimate

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.cone_approximation_and_weight_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

theorem dist_scalar_mult_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} (P : Nat.Primes) (c : ℝ≥0) (x y : (w.core P).W'.M.F) :
    dist (c • x) (c • y) ≤ c * dist x y := by
  exact (entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal c x y).le

end spectral_character_approximation.main_sieve_estimate.cone_approximation_and_weight_bounds
