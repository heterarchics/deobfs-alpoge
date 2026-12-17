module
public import Proofs.sieve_weighted_measure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

def Parameters.exponential_eta (g : Parameters) (L : ℕ) : ℝ := Real.exp (L * g.η)

def Parameters.beta_times_exponential (g : Parameters) (L : ℕ) : ℝ := g.β * g.exponential_eta L

end additive_combinatorics_sieve
