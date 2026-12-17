module

public import Proofs.shear_matrix_equidistribution
public import Proofs.step_function_norm_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.rat_bound_upper_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem rat_bound_le_R (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {y : w.A.M.F} {R B : ℝ} (hR : 0 ≤ R) (hy : IsRat w.d y R B) :
    norm_from_origin y ≤ R :=
  lattice_element_bounds_and_evaluations.bound_implies_norm_leq w.A.mass hR hy.range

end spectral_character_approximation.sieve_construction_estimates.rat_bound_upper_estimates
