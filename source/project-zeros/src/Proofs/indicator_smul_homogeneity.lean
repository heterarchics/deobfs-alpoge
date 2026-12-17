module

public import Proofs.shear_matrix_equidistribution

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.indicator_smul_homogeneity

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ]

theorem smul_linear_box_functional_squared_bounds (c : ℝ≥0) (y : approximation_data_field_sieve_construction w Γ) : y_common_value (y.smul c) = c * y_common_value y := by
  unfold y_common_value
  split_ifs with h
  · exact normed_smul_metric_space.norm_smul_nnreal c (y.Y h.choose)
  · simp

end spectral_character_approximation.sieve_construction_estimates.indicator_smul_homogeneity
