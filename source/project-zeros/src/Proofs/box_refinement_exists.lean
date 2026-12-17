module
public import Proofs.sieve_hypothesis_bundle

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.main_variance_and_approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

theorem entropy_dual_neg {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q₂ Q select_dimension : ℕ} [NeZero Q₂] [NeZero Q] [NeZero select_dimension]
    (B' : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q) (Z : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => select_dimension)
    (hU : uniform_random_variable fun o => (B' o, Z o)) :
    ∃ A : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q₂, uniform_random_variable fun o => (A o, (B' o, Z o)) := by
  obtain ⟨E, hE, hI⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.exists_independent_rename (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q₂) hU.1
  exact ⟨E, indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hE, hU, hI⟩⟩

end spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.main_variance_and_approximation_bounds
