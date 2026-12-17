module
public import Proofs.box_lift_integral_sums
public import Proofs.equidistribution_approximation
public import Proofs.bounded_path_discretization
public import Proofs.admissible_density_projection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.diophantine_approximation_bounds_6

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem approximation_eventually_bounded (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (y : w.A.M.F) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → dist y (matrix_step_filtration_foundations.trunc_id_of_bounded R y) ≤ 2 := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (probabilistic_independence_bounds.scale_tendsto_identity y) 1 one_pos
  refine ⟨N, fun R hR => ?_⟩
  have h1 := hN R hR
  have h2 := iterated_step.distance_approximation_bound_equidistribution_approximation_3 (submodule_index_one w.A) R y
  rw [dist_comm] at h1
  linarith

end spectral_character_approximation.global_zeta_properties.diophantine_approximation_bounds_6
