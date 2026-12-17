module

public import Proofs.product_equivariance_map
public import Proofs.inner_product_shift_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.product_transform_stability
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation

variable {w : main_construction_data_additive_combinatorics_sieve}

theorem noise_stability_under_shift {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (y : approximation_data_field_sieve_construction w Δ) (C : product_finite_type → Γ) (Z : product_finite_type → Δ)
    (h_param_14 : uniform_random_variable (shifted_pair C Z)) (ρ : ℝ≥0) :
    preserves_truncation Z (y.Y Z ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C) = y.Y Z := by
  obtain ⟨hC, one_point_weighted_sum_probabilistic_independence_bounds, h_prob_indep_bound⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_param_14
  exact jacobian_chart_compatibility_lifting.shift_invariance_bounds.bracket_projection_recovers_original w.A one_point_weighted_sum_probabilistic_independence_bounds.1 hC.1 h_prob_indep_bound.symm (y.mean Z one_point_weighted_sum_probabilistic_independence_bounds) (y.fix Z one_point_weighted_sum_probabilistic_independence_bounds) ρ

end spectral_character_approximation.product_transform_stability
