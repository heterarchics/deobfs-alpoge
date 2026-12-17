module

public import Proofs.binomial_cone_transform

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.scaled_construction_property_preservation

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

theorem fiberwise_independent {𝔅 Γ : Type} [Fintype 𝔅] [DecidableEq 𝔅] [Fintype Γ] [Nonempty Γ] {Z : product_finite_type → 𝔅 → Γ}
    (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (β : 𝔅) : uniform_random_variable fun ω => Z ω β :=
  ((indep_pi_iff (E := fun α ω => Z ω α)).1 one_point_weighted_sum_probabilistic_independence_bounds).1 β

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.scaled_construction_property_preservation

