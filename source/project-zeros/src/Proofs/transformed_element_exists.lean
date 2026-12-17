module
public import Proofs.measure_transform_bounds

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace spectral_character_approximation.coprime_polynomial_existence
open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)}

theorem exists_transformed_element_with_properties (f g : (ZMod p)[X]) (hfg : IsCoprime f g) (hδ : 1 ≤ max_nat_degree f g) {ξ : linear_recurrence_and_polynomial_bounds p M}
    (hξ : ξ.martingale_integrable) :
    ∃ η : linear_recurrence_and_polynomial_bounds p M, η.martingale_integrable ∧ (∀ s, η.support_pair s = ξ.support_pair (lifted_one_point_eval f g s)) ∧ η.sup_value ≤ max_nat_degree f g * ξ.sup_value ∧
      (∀ (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (z : M.F),
        (lifted_resultant_count f g s : ℝ) * martingale_type_via_monotone_linear_growth.lipschitz_extension (lifted_one_point_eval f g s) z ξ ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension s ((lifted_resultant_count f g s : ℝ≥0) • z) η) ∧
      (∀ u : M.F, inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) η = inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) ξ) ∧ norm_from_origin η = norm_from_origin ξ :=
  ⟨shift_action_on_module f g hfg hδ ξ, property_preserved_under_transform_coprime_polynomial_existence f g hfg hδ hξ, endpoint_commutes_with_transform f g hfg hδ ξ, bound_under_transform f g hfg hδ hξ,
    norm_inequality_with_scaled_point f g hfg hδ hξ, inner_product_invariant_under_shift_action f g hfg hδ ξ, norm_invariant_under_shift_action f g hfg hδ ξ⟩

end spectral_character_approximation.coprime_polynomial_existence
