import Proofs.auxiliary_bound_composition
import Proofs.bounded_height_growth
import Proofs.computable_bound_rewrite
import Proofs.exp_summable_theta_period

namespace bounded_height_framework.recursive_bound_theorems.effective_height_bound_results

open bounded_height_framework.gaussian_theta_transformations matrix_quadratic_forms

def to_fin_n (M₀ : ℕ → ℕ) : ℕ → ℕ → ℕ := case_split_bound_gaussian_theta_transformations (fun g n => 4 * complexity_bound_b g (n + 1)) (fun _ => 4) M₀

def composite_growth_bound_effective_height_bound_results (S G G₁ : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  adjusted_error_constant (fun g n M d => iterated_bound_composition g M (n + 1) * d)
    (scaled_cone_bound S expr_g (aux_bound_full E.e_base_sequence G G₁ G))

theorem main_result_assembly_gaussian_theta_transformations {M₀ S G G₁ : ℕ → ℕ} (hS : bounded_integral_presentation.bounded_ideal_membership_degree G) (hG : bounded_integral_presentation.rational_solvability_integral_bound G)
    (hC : linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding.dual_differential_bound G₁) (h : cone_existence_property_gaussian_theta_transformations_2 S M₀) : height_bound_with_constants (to_fin_n M₀) (composite_growth_bound_effective_height_bound_results S G G₁) :=
  bound_with_full_hypotheses finite_type_bound_property_for_base_sequence hS hG hC h computable_bound_rewrite constant_four_computable genus2_frame_multiplicativity_gaussian_theta_transformations_2

attribute [local irreducible] Computable iterated_bound_composition complexity_bound_b in
theorem main_result_from_hypothesis_effective_height_bound_results (h : computable_cone_existence) : effective_height_bound_exists_gaussian_theta_transformations :=
  have hB : Computable E.e_base_sequence := E.weak_weight_structure.e_abbrev_prop_2_instance.2 _ _ E.pair_correlation_complexity.computability_diagonal_complexity E.weak_weight_structure.e_abbrev_prop_2_instance.1
  composition_effective_height_bound E.e_base_sequence hB finite_type_bound_property_for_base_sequence h (M₁ := fun g n => 4 * complexity_bound_b g (n + 1))
    (C₁ := fun g n M d => iterated_bound_composition g M (n + 1) * d) (M₂ := fun _ => 4) computable_four_times_shifted
    computable_quadruple_product (.const 4) computable_bound_rewrite constant_four_computable genus2_frame_multiplicativity_gaussian_theta_transformations_2

end bounded_height_framework.recursive_bound_theorems.effective_height_bound_results
