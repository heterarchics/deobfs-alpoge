module
public import Proofs.bounded_real_part_conjecture
public import Proofs.shifted_box_lattice_injectivity

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

def implication_to_gaussian_theta_transformations_2 : Prop := main_height_bound_theorem_gaussian_theta_transformations_2 → nonvanishing_gradient_proposition_gaussian_theta_transformations_2

def implication_to_gaussian_theta_transformations_3 : Prop := main_height_bound_theorem_gaussian_theta_transformations_2 → eventually_nonneg_height_with_primitive_root

def conditional_main_implication_gaussian_theta_transformations_3 : Prop :=
  nondegenerate_implies_constant →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → injectivity_property_holds g M hM) →
    extended_ideal_properties → aeval_nonzero_ae_for_nonideal_poly → jacobian_nonvanishing → exterior_power_kahler_determinant → constant_wronskian

theorem main_theorem_with_many_hypotheses_gaussian_theta_transformations (theta_nonvanishing : nonvanishing_of_period_matrix_gaussian_theta_transformations_2) (h₃ : lattice_implies_arithmetic_nonvanishing_gaussian_theta_transformations_3)
    (h₄ : nonvanishing_implies_bounded_ratios) (h₆ : nonvanishing_and_expansion_imply_representability) (h₇ : main_implication_chain_gaussian_theta_transformations_3)
    (h₈ : ∀ g, @implies_gaussian_theta_transformations_2 g) (h₉ : ∀ g, @implies_height_upper_bound g) (hAn : extended_ideal_properties)
    (h_zero_monomial : zero_set_of_analytic_nonzero_fn_is_null) (theta_deriv_indep : jacobian_nonvanishing) (poly_span_vanishing : polynomial_span_of_ideal_vanishing)
    (h_ae_linear : algebraic_dependence_from_ae_linear_relation_gaussian_theta_transformations_2) (h_local_analytic_frac : local_analytic_function_is_fraction_in_adjoin_gaussian_theta_transformations_2) (h_density_property : constant_wronskian)
    (h_imp_zero_set : ax_lindemann_weierstrass_imp_zero_set_and_aeval) (h_aeval_spanning : ax_lindemann_weierstrass_imp_aeval_and_spanning) (h_main_chain_theta : main_chain_to_gaussian_theta_transformations)
    (h_chain_to_local_adjoin : chain_to_local_and_global_adjoin) (h_extra_57 : chain_to_gaussian_theta_transformations_2)
    (gaussian_theta_chain : chain_to_gaussian_theta_transformations_3) (theta_span_submodule_2 : partition_of_unity_implies_differential_form_expansion_gaussian_theta_transformations_2)
    (h_integrality_bounds : main_height_bound_theorem_gaussian_theta_transformations_2) (h_gaussian_theta_impl : implication_to_gaussian_theta_transformations_3)
    (h_theta_transform : implication_to_gaussian_theta_transformations_2) (h₁₁ : ∀ g, @bounded_and_nonneg_implies_finite_support g) (hH : bounded_real_part_sufficient_gaussian_theta_transformations_2) :
    bounded_real_part_conjecture :=
  bounded_real_part_full_derivation theta_nonvanishing h₃ h₄ h₆ h₇ h₈ h₉ hAn h_zero_monomial theta_deriv_indep poly_span_vanishing h_ae_linear h_local_analytic_frac h_density_property h_imp_zero_set
    h_aeval_spanning h_main_chain_theta h_chain_to_local_adjoin h_extra_57 gaussian_theta_chain theta_span_submodule_2 (h_gaussian_theta_impl h_integrality_bounds) h₁₁ (h_theta_transform h_integrality_bounds) hH

end bounded_height_framework_2.gaussian_theta_transformations
