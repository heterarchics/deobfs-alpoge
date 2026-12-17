module
public import Proofs.polynomial_reduction_system

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations

theorem main_result_placeholder_gaussian_theta_transformations_3 (h_hom_props : mv_poly_eval_ring_hom_properties) (bounded_integer_matrix_span : coefficient_extraction_gaussian_theta_transformations)
    (hsep : noetherian_minimal_prime_property) (house_zero_eq_zero_house_function_and_theta_polynomials : minimal_prime_avoids_constants_gaussian_theta_transformations_3)
    (h_generic : algebraic_independence_decomposition_gaussian_theta_transformations_3) (hdom : integral_element_denominator_clearing)
    (h_degree_cond : implication_chain_one_gaussian_theta_transformations) (h_linear_map_3 : multivariate_division_by_delta_property)
    (h_division_by_monic : univariate_division_by_monic_property) (h_t_mem_invariant : implication_chain_two_gaussian_theta_transformations)
    (h_analytic_at_6 : implication_chain_three_gaussian_theta_transformations_3) (h_entropy_bound : implication_chain_four_gaussian_theta_transformations)
    (hcomplete : implication_chain_five_gaussian_theta_transformations) : existence_property_gaussian_theta_transformations :=
  hcomplete h_hom_props bounded_integer_matrix_span
    (h_entropy_bound h_hom_props bounded_integer_matrix_span (h_analytic_at_6 hsep house_zero_eq_zero_house_function_and_theta_polynomials (h_degree_cond h_generic hdom) (h_t_mem_invariant h_linear_map_3 h_division_by_monic)))

end bounded_height_framework.gaussian_theta_transformations
