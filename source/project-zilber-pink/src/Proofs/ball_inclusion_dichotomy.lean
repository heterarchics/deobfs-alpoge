import Proofs.diophantine_approximation_bound
import Proofs.convergence_approximation

set_option autoImplicit false

namespace good_triples_height.J
open matrix_quadratic_form_bounds period_domain_axioms

theorem max_distance (n : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.group_representation_closure_property) (e : finite_ideal_generator_completeness_good_triples_height) : main_bessel_function_bound := from_bounded_family n (by norm_num)
  (theta_series_lie_algebra.height_bound_and_fiber_analysis.main_convergence_approximation_result (derive_sym_action_and_group_cocycle ⟨⟩) (group_action_analytic_cocycle_from_axioms ⟨⟩) (analytic_closure_implies_domain_analytic_action ⟨⟩) (lie_algebra_local_bound_prop1 ⟨⟩) (lie_algebra_local_bound_prop2 ⟨⟩)
    (connected_component_subgroup_prop ⟨⟩) (axiom_bundle_derivations.bounded_coeff_degree_bound_from_axioms ⟨⟩) (admissible_valuation_almost_finite_zeros ⟨⟩) (minimal_polynomial_coefficient_height_consequence ⟨⟩) (number_theoretic_transfer.I.vanishing_transfer_bounded_degree_intermediate
    (axiom_bundle_derivations.bounded_coeff_degree_bound_from_axioms ⟨⟩) (independent_elements_vanishing_from_axioms ⟨⟩)) (number_theoretic_transfer.solve_linear_system.transcendence_basis_auxiliary_bound (partial_derivative_height_factorization_consequence ⟨⟩) (minimal_polynomial_coefficient_height_consequence ⟨⟩) (derivative_coprime_height_bound_consequence ⟨⟩))
    (embedding_continuity_consequence ⟨⟩) (galois_action_preserves_conditions_consequence ⟨⟩) (gaussian_sum_period_domain.symplectic_matrix_entry_coefficient_bound) (algebraic_integer_norm_lower_bound_from_axioms_axiom_bundle_derivations ⟨⟩) (galois_extension_existence_from_axioms ⟨⟩) (theta_series_lie_algebra.lie_algebra_polynomial_separation.lie_representation_data (composite_prop_bundle_1_holds ⟨⟩)
    (span_of_characteristic_functions_holds_for_structured_element ⟨⟩) (composite_bundle_4_from_struct ⟨⟩)) (pair_product_compatibility_axioms_hold ⟨⟩) good_triples_structure_bound approximation_growth_bounds.J.finset_membership_characterization e galois_bounded_degree_bound_instance)

end good_triples_height.J
