import Proofs.group_property_bounds
import Proofs.ext_height_inductive_bound
import Proofs.height_theta_conjunction
import Proofs.height_theta_approximation_2

set_option autoImplicit false

namespace good_triples_height.J
open matrix_quadratic_form_bounds period_domain_axioms

theorem linear_diophantine_approximation_bound_holds : theta_series_lie_algebra.linear_diophantine_approximation_bound := fun κ _ R a b => (theta_series_lie_algebra.pade_approximation_main.linear_systems_implies_symplectic_idempotent κ R a b).imp fun _ x => ⟨approximation_growth_bounds.up x.1, x.2⟩

theorem main_theorem_conjunction_fifteen_hypotheses : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.mv_polynomial_solution_with_conjugation :=
  theta_series_lie_algebra.height_bounds_and_theta_series_approximation.conditional_main_theorem_height_bounds_and_theta_series_approximation (nonzero_common_vanishing_from_structure ⟨⟩) (prop_5_2 ⟨⟩) (prop_6_2 ⟨⟩) (prop_7_2 ⟨⟩) (prop_13_axiom_bundle_derivations ⟨⟩) (analytic_closure_implies_matrix_properties ⟨⟩)
    (derive_tau_positivity_and_injectivity ⟨⟩) (derive_sym_action_and_group_cocycle ⟨⟩) (group_action_analytic_cocycle_from_axioms ⟨⟩) (analytic_closure_implies_domain_analytic_action ⟨⟩) (exists_representations_on_product_from_axioms ⟨⟩) (prop_1_nonvanishing_set_connected ⟨⟩)
    (fiber_nonempty_from_axioms ⟨⟩) (covering_map_on_nonzero_locus_from_axioms ⟨⟩) (analytic_section_extension_from_axioms ⟨⟩) (lie_algebra_local_bound_inductive_dimension_bound ⟨⟩) (prop_16_main_existence_statement ⟨⟩) (prop_14_lie_subalgebra_existence_and_scalar_extension ⟨⟩)
    (involution_fixed_point_from_axioms ⟨⟩) (prop_d_holds ⟨⟩) (lie_algebra_rational_span_property ⟨⟩) (theta_series_lie_algebra.derivation_eval_structure.rational_approximation_bound_bounded_integer_lifts_and_rational_submodules) (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.theorem_a_height_bounds_and_theta_series_approximation linear_diophantine_approximation_bound_holds) (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.theorem_b_height_bounds_and_theta_series_approximation lie_algebra_integral_approximation_main)

theorem conditional_vector_select (group_representation_closure_property_holds : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.group_representation_closure_property) : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.uniform_bound_27 ∧ theta_series_lie_algebra.height_bounds_and_theta_series_approximation.height_or_bound_dichotomy ∧ theta_series_lie_algebra.height_bounds_and_theta_series_approximation.submodule_floor_bound :=
  theta_series_lie_algebra.height_bounds_and_theta_series_approximation.main_theorem_10_hypotheses (composite_prop_bundle_1_holds ⟨⟩) (span_of_characteristic_functions_holds_for_structured_element ⟨⟩) (nonzero_common_vanishing_from_structure ⟨⟩) (prop_5_2 ⟨⟩) (prop_6_2 ⟨⟩) (prop_7_2 ⟨⟩)
    (prop_11_axiom_bundle_derivations ⟨⟩) (N.reduction_main_conjunction_holds_siegel_theta_bound_2) (group_action_analytic_cocycle_from_axioms ⟨⟩) (fiber_nonempty_from_axioms ⟨⟩) (prop_f1_implies_eventual_algebraicity ⟨⟩) (main_height_axiom_from_structure ⟨⟩)
    (theta_transformation_product_from_structure ⟨⟩) (base_implies_main_from_structure ⟨⟩) (height_properties_axiom_from_structure ⟨⟩) (prop_b6_of ⟨⟩) (prop_b7_of ⟨⟩) (prop_b8_of ⟨⟩)
    (property_holds_for_period_domain_axioms_3 ⟨⟩) (property_holds_for_period_domain_axioms_6 ⟨⟩) (property_holds_for_period_domain_axioms_7 ⟨⟩) (property_holds_for_period_domain_axioms_8 ⟨⟩) (property_holds_for_period_domain_axioms_4 ⟨⟩)
    (valuation_transfer_from_structure ⟨⟩) (schmidt_subspace_bound_from_structure ⟨⟩) (algebraic_specialization_from_structure ⟨⟩) (prop_b9_of ⟨⟩) (valuation_embedding_counting_from_axioms ⟨⟩)
    (analytic_growth_rate_existence_from_axioms ⟨⟩) (valuation_growth_ordering_from_axioms ⟨⟩) (cardinality_bound_normal_subgroup_from_axioms ⟨⟩) (cardinality_bound_union_of_parts_from_axioms ⟨⟩) (independent_elements_vanishing_from_axioms ⟨⟩) (valuation_subring_existence_from_axioms ⟨⟩)
    (algebraicity_and_valuation_bound_from_axioms ⟨⟩) (existence_of_theta_decomposition_holds_axiom_bundle_derivations ⟨⟩) (number_theoretic_transfer.finrank_bound_derivation_property_equivalence number_theoretic_transfer.G.ring_homomorphism_properties_holds) (approximation_growth_bounds.nonvanishing_or_extension_property_corollary) (approximation_growth_bounds.valuation_subring_bound_corollary) (number_theoretic_transfer.I.vanishing_transfer_bounded_degree_intermediate
    (axiom_bundle_derivations.bounded_coeff_degree_bound_from_axioms ⟨⟩) (independent_elements_vanishing_from_axioms ⟨⟩)) (number_theoretic_transfer.height_bound_thue_siegel.cyclotomic_field_property_holds) (linear_diophantine_approximation_bound_holds) (lie_algebra_integral_approximation_main) (lie_algebra_dual_basis_bound_main) (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.bounded_coefficient_integer_solution_instance) (main_theorem_conjunction_fifteen_hypotheses) (group_representation_closure_property_holds)

theorem from_bounded_family (n : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.group_representation_closure_property) {j : ℕ} (hj : j ≤ 55)
    (block_to_move_alt : ∀ g M, OpSubgroupStructure 8 g M → ∀ r R, size_bound_condition_good_triples_height g r M R → theta_series_lie_algebra.height_bounds_and_theta_series_approximation.algebraic_closure_interpolation_property g r M (approximation_growth_bounds.E j R)) :
    main_bessel_function_bound :=
  theta_series_lie_algebra.derivation_eval_structure.inductive_bound_transfer (ext_field_of_complex_span_from_structure ⟨⟩) (main_height_axiom_from_structure ⟨⟩) (height_properties_axiom_from_structure ⟨⟩) (prop_b10_of ⟨⟩) (pair_product_compatibility_axioms_hold ⟨⟩) (conditional_vector_select n).1
    (conditional_vector_select n).2.1 (conditional_vector_select n).2.2 (theta_series_lie_algebra.derivation_eval_structure.ext_bound_extended_inductive_descent (ext_field_of_complex_span_from_structure ⟨⟩) (prop_h_holds_period_domain_axioms ⟨⟩) (pair_product_compatibility_axioms_hold ⟨⟩) (composition_compatibility_from_structure ⟨⟩)
    (main_height_axiom_from_structure ⟨⟩) (prop_c1_exists_bounded_monic_defining_polynomial ⟨⟩) (universal_product_expansion_from_structure ⟨⟩) (prop_c4_hypothesis_bundle ⟨⟩)) hj lw_from_8 block_to_move_alt

end good_triples_height.J
