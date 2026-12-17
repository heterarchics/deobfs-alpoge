import Proofs.witt_vector_filtration_12
import Proofs.normalized_log_sup
import Proofs.binary_expansion_growth
import Proofs.jacobian_criterion_bundle
import Proofs.hahn_series_valuation
import Proofs.finite_place_log_norm
import Proofs.poly_degree_height_bounds
import Proofs.jacobian_criterion_main
import Proofs.valuation_order_ramification
import Proofs.field_jacobian_criterion
import Proofs.dual_number_embeddings
import Proofs.g_prime_lower_bounds
import Proofs.poly_coeff_height_bounds
import Proofs.lattice_polynomial_jacobian

namespace bounded_height_framework.witt_vector_valuation_filtration
open bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.diophantine_approximation_bounds bounded_height_framework.diophantine_approximation_bounds.entropy_method_data bounded_height_framework.algebraic_number_theory_minkowski
  bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open bounded_height_framework.field_jacobian_criterion_main

structure birational_geometry_bundle_main_estimates_and_descent : Prop where
  lift_poly_with_tau_coefficients : witt_polynomial_evaluation
  algebra : weight_filtration_arithmetic_bounds
  wide : implication_growth_bound
  g_interpolation_def : implication_number_field_reduction_bound
  input : implication_multi_family_bound
  chain : implication_height_bound_final
  finite_field_main_approximation : main_theorem_chain_one_witt_vector_valuation_filtration_3_2
  mvpolynomial_variable_map : matrix_proportionality
  linear : witt_truncation_weight
  inverse : implicit_function_invertibility
  clamped_quantized_step : polynomial_vanishing_criterion_witt_vector_valuation_filtration_3_3
  lift_poly_to_extended_vars : main_theorem_chain_three_ax_hth
  normal : main_theorem_implication_chain_witt_vector_valuation_filtration_3
  pair_adjoin_ratios : main_theorem_chain_five
  pair_generator : triangular_system_coefficient_bound
  main_contradiction_circuit_complexity_encoding : multidegree_valuation
  piecewise_reflection_function : main_theorem_implication_chain_1_witt_vector_valuation_filtration_3
  plain : auxiliary_implication_witt_vector_valuation_filtration_3
  kinds : place_log_height_bounds
  matrix_reduction_implication_2 : matrix_reduction_implication
  decomposition : irreducible_decomposition
  build_chain_data : product_formula_x
  small : witt_vector_degree_monotone
  step : height_degree_bounds
  reduce_to_single_pivot : iterated_growth_contradiction

theorem satisfies_property_2 (s : birational_geometry_bundle_main_estimates_and_descent) : small_solution_existence_witt_vector_valuation_filtration_3 := by
  have leaf : ∀ {P}, induction_scheme_wrapper_number_field_approximation_and_witt_vectors P → P (step_three 0 1) := fun h => h 0 _ _ (relation_between_iterates_number_field_approximation_and_witt_vectors (i := 0) growth_hierarchy_axioms_hold)
  have clear := graded_valuation_witt_vectors.ramification_from_main_approximation field_membership_all_conditions
  have span := auxiliary_decomposition_data_height_bound_specialization.witt_structural_valuation_property
  have den := hilbert_bound_definitions.alias_of_height_norm bounded_approximation_secondary_result
  have lin := s.linear s.mvpolynomial_variable_map
  exact s.small degree_function_properties_hold growth_hierarchy_axioms_hold span (s.finite_field_main_approximation arithmetic_height_sum_bound wit_coefficient_interpolation_holds_number_field_approximation_and_witt_vectors_2)
    (s.piecewise_reflection_function span lin (s.lift_poly_to_extended_vars span lin s.clamped_quantized_step) (s.normal span s.mvpolynomial_variable_map lin s.inverse)
      (s.pair_adjoin_ratios span s.mvpolynomial_variable_map lin) s.pair_generator _ (s.main_contradiction_circuit_complexity_encoding span growth_hierarchy_axioms_hold fun a =>
        main_hypotheses_bundle_inhabited clear weighted_degree_support.elim a _ _ (relation_between_iterates_number_field_approximation_and_witt_vectors (i := 0) growth_hierarchy_axioms_hold)))
    (s.plain bounded_poly_closure_properties_holds)
    (s.build_chain_data growth_hierarchy_axioms_hold bounded_poly_closure_properties_holds den (leaf hypothesis_bundle_number_field_approximation_and_witt_vectors.main_result_instance_number_field_approximation_and_witt_vectors_2) One.hermite_bound_proved
      (s.kinds (hypothesis_chain_1_holds main_result_approximation_property) (infinite_place_implication_holds bounded_approximation_secondary_result))
          (s.matrix_reduction_implication_2 den) s.decomposition)
    (s.chain degree_function_properties_hold growth_hierarchy_axioms_hold den bounded_poly_closure_properties_holds (leaf conjunction_of_three_properties_field_jacobian_criterion_main.2.2)
        (leaf hypothesis_bundle_number_field_approximation_and_witt_vectors.schanuel_implies_main)
      (leaf hypothesis_bundle_number_field_approximation_and_witt_vectors.main_result_instance_number_field_approximation_and_witt_vectors_2) (s.input span clear)
      (s.g_interpolation_def degree_function_properties_hold growth_hierarchy_axioms_hold (approximation_implies_inverse_element_holds main_result_approximation_property)
          (leaf hypothesis_bundle_number_field_approximation_and_witt_vectors.main_result_14)
        (s.wide degree_function_properties_hold growth_hierarchy_axioms_hold (leaf (witt_vector_inductive_framework_to_main_bound inductive_framework_parametric_implication)))
        (s.algebra field_membership_all_conditions span (s.lift_poly_with_tau_coefficients span))))

theorem satisfies_property (s : birational_geometry_bundle_main_estimates_and_descent) : tower_degree_bound_witt_vector_valuation_filtration_3_2 :=
  have fibre := auxiliary_vanishing_and_main_results.growth_hierarchy_bundle_construction growth_hierarchy_axioms_hold
  s.reduce_to_single_pivot degree_function_properties_hold growth_hierarchy_axioms_hold (main_result_short_implication dual_extension_main_theorem.step_indicator_diff_orthogonal_pair_lattice_steps)
    (fun d => height_bound_from_framework_field_jacobian_criterion_main_3 d _ _ (relation_between_iterates_number_field_approximation_and_witt_vectors (i := 2) growth_hierarchy_axioms_hold) (successor_preserves_property fibre d fibre.root 1)
      (double_successor_property fibre d 0))
    height_bound_power_basis_field_jacobian_criterion_main_3 (s.step degree_function_properties_hold growth_hierarchy_axioms_hold main_result_30
      (fun d => main_result_hensel_to_dichotomy power_series_lifting_with_constraints_wrapper d _ _ (relation_between_iterates_number_field_approximation_and_witt_vectors (i := 2) growth_hierarchy_axioms_hold)
          (successor_preserves_property fibre d fibre.height 1)
        (double_successor_property fibre d 0))
      lattice_polynomial_extension_field_jacobian_criterion_main_3 height_bound_power_basis_field_jacobian_criterion_main_3
      (property_of_field_jacobian_criterion_main ⟨main_implication_chain_one_field_jacobian_criterion_main, main_implication_chain_two_field_jacobian_criterion_main, main_implication_conclusion_field_jacobian_criterion_main, main_theorem_12, place_extension_degree_formula_field_jacobian_criterion_main_3,
          finite_place_ideal_norm_bound_ref, product_formula_instance,
        cone_module_product_expansion.main_implication_chain_five_valuation_main_implication_chain, cone_module_product_expansion.main_implication_chain_six_valuation_main_implication_chain, alias_field_jacobian_criterion_main⟩) (satisfies_property_2 s))

end bounded_height_framework.witt_vector_valuation_filtration
