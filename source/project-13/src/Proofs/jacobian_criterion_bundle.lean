import Proofs.inductive_parametric
import Proofs.etale_point_height_bound
import Proofs.polynomial_weight_bounds
import Proofs.witt_vector_specialization
import Proofs.teichmuller_lift_bound
import Proofs.witt_vector_coefficient_bounds
import Proofs.iterate_bound_witt_poly
import Proofs.witt_vector_descent
import Proofs.poly_coefficient_norm
import Proofs.witt_vector_lifting_approx
import Proofs.witt_vector_transfer_bounds
import Proofs.polynomial_coeff_height
import Proofs.polynomial_height_bounds_3
import Proofs.witt_vector_polynomial_decomp
import Proofs.witt_vector_frobenius_9
import Proofs.weight_filtration_witt
import Proofs.growth_function_bounds
import Proofs.monomial_eval_witt_approx
import Proofs.weight_set_properties
import Proofs.poly_coeff_sum_bounds
import Proofs.field_membership_conditions
import Proofs.subst_eval_jacobian
import Proofs.partial_derivative_degree
import Proofs.height_discriminant_bounds
import Proofs.growth_hierarchy_bundle
import Proofs.hensel_lift_power_series
import Proofs.factorial_coefficient_height
import Proofs.unit_poly_coeff_bounds
import Proofs.poly_derivative_roots
import Proofs.hasse_derivative_bounds
import Proofs.hasse_derivative_subresultant
import Proofs.polynomial_derivative_truncation
import Proofs.monic_pseudo_remainder_roots
import Proofs.valuation_field_extension
import Proofs.poly_eval_variable_split
import Proofs.hensel_lift_witt_vectors
import Proofs.frame_evaluation_height_bound
import Proofs.frobenius_witt_properties
import Proofs.mixed_embedding_approx
import Proofs.approximation_constant_bounds
import Proofs.ideal_transfer_approximation

namespace bounded_height_framework.field_jacobian_criterion_main
open bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.diophantine_approximation_bounds bounded_height_framework.diophantine_approximation_bounds.entropy_method_data bounded_height_framework.algebraic_number_theory_minkowski
  bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller

structure one_structure_bundle : Prop where
  choice : theorem_chain_one_field_jacobian_criterion_main
  model : inductive_step_G_to_Gprime
  gate : inductive_step_full_chain
  normalized_weyl_element : tower_exponential_bounds

structure congruence_bundle : Prop where
  congruence : main_implication_chain_1_field_jacobian_criterion_main
  curve_decomposition_on_zero_set : vandermonde_dual_numbers
  main_bound_valuation : polynomial_evaluation_bounds
  minor : linear_independence_embeddings
  power_one_option : place_restriction_ramification
  valuation_order_ram : ramification_log_bound
  indicator_divisor : sum_log_min_bound
  row : main_implication_chain_5_field_jacobian_criterion_main
  power_param : main_implication_chain_6_field_jacobian_criterion_main
  symbols : aeval_scalar_compat

structure tangent_height_bundle : Prop where
  tangent : matrix_existence_from_condition
  restrict_analytic_to_real_segment : hensel_lift_divisibility
  next : main_implication_short
  zero : poly_degree_height_bounds
  relation : power_series_coeff_one
  jacobian_like_matrix : lattice_polynomial_extension_field_jacobian_criterion_main_2
  height : height_bound_power_basis_field_jacobian_criterion_main_2
  mono : submatrix_approximation_monotone
  step : height_degree_bounds
  reduce_to_single_pivot : iterated_growth_contradiction
  main_bound_valuation : bound_growth_estimate

theorem property_a_7 (s : cover_data_structure) (a : ℕ) :
    lift_chain_structure (step_three a 7) (prop_height_bound_statement a) := by
  have up : ∀ i j, i < j → field_lifting_and_implicit_function a (step_three a i) (step_three a j) := fun _ _ h => relation_between_iterates_number_field_approximation_and_witt_vectors growth_hierarchy_axioms_hold h
  have clear := graded_valuation_witt_vectors.ramification_from_main_approximation field_membership_all_conditions
  have root := main_result_step_teichmuller_lift a _ _ (up 0 1 (by norm_num))
  exact main_covering_result s inductive_framework_parametric_implication degree_function_properties_hold (approximation_implies_inverse_element_holds main_result_approximation_property)
    (hilbert_bound_definitions.alias_of_height_norm bounded_approximation_secondary_result) equal_sums_powers_main.ideal_transfer_proposition_parametrized_height_bounds_3_3
        height_bound_assembly.height_bound_proved growth_hierarchy_axioms_hold
    iterate_bound_on_shifted_value_main hypothesis_bundle_number_field_approximation_and_witt_vectors.main_result_instance_number_field_approximation_and_witt_vectors_2 hypothesis_bundle_number_field_approximation_and_witt_vectors.main_result_14
        hypothesis_bundle_number_field_approximation_and_witt_vectors.witt_vector_transfer_auxiliary_polynomial_vanishing
    hypothesis_bundle_number_field_approximation_and_witt_vectors.schanuel_implies_main hypothesis_bundle_number_field_approximation_and_witt_vectors.witt_vector_evaluation_consequence hypothesis_bundle_number_field_approximation_and_witt_vectors.main_result_number_field_approximation_and_witt_vectors_2
        hypothesis_bundle_number_field_approximation_and_witt_vectors.main_theorem_instance_number_field_approximation_and_witt_vectors_2
    witt_vector_rational_construction_vanishing
    (graph_property_transfer_second_to_third_number_field_approximation_and_witt_vectors_2 a _ _ (up 2 5 (by norm_num))
        (graph_property_transfer_first_to_second_number_field_approximation_and_witt_vectors_4 a _ _ (up 1 2 (by norm_num)) root))
    (main_result_from_witt_vector_properties (witt_vector_bounded_degree_from_separation_and_transfer witt_vector_field_separation_number_field_approximation_and_witt_vectors_3 witt_vector_vanishing_transfer_number_field_approximation_and_witt_vectors_3) a _ _
        (up 3 6 (by norm_num))
      (witt_vector_polynomial_decomposition_number_field_approximation_and_witt_vectors_3 a _ _ (up 1 3 (by norm_num)) root)
      (main_result_29 a _ _ (up 2 3 (by norm_num))
          (witt_vector_polynomial_decomposition_number_field_approximation_and_witt_vectors_3 a _ _ (up 1 2 (by norm_num)) root))
      (derivation_implies_main_number_field_approximation_and_witt_vectors_2 clear a _ _ (up 1 3 (by norm_num))
        (hypothesis_bundle_number_field_approximation_and_witt_vectors.auxiliary_polynomial_vanishing_implies_perturbation_approximation a _ _ (up 0 1 (by norm_num))))
      (main_hypotheses_bundle_inhabited clear weighted_degree_support.elim a _ _ (up 0 3 (by norm_num))))

theorem property_a_8 (f : cover_data_structure) (s : one_structure_bundle) (a : ℕ) : degree_bounded_height_statement a (step_three a 8) :=
  s.gate degree_function_properties_hold growth_hierarchy_axioms_hold (s.choice (hypothesis_chain_1_holds main_result_approximation_property)
      (infinite_place_implication_holds bounded_approximation_secondary_result))
    (One.dependency_chain_holds auxiliary_decomposition_data_height_bound_specialization.witt_structural_valuation_property One.coefficient_expansion_of_next_lead_hensel_lift_main_2_3 good_polynomial_existence jacobian_solvability_from_partial
        main_elimination_theorem_number_field_approximation_and_witt_vectors_2) a _ _
    (relation_between_iterates_number_field_approximation_and_witt_vectors (i := 7) growth_hierarchy_axioms_hold)
    (s.model bounded_poly_closure_properties_holds growth_hierarchy_axioms_hold a _ _ (relation_between_iterates_number_field_approximation_and_witt_vectors (i := 4) growth_hierarchy_axioms_hold)
      (namespace_auxiliary_vanishing_and_main_results (auxiliary_vanishing_and_main_results.growth_hierarchy_bundle_construction growth_hierarchy_axioms_hold) a height_bound_framework_2.recursive_height_bound_chain.extension_field_existence
          integral_over_ideal.specialization_preservation_property
        integral_over_ideal.valuation_transfer_property_main _ fun _ => le_rfl))
    (property_a_7 f a _ fun _ => le_rfl)

open One entropy_method_data.schanuel_height_assembly in
theorem property_of_field_jacobian_criterion_main (s : congruence_bundle) : schanuel_height_assembly :=
  have split := main_implication_chain_hensel_lift hensel_lift_power_series_exists charpoly_algebraic_action_product
  have roots := main_theorem_assembly_nonarchimedean_height_main hasse_deriv_sum_identity_nonarchimedean_height_main_3 monic_root_nonzero_constant_nonarchimedean_height_main_2 taylor_instance namespace_exists_schanuel_height_assembly factorial_valuation_monotone_holds
      nonarchimedean_valuation_root_property opaque_valuation_linear_combination_result
    main_theorem_hypotheses_set_a_nonarchimedean_height_main root_set_package main_theorem_hypotheses_set_c_instance charpoly_algebraic_action_product split provides_coefficient_bound_property_instance
  have curve_decomposition_on_zero_set := s.curve_decomposition_on_zero_set main_height_bound_with_integrality split
  have main_bound_valuation := s.main_bound_valuation main_height_bound_with_integrality curve_decomposition_on_zero_set roots.1 roots.2
      (s.congruence charpoly_algebraic_action_product split provides_coefficient_bound_property_instance)
  s.symbols main_height_bound_with_integrality (s.power_param main_bound_valuation (s.minor curve_decomposition_on_zero_set) s.power_one_option s.indicator_divisor
      (s.row main_bound_valuation s.valuation_order_ram))

theorem height_bound_statement_field_jacobian_criterion_main.mono {r n C E C' E' : ℕ} (h : height_bound_statement_field_jacobian_criterion_main r n C E) (hC : C ≤ C') (hE : E ≤ E') :
    height_bound_statement_field_jacobian_criterion_main r n C' E' := fun k F _ _ _ _ _ hr x h₀ h₁ => by
  have low := (paired_orthogonality.error_bound_basic_properties E' k).2.2.2.1 C E hE
  have high := (paired_orthogonality.error_bound_basic_properties E' k).2.1 C C' hC
  have := h k F hr x h₀ h₁
  unfold paired_orthogonality.step_three normalized_log_discriminant_algebraic_number_theory_minkowski at low high
  linarith

theorem conjunction_of_two_properties_field_jacobian_criterion_main (f : cover_data_structure) (g : one_structure_bundle) (y : congruence_bundle) (s : tangent_height_bundle) :
    (∀ r n, height_bound_statement_field_jacobian_criterion_main r n (final_bound_Q r n) (final_bound_L r n)) ∧ height_bound_with_explicit_constants_field_jacobian_criterion_main :=
  have fibre := auxiliary_vanishing_and_main_results.growth_hierarchy_bundle_construction growth_hierarchy_axioms_hold
  have main := s.reduce_to_single_pivot degree_function_properties_hold (s.next dual_extension_main_theorem.step_indicator_diff_orthogonal_pair_lattice_steps)
    (fun d => s.zero d _ _ (relation_between_iterates_number_field_approximation_and_witt_vectors (i := 2) growth_hierarchy_axioms_hold) (successor_preserves_property fibre d fibre.root 1)
        (double_successor_property fibre d 0))
    s.height (s.step degree_function_properties_hold growth_hierarchy_axioms_hold s.tangent
      (fun d => s.relation s.restrict_analytic_to_real_segment d _ _ (relation_between_iterates_number_field_approximation_and_witt_vectors (i := 2) growth_hierarchy_axioms_hold)
          (successor_preserves_property fibre d fibre.height 1)
        (double_successor_property fibre d 0))
      s.jacobian_like_matrix s.height s.mono (property_of_field_jacobian_criterion_main y) (g.normalized_weyl_element degree_function_properties_hold growth_hierarchy_axioms_hold (property_a_8 f g)))
  ⟨main, fun r n => (main r n).mono (s.main_bound_valuation growth_hierarchy_axioms_hold r n).1 (s.main_bound_valuation growth_hierarchy_axioms_hold r n).2⟩

end bounded_height_framework.field_jacobian_criterion_main
