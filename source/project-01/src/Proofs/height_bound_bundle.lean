import Proofs.inductive_framework_statement
import Proofs.jacobian_criterion_height
import Proofs.wit_vector_lifting
import Proofs.witt_vector_evaluation_6
import Proofs.teichmuller_lift_bound
import Proofs.witt_vector_predicate
import Proofs.witt_poly_iterate_bound
import Proofs.specialize_monomial_house_bound
import Proofs.tower_growth_inequalities
import Proofs.witt_vector_descent
import Proofs.polynomial_coefficient_norm_3
import Proofs.witt_vector_lifting_bound
import Proofs.witt_vector_growth_bound
import Proofs.polynomial_coeff_height_bounds
import Proofs.polynomial_height_properties
import Proofs.bounded_degree_height_bounds
import Proofs.witt_vector_approximation_10
import Proofs.witt_vector_frobenius_8
import Proofs.witt_vector_adjoin_root
import Proofs.weight_filtration_witt_vectors
import Proofs.growth_function_bounds_5
import Proofs.witt_vector_monomial_evaluation
import Proofs.weight_set_properties
import Proofs.poly_coeff_sum_bounds_3
import Proofs.basis_existence_property
import Proofs.poly_coefficient_norms
import Proofs.hensel_unit_cancellation
import Proofs.hensel_lift_matrix_reduction
import Proofs.pderiv_degree_reduction
import Proofs.height_discriminant_bounds_4
import Proofs.growth_hierarchy_bundle
import Proofs.hensel_lift_root
import Proofs.integrality_height_bounds
import Proofs.unit_poly_coeff_bounds
import Proofs.product_linear_factors_companion
import Proofs.power_series_derivative_roots
import Proofs.monic_poly_hasse_derivative
import Proofs.nonarchimedean_valuation_bounds
import Proofs.hasse_deriv_valuation
import Proofs.monic_derivative_module_height
import Proofs.factorial_valuation_monotone
import Proofs.linear_taylor_comp
import Proofs.monic_derivative_roots
import Proofs.hasse_derivative_taylor_identity
import Proofs.nonarchimedean_valuation_bounds_2
import Proofs.nonarchimedean_height_root
import Proofs.valuation_field_extension
import Proofs.mv_polynomial_curry_eval
import Proofs.polynomial_eliminability
import Proofs.iterated_exp_evaluation
import Proofs.pos_log_height_bound
import Proofs.witt_valuation_filtration
import Proofs.weighted_degree_support_4
import Proofs.number_field_degree_props
import Proofs.mixed_embedding_approximation
import Proofs.approximation_constant_bounds
import Proofs.finite_place_height_bound
import Proofs.property_transfer_algebra

namespace bounded_height_framework_2.field_jacobian_criterion_main
open bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.diophantine_approximation_bounds bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller

structure one_structure : Prop where
  choice : implication_chain_1_hensel_lift_main_2
  model : theorem_chain_two_field_jacobian_criterion_main
  gate : implication_chain_3_hensel_lift_main_2
  normalized_weyl_element : tower_exponential_bounds

structure congruence_bundle : Prop where
  congruence : main_implication_chain_1_field_jacobian_criterion_main
  curve_decomposition_on_zero_set : main_implication_chain_2_field_jacobian_criterion_main
  opaque_real_bound_chain : polynomial_evaluation_bounds
  minor : main_implication_chain_4_field_jacobian_criterion_main
  option_eval_helper : place_extension_sum_identity
  valuation_order_ram : ramification_log_inequality
  indicator_divisor : sum_log_min_bound
  row : main_implication_chain_5_field_jacobian_criterion_main
  modified_energy_functional : main_implication_chain_b_hensel_lift_main_2
  symbols : aeval_scalar_compat

structure two_structure : Prop where
  tangent : field_jacobian_criterion
  restrict_analytic_to_real_segment : power_series_extension
  next : main_implication_short
  zero : poly_degree_height_bounds
  relation : power_series_coeff_one
  rho_def : auxiliary_system_construction
  height : height_bound_algebraic_evaluation
  mono : submatrix_height_monotonicity_hensel_lift_main_2_2
  step : height_degree_bounds
  reduce_to_single_pivot : linear_independence_from_norm_bound_implies_main_conjecture
  opaque_real_bound_chain : bound_growth_estimate

theorem eventually_dominated_at_ambient_scheme_height_bound (s : cover_data_structure) (a : ℕ) : lift_chain_structure (step_three a 7) (prop_height_bound_statement a) := by
  have up : ∀ i j, i < j → matrix_reduction_relation a (step_three a i) (step_three a j) := fun _ _ h => relation_between_iterates_number_field_approximation_and_witt_vectors growth_hierarchy_axioms_hold h
  have clear := graded_valuation_witt_vectors.evaluation_extension_from_iterated_exp all_naturals_are_units_holds
  have root := main_result_step_teichmuller_lift a _ _ (up 0 1 (by norm_num))
  exact main_covering_result s prop_inductive_framework_statement_field_jacobian_criterion_main_3 degree_function_properties_hold (main_theorem_4 main_result_approximation_property)
    (hilbert_bound_definitions.opaque_condition_a_conclusion bounded_approximation_secondary_result) uniform_filtration_lift_structure.property_transfer_to_algebra_parametrized_height_bounds_3 height_bound_assembly.height_bound_by_places_height_bound_assembly_3 growth_hierarchy_axioms_hold
    iterate_bound_on_shifted_value_main hypothesis_bundle_number_field_approximation_and_witt_vectors.main_result_instance_number_field_approximation_and_witt_vectors_2 hypothesis_bundle_number_field_approximation_and_witt_vectors.main_result_47 hypothesis_bundle_number_field_approximation_and_witt_vectors.witt_vector_transfer_auxiliary_polynomial_vanishing
    hypothesis_bundle_number_field_approximation_and_witt_vectors.main_theorem_instance_number_field_approximation_and_witt_vectors_3 hypothesis_bundle_number_field_approximation_and_witt_vectors.witt_vector_evaluation_consequence hypothesis_bundle_number_field_approximation_and_witt_vectors.main_result_number_field_approximation_and_witt_vectors_2 hypothesis_bundle_number_field_approximation_and_witt_vectors.opaque_base_theorem
    witt_vector_rational_construction_vanishing
    (graph_property_transfer_second_to_third_number_field_approximation_and_witt_vectors_2 a _ _ (up 2 5 (by norm_num)) (graph_property_transfer_first_to_second_number_field_approximation_and_witt_vectors_2 a _ _ (up 1 2 (by norm_num)) root))
    (main_result_from_witt_vector_properties (witt_vector_bounded_degree_from_separation_and_transfer witt_vector_field_separation_implication witt_vector_vanishing_transfer_number_field_approximation_and_witt_vectors_3) a _ _ (up 3 6 (by norm_num))
      (main_result_witt_vector_decomposition_implication a _ _ (up 1 3 (by norm_num)) root)
      (main_result_125 a _ _ (up 2 3 (by norm_num)) (main_result_witt_vector_decomposition_implication a _ _ (up 1 2 (by norm_num)) root))
      (main_result_number_field_approximation_and_witt_vectors_3 clear a _ _ (up 1 3 (by norm_num))
        (hypothesis_bundle_number_field_approximation_and_witt_vectors.auxiliary_polynomial_vanishing_implies_perturbation_approximation a _ _ (up 0 1 (by norm_num))))
      (main_hypotheses_bundle_inhabited clear weighted_degree_support.elim a _ _ (up 0 3 (by norm_num))))

theorem one_main_theorem (f : cover_data_structure) (s : one_structure) (a : ℕ) : main_statement_part_three a (step_three a 8) :=
  s.gate degree_function_properties_hold growth_hierarchy_axioms_hold (s.choice (main_module_instance_assembly main_result_approximation_property) (bounded_approximation_implies_infinite_place_height_bound_number_field_height_approximation_2 bounded_approximation_secondary_result))
    (One.implication_chain_2_result abelian_variety_data.witt_vector_ideal_instance One.coefficient_expansion_of_next_lead_hensel_lift_main_2_3 good_polynomial_existence jacobian_solvability_from_partial main_elimination_theorem_number_field_approximation_and_witt_vectors_2) a _ _
    (relation_between_iterates_number_field_approximation_and_witt_vectors (i := 7) growth_hierarchy_axioms_hold)
    (s.model bounded_poly_closure_properties_holds growth_hierarchy_axioms_hold a _ _ (relation_between_iterates_number_field_approximation_and_witt_vectors (i := 4) growth_hierarchy_axioms_hold)
      (quadruple_successor_cover_property (auxiliary_vanishing_and_main_results.growth_hierarchy_bundle_construction growth_hierarchy_axioms_hold) a height_bound_framework_2.recursive_height_bound_chain.extension_field_existence_2 integral_over_ideal.ideal_preservation_property_holds
        integral_over_ideal.valuation_transfer_property_main _ fun _ => le_rfl))
    (eventually_dominated_at_ambient_scheme_height_bound f a _ fun _ => le_rfl)

open One entropy_method_data.schanuel_height_assembly in
theorem intermediate_hypotheses_c_implies_main_theorem (s : congruence_bundle) : schanuel_height_assembly :=
  have split := main_implication_chain_hensel_lift hensel_lift_power_series_root_hensel_lift_main_2_2 companion_charpoly_factorization_instance
  have roots := main_theorem_from_grouped_hypotheses hasse_deriv_sum_identity_nonarchimedean_height_main_3 monic_root_nonzero_constant_nonarchimedean_height_main_2 taylor_instance holds_nonarchimedean_height_main factorial_valuation_monotone_holds nonarchimedean_valuation_rational_exponent derivative_valuation_shift_result
    inst_nonarchimedean_height_main main_result_176 group_four_implication_nonarchimedean_height_main_2 companion_charpoly_factorization_instance split main_theorem_coefficient_bound
  have curve_decomposition_on_zero_set := s.curve_decomposition_on_zero_set main_height_bound_with_integrality split
  have opaque_real_bound_chain := s.opaque_real_bound_chain main_height_bound_with_integrality curve_decomposition_on_zero_set roots.1 roots.2 (s.congruence companion_charpoly_factorization_instance split main_theorem_coefficient_bound)
  s.symbols main_height_bound_with_integrality (s.modified_energy_functional opaque_real_bound_chain (s.minor curve_decomposition_on_zero_set) s.option_eval_helper s.indicator_divisor (s.row opaque_real_bound_chain s.valuation_order_ram))

theorem height_bound_statement_field_jacobian_criterion_main.mono {r n C E C' E' : ℕ} (h : height_bound_statement_field_jacobian_criterion_main r n C E) (hC : C ≤ C') (hE : E ≤ E') :
    height_bound_statement_field_jacobian_criterion_main r n C' E' := fun k F _ _ _ _ _ hr x h₀ h₁ => by
  have low := (paired_orthogonality.error_term_basic_properties E' k).2.2.2.1 C E hE
  have high := (paired_orthogonality.error_term_basic_properties E' k).2.1 C C' hC
  have := h k F hr x h₀ h₁
  unfold paired_orthogonality.step_three normalized_log_discriminant_algebraic_number_theory_minkowski at low high
  linarith

theorem main_conjunction_field_jacobian_criterion_main (f : cover_data_structure) (g : one_structure) (y : congruence_bundle) (s : two_structure) :
    (∀ r n, height_bound_statement_field_jacobian_criterion_main r n (final_bound_Q r n) (final_bound_L r n)) ∧ height_bound_with_explicit_constants_field_jacobian_criterion_main :=
  have fibre := auxiliary_vanishing_and_main_results.growth_hierarchy_bundle_construction growth_hierarchy_axioms_hold
  have main := s.reduce_to_single_pivot degree_function_properties_hold (s.next dual_extension_main_theorem.step_indicator_diff_orthogonal_pair_lattice_steps)
    (fun d => s.zero d _ _ (relation_between_iterates_number_field_approximation_and_witt_vectors (i := 2) growth_hierarchy_axioms_hold) (successor_preserves_property fibre d fibre.root 1) (double_successor_property fibre d 0))
    s.height (s.step degree_function_properties_hold growth_hierarchy_axioms_hold s.tangent
      (fun d => s.relation s.restrict_analytic_to_real_segment d _ _ (relation_between_iterates_number_field_approximation_and_witt_vectors (i := 2) growth_hierarchy_axioms_hold) (successor_preserves_property fibre d fibre.height 1)
        (double_successor_property fibre d 0))
      s.rho_def s.height s.mono (intermediate_hypotheses_c_implies_main_theorem y) (g.normalized_weyl_element degree_function_properties_hold growth_hierarchy_axioms_hold (one_main_theorem f g)))
  ⟨main, fun r n => (main r n).mono (s.opaque_real_bound_chain growth_hierarchy_axioms_hold r n).1 (s.opaque_real_bound_chain growth_hierarchy_axioms_hold r n).2⟩

end bounded_height_framework_2.field_jacobian_criterion_main
