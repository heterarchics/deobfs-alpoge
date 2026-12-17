module
public import Proofs.transcendental_degree_hypotheses
public import Proofs.schwarz_lemma_heights
public import Proofs.iterated_derivation_bound
public import Proofs.derivation_matrix_heights
public import Proofs.wronskian_bracket_expansion
public import Proofs.dual_basis_determinant_heights
public import Proofs.iterated_derivation_integrality
public import Proofs.dual_basis_filtration_transfer
public import Proofs.height_valuation_lift_bounds
public import Proofs.height_valuation_monotonicity
public import Proofs.linear_bound_heights
public import Proofs.height_bound_inequalities
public import Proofs.kahler_height_bounds
public import Proofs.graded_poly_derivations
public import Proofs.height_polynomial_bounds
public import Proofs.bounded_spanning_lift
public import Proofs.height_valuation_iterates
public import Proofs.valuation_approximation_specialization
public import Proofs.incomparable_valuation_subrings
public import Proofs.mv_poly_coeff_bounds_2
public import Proofs.valuation_set_bounds
public import Proofs.hankel_matrix_linear_map
public import Proofs.mv_poly_approximation
public import Proofs.power_series_block_matrix_det
public import Proofs.power_series_truncated_exp
public import Proofs.resultant_valuation_bounds
public import Proofs.fraction_ring_eval
public import Proofs.charpoly_height_valuations
public import Proofs.lift_property_main
public import Proofs.discriminant_log_height
public import Proofs.power_series_algebraic_relation
public import Proofs.lift_valuation_kahler_transfer
public import Proofs.valuation_lift_preservation_2
public import Proofs.auxiliary_bound_functions
public import Proofs.primitive_poly_lift
public import Proofs.lift_preserves_property_3
public import Proofs.iterate_growth_height
public import Proofs.growth_function_iterates
public import Proofs.growth_function_lift_bound
public import Proofs.transcendental_extension
public import Proofs.derivation_transcendence
public import Proofs.integral_basis_expansion
public import Proofs.linear_system_height_bound
public import Proofs.basis_product_expansion
public import Proofs.absval_coefficient_bounds
public import Proofs.valuation_inequality_final
public import Proofs.separable_derivation_vanishing
public import Proofs.trace_dual_basis_matrix
public import Proofs.matrix_det_height_bound
public import Proofs.height_sum_product_bound
public import Proofs.height_valuation_kahler
public import Proofs.height_mul_add_bounds
public import Proofs.field_basis_trace_transport
public import Proofs.iterated_height_bounds
public import Proofs.discriminant_resultant_bounds
public import Proofs.valuation_kahler_derivations
public import Proofs.valuation_subring_integrality_2
public import Proofs.adjoin_transcendental_iso
public import Proofs.heights_valuations_kahler
public import Proofs.height_valuation_kahler_2
public import Proofs.adjoin_simple_trace_dual
public import Proofs.valuation_ring_homomorphism_4
public import Proofs.valuation_ring_hom_properties_3
public import Proofs.iterated_derivative_valuation
public import Proofs.kernel_factorization
public import Proofs.valuation_ring_hom_props_4
public import Proofs.valuation_set_power_series
public import Proofs.valuation_ring_hom_props
public import Proofs.valuation_ring_hom_props_6
public import Proofs.multivariate_absval_height
public import Proofs.valuation_nonvanishing_polynomials
public import Proofs.product_formula_nat_instance
public import Proofs.derivation_kernel_auxiliary
public import Proofs.monomial_valuation_bound
public import Proofs.heights_valuations_kahler_2
public import Proofs.valuation_height_bounds_5
public import Proofs.factorial_divisibility_poly
public import Proofs.valuation_coefficient_bounds_2
public import Proofs.iterated_derivation_bound_2
public import Proofs.nonarch_factorial_bound
public import Proofs.matrix_basis_representation
public import Proofs.valuation_homogeneous_poly
public import Proofs.lift_preserves_property
public import Proofs.max_prod_power_heights
public import Proofs.tower_function_monotone
public import Proofs.adjoin_embedding_nonvanishing
public import Proofs.height_poly_bound_properties
public import Proofs.master_proposition_chain
public import Proofs.iterate_growth_bounds_7
public import Proofs.integral_basis_monotonicity
public import Proofs.valuation_filtration_derivations
public import Proofs.height_bound_assembly_4
public import Proofs.integral_over_adjoin_inverse
public import Proofs.transcendental_adjoin_integrality
public import Proofs.kaehler_differential_trace
public import Proofs.dual_basis_integrality
public import Proofs.transcendental_heights
public import Proofs.joint_field_extension
public import Proofs.matrix_det_nonsingular
public import Proofs.iterated_derivations_kernel
public import Proofs.valuation_specialization_lift
public import Proofs.abelian_variety_uniform_bound
public import Proofs.weighted_sum_equivalence
public import Proofs.frame_span_independence
public import Proofs.polynomial_subalgebra_injection
public import Proofs.number_field_height_lemmas
public import Proofs.local_subalgebra_power_series
public import Proofs.adjoin_simple_basis
public import Proofs.mv_poly_map_power_series
public import Proofs.derivation_leibniz_rule
public import Proofs.mv_poly_derivation
public import Proofs.derivation_subalgebra_kernel
public import Proofs.poly_coefficients_subring
public import Proofs.derivation_exponential_map
public import Proofs.coeffwise_mvpoly_derivation
public import Proofs.valuation_transcendence_main
public import Proofs.height_bound_step_combine
public import Proofs.dual_number_derivation
public import Proofs.normalized_surplus_bound
public import Proofs.max_zero_diff_bound
public import Proofs.unit_valued_height_bound
public import Proofs.weighted_sum_bound
public import Proofs.nonarchimedean_det_bound_2
public import Proofs.frame_product_formula
public import Proofs.fast_growing_iterate_bounds
public import Proofs.derivation_valuation_propagation
public import Proofs.derivation_valuation_root
public import Proofs.poly_coeff_valuation_bound
public import Proofs.root_valuation_existence

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data

theorem main_theorem_17 : lift_implies_all_bounds := by
  have h_growth_axioms : growth_hierarchy_axioms_algebraic_independence_bounding := bounded_height_framework.V.algebraic_independence_bounding.growth_hierarchy_axioms_holds
  have integral_over_adjoin : integral_basis_existence_heights_valuations_kahler_3 := integral_basis_existence_holds_heights_valuations_kahler
  have h_trace_inj : kaehler_trace_equivalence_heights_valuations_kahler := kaehler_trace_equivalence_holds
  have h_basis_valuation : basis_with_valuation_existence := integral_basis_to_valuation_existence integral_over_adjoin h_trace_inj
  have basis_conjecture : basis_properties_conjecture := main_result_heights_valuations_kahler_3 h_trace_inj
  have h_joint_extension : joint_extension_property := joint_field_extension_property_instance
  have h_nonsingular : prolongation_matrix_nonsingular := prolongation_matrix_nonsingular_instance
  have h_nondeg_conditions : nondegeneracy_conditions_heights_valuations_kahler := main_result_heights_valuations_kahler_6 basis_conjecture h_nonsingular
  have h_dichotomy_2 : dichotomy_solution_or_finiteness := main_theorem_19 h_joint_extension
  have h_analytic_solution : auxiliary_decomposition_data_height_bound_specialization := def_structured_instance
  have matrix_reduction : field_lifting_and_implicit_function := bounded_height_framework.valuation_transcendence_main.succ_construction
  have h_val_transc : invariant_under_specialization := bounded_height_framework.valuation_transcendence_main.prop_triple_implies_valuation_transcendence_main h_basis_valuation basis_conjecture h_analytic_solution matrix_reduction
  have h_equiv_heights : equivalence_preservation_heights_valuations_kahler := weighted_sum_change_of_variables_implies_equivalence_preservation matrix_reduction
  have prolongation_exists : derivation_prolongation_exists := field_extension_to_derivation_prolongation h_joint_extension
  have h_subalgebra_inj : prolongation_embedding_compatibility := restatement_of_injective_alg_hom_existence
  have height_bounds_param : number_field_height_lemmas_height_bound_conjecture_chain_3 := number_field_height_lemmas_conjunction
  have h_local_subalgebra : existence_of_valuation := main_namespace_result_heights_valuations_kahler
  have h_adjoin : adjoin_simple_basis_and_fiber := main_result_heights_valuations_kahler_2
  have h_axioms : determinant_trace_identity := determinant_trace_identity_main trivial_equality_det_trace
  have h_derivation_lift : coeffwise_derivation_lift := main_theorem_5
  have valuation_decomp : valuation_partial_fraction_decomposition := implication_chain_to_valuation_decomposition basis_conjecture h_nonsingular
  have residue_factorization : residue_factorization_property := main_result_24 h_axioms h_derivation_lift valuation_decomp
  have solution_triple_exists : existence_of_solution_triple_with_factorization := implication_chain_to_solution_triple valuation_decomp residue_factorization
  have h_det_div : determinant_divisibility_condition := main_theorem_22 h_axioms h_derivation_lift
  have h_coeff_deriv : coefficientwise_derivations := namespace_heights_valuations_kahler
  have h_alg_val_transfer : main_implication_framework.algebraic_element_valuation_transfer :=
    bounded_height_framework.V.main_implication_framework.main_implication_chain bounded_height_framework.V.main_implication_framework.root_valuation_transfer_holds bounded_height_framework.V.main_implication_framework.polynomial_coefficient_valuation_bound_holds bounded_height_framework.V.main_implication_framework.critical_point_valuation_existence_derivation_valuation_extension_3
  have frame_product_formula_2 := bounded_height_framework.height_bound_conjectures.Frame.modular_action_structure.frame_product_formula
  have h_height_bounds := bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.main_theorem_12
  have max_zero_diff_bound_2 := bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.restate_max_zero_diff_bound
  have height_bounds_5 := bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.main_result_33
  have height_bounds_main := bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.main_theorem_4
  have h_deriv_height_bound := bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.derivation_height_bound_existence_result
  have h_stalk_specialization : ultrafilter_limit_field_axioms := localization_and_homogeneous_decomposition
  have l1_norm_height : polynomial_l1_norm_height := main_result_instance
  have h_valuation_det_prop : valuation_sum_and_det_property := main_result_wrapper
  have h_hankel_det : hankel_determinant_rational_approximation := hankel_determinant_rational_approximation_result
  have h_kahler : valuation_sum_det_implies_polynomial_extension_heights_valuations_kahler_2 := valuation_sum_det_implies_polynomial_extension_heights_valuations_kahler_3
  have power_series_block_matrix_2 : power_series_block_matrix := main_result_35
  have h_truncation_cramer : power_series_truncation_cramer := main_theorem_13
  have resultant_bounds : resultant_valuation_bounds := hilbert_function_main_result
  have h_invertibility : invertibility_implies_opaque := integral_closure_invertibility_implies_subring_existence
  have valuation_assembly : implication_chain_basis_valuation_assembly := opaque_implication_chain_result_heights_valuations_kahler
  have lift_implies_main : lift_implies_main_theorem_statement := lift_implies_property_main
  have h_disc_log_height : discriminant_log_height_bounds := lift_implies_discriminant_height_bound_heights_valuations_kahler_2
  have lift_preserves_psd : lift_preserves_power_series_property := main_theorem_lift_preserves_power_series
  have h_kahler_2 : lift_implies_property_d_heights_valuations_kahler_2 := lift_implies_property_d_heights_valuations_kahler_3
  have h_lift_growth : lift_preserves_growth_bound_heights_valuations_kahler := main_theorem_lift_preserves_growth_bound
  have h_lift_strong_bound : lift_preserves_strong_bound := lift_preserves_strong_bound_instance
  have h_lift_preserves_heights : lift_preserves_prop_a_heights_valuations_kahler := lift_preserves_prop_a_under_hypotheses
  have h_height_growth_3 : height_growth_bounds := lift_preserves_prop_b_main
  have h_growth_height_nonneg : iterate_growth_and_height_nonneg := main_growth_theorem_heights_valuations_kahler
  have growth_bounds : iterate_growth_counting_bounds := main_theorem_7
  have h_lift_preserves_4 : lift_preserves_prop_h_heights_valuations_kahler := lift_preserves_zero_set_cardinality_bound_heights_valuations_kahler
  have kahler_heights : lift_preserves_prop_e_heights_valuations_kahler_2 := lift_preserves_prop_e_heights_valuations_kahler_3
  have h_lift_preserves_2 : lift_preserves_prop_d_heights_valuations_kahler := main_result_instance_heights_valuations_kahler_2
  have h_lift_preserves_3 : lift_preserves_prop_c_heights_valuations_kahler := main_theorem_heights_valuations_kahler_4
  have h_trans_deg : transcendental_extension_degree := main_theorem_2
  have wronskian_expansion : wronskian_expansion_property := wronskian_expansion_main_result
  have hypotheses_combined : main_hypotheses_combined := main_hypotheses_combined_result
  have linear_system_bound : linear_system_height_bound := linear_system_height_bound_result
  have h_triple_bound_2 : triple_iteration_bounded_approximation := main_public_theorem
  have h_triple_iteration : triple_iteration_absolute_value := main_result_7
  have final_conclusion_2 : final_conclusion_heights_valuations_kahler := final_conclusion_valuation_inequality
  have h_vanishing_4 : omega_table_vanishing_condition := omega_table_vanishing_holds
  have h_dual_det_val : dual_basis_determinant_inversion_heights_valuations_kahler_2 := dual_basis_determinant_inversion_heights_valuations_kahler_3
  have h_det_adj_bound : matrix_det_adjugate_height_bound := matrix_det_adjugate_height_bound_export
  have kahler_height_bound : polynomial_product_height_bound_heights_valuations_kahler_2 := polynomial_product_height_bound_heights_valuations_kahler_3
  have determinant_implication : main_implication_determinant := main_theorem_6
  have h_mobius_dual : main_implication_dual := mobius_dual_basis_main
  have h_basis_inversion : basis_inversion_property := basis_inversion_property_holds
  have h_poly_height_2 : growth_function_hypothesis := growth_function_hypothesis_instance
  have h_growth_val : lift_preserves_growth_condition_heights_valuations_kahler_2 := lift_preserves_growth_condition_heights_valuations_kahler_3
  have h_trace_implies_val : kaehler_trace_implies_valuation_derivation := kaehler_trace_equivalence_implies_valuation_ring_property
  have iterated_integrality_prop : valuation_derivation_implies_iterated_integrality := implication_b_to_c_heights_valuations_kahler
  have impl_b_to_repr : implication_b_to_representation := main_theorem_heights_valuations_kahler_2
  have h_height_bound_5 : height_bound_for_basis_terms_heights_valuations_kahler_3 := height_bound_for_basis_terms_heights_valuations_kahler_2
  have lift_preserves_spanning_2 : lift_preserves_spanning := lift_preserves_spanning_holds
  have basis_existence_2 : implication_to_basis_existence := implication_to_integral_basis_existence
  have lift_preserves_dual_height_3 : lift_preserves_dual_height_heights_valuations_kahler_3 := lift_preserves_dual_height_heights_valuations_kahler_2
  have h_ring_hom : valuation_ring_hom_basic := construct_ring_homomorphism
  have h_coeff_matching : coefficient_matching_under_extension := coefficient_matching_under_extension_conclusion
  have h_bounded_finset : bounded_finset_existence_heights_valuations_kahler_2 := bounded_finset_existence_heights_valuations_kahler_3
  have valuation_filtration_2 : valuation_filtration_derivatives := main_theorem_module_heights_valuations_kahler_2
  have h_kernel_factor : kernel_factorization_existence := kernel_factorization_trivial_proposition
  have valuation_module_inst : kernel_element_valuation_bound := module_inst_heights_valuations_kahler
  have h_valuation : main_coefficient_valuation_estimate := main_theorem_instance_heights_valuations_kahler_3
  have h_det_identity : derivation_matrix_determinant_identity_heights_valuations_kahler_2 := derivation_matrix_determinant_identity_heights_valuations_kahler_3
  have h_transfer_holds : derivation_matrix_implies_transfer := derivation_matrix_implies_transfer_holds
  have height_bound_holds : multivariate_height_bound_heights_valuations_kahler := multivariate_height_bound_holds
  have main_thm_part_one : main_theorem_part_one_heights_valuations_kahler := main_growth_bound_theorem_heights_valuations_kahler
  have kahler_heights_result : main_theorem_part_two_heights_valuations_kahler := main_result_22
  have product_formula_instance : bounded_height_framework.height_bound_conjectures.Frame.modular_action_structure.product_formula_natural_number := product_formula_natural_number_instance
  have deriv_kernel : auxiliary_set_construction := main_theorem_heights_valuations_kahler_6
  have h_valuation_bound_7 : valuation_bound_existence_heights_valuations_kahler_2 := valuation_bound_existence_main_result
  have lift_preserves_main : lift_preserves_main_existence := main_result_heights_valuations_kahler_5
  have h_lift_height : lift_preserves_height_bound_heights_valuations_kahler := lift_preserves_height_bound_instance_heights_valuations_kahler
  have factorial_div_result : factorial_divisibility_implication := main_factorial_divisibility_result
  have h_valuation_bound_16 : valuation_coefficient_bound_heights_valuations_kahler_2 := valuation_coefficient_bound_heights_valuations_kahler_3
  have valuation_bound_5 : auxiliary_valuation_bound_under_separation := auxiliary_valuation_bound_main_result
  have theta_bound_instance : theta_bound_existence_heights_valuations_kahler := theta_bound_existence_instance
  have basis_repr_holds : basis_representation_type := basis_representation_type_holds
  have kahler_2_eq_3 : nonvanishing_implication_heights_valuations_kahler_2 := nonvanishing_implication_heights_valuations_kahler_3
  have h_lift_preserves : lift_preserves_property_heights_valuations_kahler := lift_preserves_property
  have h_height_closed : height_pred_closed_under_inverse := main_theorem_heights_valuations_kahler_5
  have main_conjecture_with_growth_2 : main_conjecture_with_growth := final_theorem_assembly
  have h_kahler_step2 : nonvanishing_empty_implication_heights_valuations_kahler_2 := nonvanishing_empty_implication_heights_valuations_kahler_3
  have frame_data_result : schanuel_bounded_degree_condition g_cubed_times_twelve := valuation_assembly h_basis_valuation basis_conjecture
  have h_mass_exists : existence_of_special_polynomials g_cubed_times_twelve := trivial_eventually_dominated h_basis_valuation basis_conjecture _ frame_data_result
  have triple_iter_aux : triple_iteration_auxiliary := by
    have h := main_theorem_hypotheses_holds_heights_valuations_kahler
    unfold main_theorem_hypotheses_heights_valuations_kahler at h
    apply h <;> assumption
  have h_degree_mono : integrality_degree_monotone := by
    have h := master_proposition_heights_valuations_kahler_2
    unfold master_proposition_heights_valuations_kahler_3 at h
    apply h <;> assumption
  have h_basis_existence : basis_existence_statement_heights_valuations_kahler_3 := by
    have h := base_case
    unfold main_assembly_heights_valuations_kahler at h
    apply h <;> assumption
  have integral_basis_mono : integral_basis_monotonicity := by
    have h := growth_hypothesis_and_basis_existence_imply_lift_property
    unfold final_implication_heights_valuations_kahler at h
    apply h <;> assumption
  have lift_implies_prop : lift_implies_property_f := by
    have h := main_theorem_module_heights_valuations_kahler_3
    unfold valuation_ring_hom_properties_2_3 at h
    apply h <;> assumption
  have lift_implies_prop_2 : lift_implies_property_g := by
    have h := final_assembly_instance
    unfold final_assembly_of_all_preliminary_results at h
    apply h <;> assumption
  have h_main_chain : main_implication_chain_heights_valuations_kahler_2 := by
    have h := opaque_implication_prop_b
    unfold implication_prop_b_heights_valuations_kahler at h
    apply h <;> assumption
  have h_main_implication_2 : main_theorem_implication_heights_valuations_kahler := by
    have h := h_main_chain
    unfold main_implication_chain_heights_valuations_kahler_2 at h
    apply h <;> assumption
  have lift_implies : lift_implies_property_h := by
    have h := final_conclusion_lift_implies_property_heights_valuations_kahler_3
    unfold final_conclusion_lift_implies_property_heights_valuations_kahler_2 at h
    apply h <;> assumption
  have h := opaque_theorem_10
  unfold transcendental_degree_bound_hypothesis_chain at h
  apply h <;> assumption

end valuation_height_bounds_4.heights_valuations_kahler
