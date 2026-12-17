import Proofs.main_estimate_countable_height
import Proofs.field_extension_properties
import Proofs.extension_construction
import Proofs.valuation_growth_bound
import Proofs.bounded_discreteness_inequalities
import Proofs.lattice_conjugation_transfer
import Proofs.vanishing_order_analytic
import Proofs.quadratic_form_packing_2
import Proofs.quadratic_form_packing_3
import Proofs.smooth_packing_bounds
import Proofs.lie_algebra_quadratic
import Proofs.galois_approximation_bounds_3
import Proofs.congruence_subgroup_det
import Proofs.smooth_deriv_bounds
import Proofs.big_o_pointwise_bounds
import Proofs.integral_valuation_subring_3
import Proofs.separated_points_bounds
import Proofs.baker_davenport_integral
import Proofs.integral_matrix_powers
import Proofs.zariski_closure_saturation
import Proofs.fixed_set_eigenspace
import Proofs.set_independence_hierarchy
import Proofs.alg_indep_height_bound
import Proofs.subfield_of_ratios
import Proofs.equivariant_growth_zariski
import Proofs.polynomial_function_closure
import Proofs.parametric_poly_construction
import Proofs.combined_product_expression
import Proofs.group_action_equivariance
import Proofs.coroot_sum_transfer
import Proofs.matrix_spectrum_eigenvalue_bounds
import Proofs.rational_span_subset
import Proofs.poly_approximation_bounds
import Proofs.archimedean_height_extension
import Proofs.transfer_property_main
import Proofs.ad_invariant_submodule_analysis
import Proofs.zariski_closure_properties
import Proofs.nilpotent_exponential_bounds
import Proofs.periodic_point_traceless_bound
import Proofs.filtration_lie_reduction
import Proofs.matrix_transport_equiv
import Proofs.eigenspace_conjugation
import Proofs.matrix_det_norm_bounds
import Proofs.p_adic_root_approximation
import Proofs.ultrametric_eigenvector_decomposition
import Proofs.e7_invariant_integral
import Proofs.comap_fixed_point_support
import Proofs.approximation_galois_conclusion
import Proofs.modular_integer_separation
import Proofs.lie_adjoint_identities
import Proofs.bounded_height_approximation
import Proofs.commutant_eigenvalue_transfer
import Proofs.adjoin_element_existence
import Proofs.weight_lattice_invariance
import Proofs.lie_algebra_spectrum_bound
import Proofs.padic_lie_action
import Proofs.weight_decomposition_adjoint
import Proofs.adjoint_structure_constants
import Proofs.splitting_field_galois
import Proofs.adjoint_map_properties
import Proofs.splitting_field_properties
import Proofs.adjoint_bracket_identities
import Proofs.posdef_unitary_self_adjoint
import Proofs.padic_norm_bounds
import Proofs.lie_algebra_orthogonal_complement
import Proofs.lie_algebra_weight_decomposition
import Proofs.e7_lattice_eigenvector
import Proofs.rat_real_basis_coords
import Proofs.fixing_subgroup_galois
import Proofs.lie_algebra_realization_bound

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.holds_free_lattice_evaluation
def main_conjunction_structure : Prop :=
  matrix_quadratic_form_bounds.F.structural_axioms ∧ matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3 ∧ matrix_quadratic_form_bounds.F.height_bound_implications ∧ matrix_quadratic_form_bounds.F.adjoin_range_T ∧ matrix_quadratic_form_bounds.F.subharmonic_constancy ∧ matrix_quadratic_form_bounds.F.base_case_prop ∧ matrix_quadratic_form_bounds.F.domain_regular_axiom ∧ matrix_quadratic_form_bounds.F.lie_adjoint_and_bilinear_forms ∧ matrix_quadratic_form_bounds.self_referential_property ∧ matrix_quadratic_form_bounds.inverse_sq_list ∧ matrix_quadratic_form_bounds.symplectic_action_axiom ∧ matrix_quadratic_form_bounds.number_theoretic_transfer.subfield_integral_element ∧
  matrix_quadratic_form_bounds.number_theoretic_transfer.existence_of_c_n ∧ bilinear_form_shift_operator.solve_linear_system ∧ automorphic_forms_lie_algebra.local_trivialization_exists ∧ self_referential_property ∧ def_finite_stratification ∧ def_integral_approximation_bound ∧ divisibility_base_property ∧ approximate_eigenvector_condition ∧ master_axioms ∧ bounded_lattice_approximation ∧ homomorphism_compatibility ∧ ring_homomorphism_properties ∧ F.theta_abelian_variety_heights ∧ F.gram_matrix_determinant ∧ F.galois_gl_finite_fiber ∧ F.field_descent_valuation ∧ F.axiom_equivariance ∧
  F.special_element_in_closure ∧ F.main_rank_bound ∧ F.product_ideal_membership_ideal_membership_bounds ∧ F.axiom_finite_centers_finite ∧ F.axiom_finite_level_set ∧ F.axiom_compact_finiteness ∧ F.local_orbit_stability ∧ Lie.main_structural_properties ∧ Lie.coefficient_integral_formula ∧ N.arc_relation_property ∧ N.structural_axioms ∧ N.spectral_data_statement ∧ matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property ∧ matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property ∧ matrix_entrywise_analytic_complex_structure_analytic_matrices.assignment_family ∧
  matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.finite_cover_property_analytic_inverse_branch ∧ matrix_entrywise_analytic_complex_structure_analytic_matrices.slice_decomposition_height_growth_analytic ∧ group_action_analytic_solution.domain_topology_conditions ∧ group_action_analytic_solution.m_property ∧ group_action_analytic_solution.jacobian_determinant_bound_group_action_analytic_solution ∧ good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_form_invariance_equiv ∧ good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra ∧ good_tuple_structure_polynomial_representation_and_determinant_solvers.holomorphic_chart_existence ∧ galois_descent_framework.structure_nonempty_galois_descent_framework ∧ galois_descent_framework.special_submodule_idempotent.orbit_boundedness ∧ transfer_structure_congruence.uniform_scaling_bound ∧ transfer_structure_congruence.galois_analytic_division_framework ∧ transfer_structure_congruence.K ∧
  transfer_structure_congruence.frobenius_lift_framework ∧ transfer_structure_congruence.zero_sum_existence ∧ transfer_structure_congruence.pair_zmod_function_space ∧ transfer_structure_congruence.direct_sum_submodule_correspondence ∧ transfer_structure_congruence.expressible_by_small_circuit ∧ transfer_structure_congruence.tensor_extension_with_matrix_compatibility ∧ transfer_structure_congruence.step_2_commutator_property ∧ transfer_structure_congruence.Ab_condition_def ∧ transfer_structure_congruence.existence_of_special_jets ∧ transfer_structure_congruence.pair_transition_existence ∧ transfer_structure_congruence.orbit_characterization_via_exponential ∧ transfer_structure_congruence.exists_norm_bounding_vector ∧ transfer_structure_congruence.analytic_diophantine_approximation ∧ transfer_structure_congruence.diophantine_approximation_and_covering ∧ transfer_structure_congruence.relation_preservation_under_U ∧
  transfer_structure_congruence.central_element_commutation_transfer_structure_congruence ∧ transfer_structure_congruence.nonvanishing_jacobian_condition ∧ transfer_structure_congruence.determinant_cross_symmetry ∧ algebraic_group_decomposition.weight_module_invariance ∧ H.exponential_decay_bound_transcendence_main_hypotheses ∧ H.analytic_continuation_smooth_submodule.analytic_continuation_property_analytic_continuation_smooth_submodule ∧ Z.lub_bound_property ∧ Z.strong_lift_property ∧ Z.rational_function_representation_zariski_closure_and_analytic_foundations ∧ Z.integral_dependence_bounded_ratio ∧ diophantine_valuation_approximation.arith_frob_at_existence ∧ W.null_space_span_bound_patching_and_fixed_points ∧ matrix_determinant_diophantine_approximation.lie_algebra_padic_definitions ∧ matrix_determinant_diophantine_approximation.domain_regular_axiom ∧
  matrix_determinant_diophantine_approximation.ackermann_growth_bounds_3 ∧ matrix_determinant_diophantine_approximation.sum_decay_bound ∧ matrix_determinant_diophantine_approximation.self_referential_bounded_existence_a ∧ matrix_determinant_diophantine_approximation.nilpotent_bch_identities
theorem all (o : main_conjunction_structure) {S : zeta_measure_structure} (_ : smoothness_elimination_density.parametric_transfer_property S) (x : Ext S) :
    E.definition_coefficient_bounds_4 S ∧ p_adic_membership_claim S ∧ prop_step_bound_10_to_30 ∧ main_claim_60_from S ∧ real_field_extension_bound S ∧ def_conjecture_hypothesis_coercions_4 S := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, 
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, 
    _, _, _, _, _, _, _, _, _, _⟩ := o
  obtain ⟨⟨_, _, _, _, -⟩, ⟨-, _, -⟩, ⟨_, _, -, _, -⟩, ⟨_, -, -, _⟩, -, _, -, _, -, -, _, -⟩ := id x
  have := scaled_convexity_bound.height_bound_minimal_primes_instance; have := scaled_convexity_bound.degree_2; have := scaled_convexity_bound.pair_action_identity; have := independence_nonvanishing_properties.polynomial_vanishing_bound_instance; have := analytic_with_poly_derivatives.exists_integer_vector_sequence; have := contraction_like_map.scaled_product_sum; have := contraction_like_map.low; have := contraction_like_map.orthogonal_bracket_yields_scalar
  have := contraction_like_map.zero_set_periodic_point_existence; have := contraction_like_map.traceless_submonoid_entrywise_bounded; have := contraction_like_map.matrix_spectrum_cardinality; have := contraction_like_map.spectrum_cardinality_limit_preservation_polynomial_approximation_bounds_2; have := adjoin_generator_property_holds; have := matrix_determinant_bounds.existence_of_galois_fixed_field; have := ultrametric_inverse_eigenvector.finsupp_of_tuple
  have := LT.A.K.reduction_existence_secondary_result; have := E.baker_davenport_integral_orthogonality.implies_delta_to_real_matrix_properties; have := analytic_functions_and_graded_rings.X.compatibility_condition_holds_lattice_conjugation_properties; have := analytic_functions_and_graded_rings.vanishing_characterization_unconditional; have := schwarz_vanishing_approximation.Q.zmod_char_group_homomorphism; have := schwarz_vanishing_approximation.Q.galois_orbit_height_bound
  have := E7.spectral_gap_inequality_holds_e7_padic_matrix_and_dense_action; have := E7.commutativity_condition_result; have := E7.diophantine_covering_transfer; have := E7.separable_adjoin_finite_order_holds; have := E7.trivial_e7_property
  have := E7.finite_order_unitary_is_self_adjoint; have := E7.idempotent_integrality_condition_holds; have := bounded_integer_separation_property_lie_adjugation_intertwining_3; have := lie_submodule_closure_property_lie_adjugation_intertwining_3; have := valuation_integrality_spectral.germ_valuation_axioms.nonempty_invariant_subspace_claim; have := weight_decomposition_proximity.contraction_like_map.gcd_in_span_bound
  have := E7.rational_orthogonal_decomposition_result; have := weight_decomposition_proximity.main_result_implies_algebraic_integer_generation; have := weight_decomposition_proximity.almost_finite_zeros_condition_holds; have := weight_decomposition_proximity.padic_centralizer_bound.q_properties_instance
  have : E.p_adic_complete_regular.main_approximation_property_padic_exponential_subring_norm := by apply E.p_adic_complete_regular.main_approximation_holds <;> with_reducible assumption
  have : eigenspace_decomposition_condition := by apply R.predicate_transfer_under_hypotheses (S := S) <;> with_reducible assumption
  have : main_claim_30 := by apply matrix_eigenspace_communication.adjoin_computation_bound_from_galois <;> with_reducible assumption
  have : modular_forms_axiom := by apply etale_subring_valuation.implies_zariski_closure_group_action_2 <;> with_reducible assumption
  have : level_raising_bound := by apply etale_subring_valuation.quadratic_form_reverse_bound <;> with_reducible assumption
  have : interpolation_property := by apply etale_subring_valuation.alg_indep_from_vanishing <;> with_reducible assumption
  have : independence_union_theorem := by apply independence_nonvanishing_properties.add <;> with_reducible assumption
  have : base_case_zero_polys := by apply independence_nonvanishing_properties.auxiliary_existence_result <;> with_reducible assumption
  have : vanishing_order_growth := by apply etale_subring_valuation.congruence_lifting <;> with_reducible assumption
  have : T_property_with_injective_weight_bound := by apply etale_subring_valuation.invariant_fixed_under <;> with_reducible assumption
  have : local_contractibility := by apply etale_subring_valuation.trace_nonneg_from_posdef <;> with_reducible assumption
  have : main_claim_40_from := by apply matrix_eigenspace_communication.main_result_parametric_polynomial_construction_3 (S := S) <;> with_reducible assumption
  have : schwarz_vanishing_approximation.rational_pullback_bounds_axioms := by apply schwarz_vanishing_approximation.Q.pull <;> with_reducible assumption
  have : schwarz_vanishing_approximation.prop_step_bound_20_to_9 := by apply schwarz_vanishing_approximation.Q.epsilon_M <;> with_reducible assumption
  have : valuation_log_growth S := And.right (by apply schwarz_vanishing_approximation.Q.property_holds_quadratic_form_packing_bounds_3 <;> with_reducible assumption)
  have : analytic_functions_and_graded_rings.construction_condition S := by apply schwarz_vanishing_approximation.Q.conclusion_from_hypotheses_quadratic_form_packing_bounds <;> with_reducible assumption
  have : homogeneous_polynomial_vanishing_lie_adjugation_intertwining S := by apply analytic_with_poly_derivatives.multivariate_eval <;> with_reducible assumption
  have : main_claim_60_from S := by apply matrix_eigenspace_communication.opaque_lie_algebra_hypothesis_bundle <;> with_reducible assumption
  have : hensel_lifting_etale := by apply matrix_eigenspace_communication.fixed_point_neighborhood_convergence <;> with_reducible assumption
  have : field_extension_congruence S := by apply matrix_eigenspace_communication.field_extension_congruence_under_assumptions <;> with_reducible assumption
  have : real_field_extension_bound S := by apply matrix_eigenspace_communication.main_hypothesis_bundle_5_conclusion <;> with_reducible assumption
  have : def_conjecture_hypothesis_coercions_4 S := by apply transfer_property_S <;> with_reducible assumption
  have : schwarz_vanishing_approximation.is_bounded_degree_poly_eval := by apply schwarz_vanishing_approximation.Q.lie_ideal_is_full <;> with_reducible assumption
  have : schwarz_vanishing_approximation.forall_D_t_T_o_m_x_R := by apply schwarz_vanishing_approximation.Q.main_composite_vanishing_transfer <;> with_reducible assumption
  have : schwarz_vanishing_approximation.theta_scaling_existence_prop := by apply schwarz_vanishing_approximation.Q.det_continuity <;> with_reducible assumption
  have : schwarz_vanishing_approximation.homogeneous_reduction_mod_p := by apply schwarz_vanishing_approximation.Q.residue_field_frobenius_power_identity <;> with_reducible assumption
  have : schwarz_vanishing_approximation.period_axiom := by apply schwarz_vanishing_approximation.Q.co_exp_ad_eq_xi <;> with_reducible assumption
  have : schwarz_vanishing_approximation.main_vanishing_bound_prop S := by apply schwarz_vanishing_approximation.Q.property_holds_quadratic_form_packing_bounds_2 <;> with_reducible assumption
  have : schwarz_vanishing_approximation.dimension_bound_statement := by apply schwarz_vanishing_approximation.Q.dimension_bound_from_chart_and_distortion <;> with_reducible assumption
  have : analytic_functions_and_graded_rings.auxiliary_condition_f S := by apply analytic_functions_and_graded_rings.holds_free_lattice_evaluation.count_decomposition_bound <;> with_reducible assumption
  have : prop_step_bound_20_to_40 S := by apply schwarz_vanishing_approximation.Q.main_hypothesis_bundle_holds_for_all_states <;> with_reducible assumption
  have : main_counting_bound_lie_adjugation_intertwining S := by apply analytic_functions_and_graded_rings.A_succ2_E1.property_transfer_bounded_discreteness_inequalities <;> with_reducible assumption
  have : lie_ideal_nerette_bound := by apply etale_subring_valuation.witt_ideal <;> with_reducible assumption
  have : refinement_generator_step := by apply etale_subring_valuation.bounded_on <;> with_reducible assumption
  have : nilpotent_element_bound := by apply nilpotent_exponential_bounds.main_bounded_result <;> with_reducible assumption
  have : main_inductive_step_lie_adjugation_intertwining := by apply filtration_structure_filtration_weight_decomposition.main_result_eigenspace_valuation_conjugation <;> with_reducible assumption
  have : pairing_condition_property := by apply LT.A.K.main_result_with_structural_hypotheses <;> with_reducible assumption
  have : E7.invariant_element_integral_closure := by apply E7.Box_g6_eval.e7_base_result <;> with_reducible assumption
  have : E7.approximation_by_cyclotomic := by apply E7.approximation_by_cyclotomic_conditional <;> with_reducible assumption
  have : weight_decomposition_proximity.orbit_covering_bound := by apply weight_decomposition_proximity.Ab.trivial_property_holds_group_action_eigenspace <;> with_reducible assumption
  have : inductive_step_construction S := by apply E7.property_holds_under_many_hypotheses <;> with_reducible assumption
  have : jet_extension_local S := by apply E7.unit_avoidance_subset <;> with_reducible assumption
  have : existence_of_descent_subspace S := by apply E7.finite_type_embedding_into_complex <;> with_reducible assumption
  have : dichotomy_subspace_or_pair S := by apply E7.implies_e7_padic_matrix_and_dense_action_4 <;> with_reducible assumption
  have : p_adic_membership_claim S := by apply E7.property_holds_for_S <;> with_reducible assumption
  have : weight_decomposition_proximity.transfer_existence_weight_decomposition_proximity := by apply weight_decomposition_proximity.pure_shimura_bounds_composite_structure.idempotent_extension_conditional <;> with_reducible assumption
  have : main_claim_40_from_2 := by apply approximation_data_existence_2.existence_from_constraints <;> with_reducible assumption
  have : prop_step_bound_9_to_20 := by apply weight_decomposition_proximity.pure_shimura_bounds_composite_structure.main_implication_chain_conclusion_approximation_and_galois_equivariance <;> with_reducible assumption
  have : commutant_commutation_property := by apply commutant_eigenvalue_transfer.torsion_subgroup_trivial <;> with_reducible assumption
  have : nonvanishing_jacobian_property := by apply commutant_eigenvalue_transfer.move <;> with_reducible assumption
  have : special_value_power_relation := by apply lie_commutation_implies_target <;> with_reducible assumption
  have : eigenvalue_transfer_property := by apply main_result_lie_type <;> with_reducible assumption
  have : prop_step_bound_10_to_30 := by apply comap_divisibility_bound.main_result_S (S := S) <;> with_reducible assumption
  have : reduction_and_galois_descent := by apply index_type_constructor (S := S) <;> with_reducible assumption
  obtain ⟨_, _⟩ : bad_reduction_condition S ∧ main_existence_statement_lie_adjugation_intertwining S := by apply padic_embedding_into_complex <;> with_reducible assumption
  have : proportional_to_algebraic S := by apply R.property_under_hypotheses <;> with_reducible assumption
  have : E.definition_coefficient_bounds_4 S := by apply R.equiv_transfer <;> with_reducible assumption
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> with_reducible assumption
end almost_complex_lattice_automorphic.lie_adjugation_intertwining.holds_free_lattice_evaluation
