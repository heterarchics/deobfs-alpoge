import Proofs.trace_ball_covering
import Proofs.graded_module_integrality
import Proofs.special_submodule_idempotent
import Proofs.tangent_kernel_coeff
import Proofs.galois_eigenvalue_adjoint
import Proofs.adjoint_invariant_subspace
import Proofs.adjoint_action_invariance
import Proofs.derivative_rank_main_result
import Proofs.smooth_gluing_deriv_bounds
import Proofs.growth_covering_height
import Proofs.matrix_rationality_derivatives
import Proofs.finite_solution_reduction
import Proofs.analytic_matrix_implicit_fn
import Proofs.neighborhood_predicate_transfer
import Proofs.eigenform_level_monotone
import Proofs.analytic_chart_zero_product
import Proofs.frechet_analytic_iterated_derivatives
import Proofs.ring_equiv_matrix_analytic
import Proofs.lam_height_bound
import Proofs.analytic_germ_extension
import Proofs.placeholder_stub
import Proofs.analytic_derivative_rules
import Proofs.congruence_subgroup_invariance
import Proofs.polynomial_group_action_invariance
import Proofs.bounded_poly_eval
import Proofs.nodal_poly_scaling
import Proofs.det_analytic_arc_relation
import Proofs.star_matrix_relations
import Proofs.uniform_convergence_tendsto
import Proofs.analytic_inverse_twist
import Proofs.nilpotent_trace_duality
import Proofs.contraction_inverse_differentiability
import Proofs.integral_unit_mod_three
import Proofs.automorphism_sequence_convergence
import Proofs.algebraic_closure_count
import Proofs.trace_form_integral_basis
import Proofs.congruence_module_transfer
set_option autoImplicit false
namespace almost_complex_lattice_automorphic.galois_descent_framework

theorem main_conjunction_galois_descent_framework (_ : matrix_quadratic_form_bounds.F.structural_axioms) (_ : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (_ : matrix_quadratic_form_bounds.F.poly_q) (_ : matrix_quadratic_form_bounds.F.adjoin_range_T) (_ : matrix_quadratic_form_bounds.zero_block_matrix) (_ : matrix_quadratic_form_bounds.sl2_triple_structure_matrix_determinant_diophantine_approximation) (_ : matrix_quadratic_form_bounds.ring_hom_row_transfer) (_ : Lie.main_structural_properties) (_ : Lie.coefficient_integral_formula)
    (_ : N.arc_relation_property) (_ : N.structural_axioms) (_ : N.spectral_data_statement) (_ : F.theta_abelian_variety_heights) (_ : F.gram_matrix_determinant) (_ : F.field_descent_valuation) (_ : F.special_element_in_closure) (_ : F.main_rank_bound) (_ : F.axiom_compact_finiteness) (_ : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (_ : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property)
    (_ : matrix_entrywise_analytic_complex_structure_analytic_matrices.equivariance_of_matrix_family) (_ : matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.base_change_property_graded_module_integrality) (_ : group_action_analytic_solution.domain_topology_conditions) (_ : group_action_analytic_solution.m_property) (_ : good_tuple_structure_polynomial_representation_and_determinant_solvers.refined_iterate_covering) (_ : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_form_invariance_equiv) (_ : good_tuple_structure_polynomial_representation_and_determinant_solvers.neighborhood_growth_bound) (_ : self_referential_property) (_ : divisibility_base_property) (_ : bounded_lattice_approximation)
    (_ : master_axioms) : structure_nonempty_galois_descent_framework ∧ congruence_module_existence := by
  have : adjoin_power_membership := by apply almost_complex_lattice_automorphic.galois_descent_framework.nonintegral_valuation.pow <;> assumption
  have : fixed_field_is_algebraic := by apply almost_complex_lattice_automorphic.galois_descent_framework.automorphism_sequence_extension.Z_satisfies_relation <;> assumption
  have : existence_of_special_jets := by apply almost_complex_lattice_automorphic.galois_descent_framework.trivial_implication_bridge.base_three_property_automorphism_valuation_transfer <;> assumption
  have : analytic_continuation_relation := by apply almost_complex_lattice_automorphic.galois_descent_framework.frechet_analytic_derivatives.analytic_continuation_relation_proof <;> assumption
  have : uniform_positivity_on_compact := by apply almost_complex_lattice_automorphic.galois_descent_framework.level_k_data.real_quadratic_operator <;> assumption
  have : structure_nonempty_galois_descent_framework := by apply almost_complex_lattice_automorphic.galois_descent_framework.Ab.binomial_sum_inequality <;> assumption
  have : analytic_function_axioms := by apply almost_complex_lattice_automorphic.galois_descent_framework.Ab.minimal_primes_degree_bound <;> assumption
  have : structure_full_axioms := by apply almost_complex_lattice_automorphic.galois_descent_framework.matrix_flow_and_coordinate_transform.minimal_bound_implies_main <;> assumption
  have : trivial_spectrum := by apply almost_complex_lattice_automorphic.galois_descent_framework.matrix_flow_and_coordinate_transform.cast_to_complex <;> assumption
  have : jet_bundle_axioms := by apply almost_complex_lattice_automorphic.galois_descent_framework.matrix_flow_and_coordinate_transform.main_existence_result_matrix_flow_and_coordinate_transform <;> assumption
  have : schwarz_vanishing_approximation := by apply almost_complex_lattice_automorphic.galois_descent_framework.adjoint_action_invariant_subspace.term_soudpy <;> assumption
  have : central_idempotent_axioms := by apply almost_complex_lattice_automorphic.galois_descent_framework.adjoint_action_invariant_subspace.central_idempotent_axioms_conclusion <;> assumption
  have : unique_fixed_point_nearby := by apply almost_complex_lattice_automorphic.galois_descent_framework.analytic_matrix_implicit_function.span_implies <;> assumption
  have : graded_finite_generation := by apply almost_complex_lattice_automorphic.galois_descent_framework.finite_solution_reduction.reduction_to <;> assumption
  have : group_action_closure_axioms := by apply almost_complex_lattice_automorphic.galois_descent_framework.galois_eigenvalue_adjoint_action.group_action_closure_from_field_properties <;> assumption
  have : contractible_trace_balls_covering := by apply almost_complex_lattice_automorphic.galois_descent_framework.geodesic_trace_ball_properties.contractible_trace_balls_covering_holds_geodesic_trace_ball_properties <;> assumption
  have : ball_system_axioms := by apply almost_complex_lattice_automorphic.galois_descent_framework.geodesic_trace_ball_properties.ball_system_axioms_from_height_axiom <;> assumption
  have : special_submodule_idempotent.orbit_boundedness := by apply almost_complex_lattice_automorphic.galois_descent_framework.special_submodule_idempotent.extract_witness_from_existential_bounded_field_degree_framework <;> assumption
  have : commutant_extension_with_group_action := by apply almost_complex_lattice_automorphic.galois_descent_framework.special_submodule_idempotent.special_perm_commutes_with_product <;> assumption
  have : jet_polynomial_factorization := by apply almost_complex_lattice_automorphic.galois_descent_framework.K.rank_bound_via_two_maps <;> assumption
  have : uniform_growth_bound := by apply almost_complex_lattice_automorphic.galois_descent_framework.S.filtration_matroid <;> assumption
  have : is_bounded_degree_poly_eval := by apply almost_complex_lattice_automorphic.galois_descent_framework.S.bounded_degree_poly_eval_conclusion <;> assumption
  have : uniform_property := by apply almost_complex_lattice_automorphic.galois_descent_framework.level_k_data.main_existence_result_analytic_tangent_kernel_series <;> assumption
  have : frobenius_lift_theta_axioms_bundle := by apply almost_complex_lattice_automorphic.galois_descent_framework.matrix_rationality_and_frobenius_lift.special_theta_set <;> assumption
  have : universal_equivalence_and_implication_subgroup_valuation_equivalence := by apply almost_complex_lattice_automorphic.galois_descent_framework.S.transfer_prop_b <;> assumption
  have : rank_bound_property := by apply almost_complex_lattice_automorphic.galois_descent_framework.S.inv_sq <;> assumption
  have : nilpotent_matrix_statement := by apply almost_complex_lattice_automorphic.galois_descent_framework.Ab.ramification_transfer_from_etale_localization <;> assumption
  have : local_jet_extension_axioms := by apply almost_complex_lattice_automorphic.galois_descent_framework.Ab.main_conclusion_germ_extension_and_analytic_topology <;> assumption
  have : lam_power_invariance_axioms := by apply almost_complex_lattice_automorphic.galois_descent_framework.S.lam <;> assumption
  have : vitali_convergence_for_analytic_functions := by apply almost_complex_lattice_automorphic.galois_descent_framework.analytic_contraction_inverse.tendsto_uniformly_on_preconnected <;> assumption
  have : inverse_and_polynomial_rigidity_for_analytic_families := by apply almost_complex_lattice_automorphic.galois_descent_framework.analytic_contraction_inverse.of_entries <;> assumption
  have : algebra_isomorphism_extension := by apply almost_complex_lattice_automorphic.galois_descent_framework.placeholder_stub.trivial_placeholder_theorem_placeholder_stub <;> assumption
  have : idempotent_commutation_property_galois_descent_framework := by apply almost_complex_lattice_automorphic.galois_descent_framework.adjoin_generator_algebraic_structure.intertwining_subalgebra_mem_iff <;> assumption
  have : cocycle_correction_existence := by apply almost_complex_lattice_automorphic.galois_descent_framework.convergent_subalgebra_idempotent.arg <;> assumption
  have : local_contractibility := by apply almost_complex_lattice_automorphic.galois_descent_framework.uniform_convergence_and_local_approximation.trace_nonneg_from_posdef <;> assumption
  have : local_jacobian_extension := by apply almost_complex_lattice_automorphic.galois_descent_framework.group_action_relation_properties.lift_commute_and_matrix_identity <;> assumption
  have : global_jacobian_gluing := by apply almost_complex_lattice_automorphic.galois_descent_framework.jet_smoothness_height_bounds.exists_weight_one <;> assumption
  have : global_jacobian_with_equivalence := by apply almost_complex_lattice_automorphic.galois_descent_framework.jet_smoothness_height_bounds.nat_mul_exp_sub_one_le <;> assumption
  have : m_def_14 := by apply almost_complex_lattice_automorphic.galois_descent_framework.K.p_adic_norm_formula <;> assumption
  have : positive_definite_implies_membership := by apply almost_complex_lattice_automorphic.galois_descent_framework.galois_congruence_uniqueness.main_assembly_step <;> assumption
  have : ring_structure_axiom := by apply almost_complex_lattice_automorphic.galois_descent_framework.transcendence_basis_algebraic_independence.six_zero_instance <;> assumption
  have : algebraic_fixed_point_for_transformations := by apply almost_complex_lattice_automorphic.galois_descent_framework.galois_congruence_uniqueness.final_main_theorem_galois_congruence_uniqueness <;> assumption
  have : neighborhood_property := by apply almost_complex_lattice_automorphic.galois_descent_framework.local_data_structure_weight_decomposition_proximity.neighborhood_property_conclusion <;> assumption
  have : equivalence_under_conjugation_subgroup_valuation_equivalence := by apply almost_complex_lattice_automorphic.galois_descent_framework.local_data_structure_weight_decomposition_proximity.transfer_prop_a <;> assumption
  have : integral_extension_automorphism := by apply almost_complex_lattice_automorphic.galois_descent_framework.good_pair_approximation.integral_basis_existence_main <;> assumption
  exact ⟨‹_›, by apply special_element_closure_congruence.congruence_module_main_theorem <;> assumption⟩

theorem property_of_appended_function (h : structure_nonempty_galois_descent_framework ∧ congruence_module_existence) : nonempty_for_all_domains ∧ Nonempty zeta_measure_structure :=
  ⟨special_element_closure_congruence.chamber_implies_congruence_module h.1 h.2, ⟨⟨fun D => (special_element_closure_congruence.chamber_implies_congruence_module h.1 h.2 D).some⟩⟩⟩

end almost_complex_lattice_automorphic.galois_descent_framework
