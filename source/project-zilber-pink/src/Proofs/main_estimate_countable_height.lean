import Proofs.power_bound_divisibility
import Proofs.integrality_algebraic_bounds
import Proofs.p_adic_valuation_bounds_3
import Proofs.p_adic_norm_denominator
import Proofs.padic_subgroup_valuation
import Proofs.conjugation_orbit_bound
import Proofs.group_action_eigenspace
import Proofs.counting_bound_condition
import Proofs.rational_complex_embedding
import Proofs.valuation_filtration_conjugation
import Proofs.group_action_matrix
import Proofs.denominator_idempotent_extension
import Proofs.ad_centralizer_weight
import Proofs.diophantine_transfer_covering
import Proofs.twisted_matrix_adjugate
import Proofs.integer_adjugate_lattice
import Proofs.p_adic_approximation_3
import Proofs.semilinear_embedding_bounds
import Proofs.adic_valuation_approximation
import Proofs.algebraic_integer_cardinality
import Proofs.quadratic_form_adjoint_action
import Proofs.hermitian_trace_bound
import Proofs.eigenvalue_analytic_continuation
import Proofs.padic_valuation_integrality
import Proofs.ideal_divisor_count_bound
import Proofs.integral_basis_bounds
import Proofs.field_embedding_finiteness
import Proofs.projection_adjoint_action
import Proofs.bilinear_form_valuation
import Proofs.graded_weight_factorization
import Proofs.height_growth_submodule
import Proofs.gl_action_weight_bound
import Proofs.intertwining_lattice_divisibility
import Proofs.dual_space_denominator_bound
import Proofs.weight_space_matrix_filtration
import Proofs.injective_ad_semisimple
import Proofs.weight_decomposition_nilpotent
import Proofs.valuation_radius_monotone
import Proofs.filtration_monotone_torsion
import Proofs.separation_bound_negation
import Proofs.orbit_index_separation_bound
import Proofs.matrix_norm_approximation_2
import Proofs.weight_space_norm_bounds

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.holds_free_lattice_evaluation
open weight_decomposition_proximity
theorem index_type_constructor (_ : matrix_quadratic_form_bounds.F.structural_axioms) (_ : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (_ : F.field_descent_valuation) (_ : E.nilpotent_exp_approximation) (_ : eigenspace_decomposition_condition) (_ : main_claim_30) (_ : T_property_with_injective_weight_bound) (_ : vanishing_order_growth) (_ : modular_forms_axiom) (_ : existence_of_reduction) {S : zeta_measure_structure}
    (_ : matrix_determinant_diophantine_approximation.parametric_transfer_property S) : reduction_and_galois_descent := by
  have := spectral_projection_statement_weight_decomposition_proximity_3; have := unipotent_surjection_statement_holds; have := unconditional_filtered_lifting; have := unconditional_composite_bundle_result; have := frobenius_lift_solution_unconditional; have := interpolation_with_finite_index_weight_decomposition_proximity; have := finite_covering_gl_condition_weight_decomposition_proximity_3
  have := main_existence_unconditional; have := local_approximation_property_holds; have := main_theorem_nondegenerate_trace_formula; have := existence_of_decomposition_holds; have := almost_finite_zeros_condition_holds; have := height_bound_from_derivations_holds
  have := contraction_like_map.auxiliary_result_B; have := contraction_like_map.instance_algebraic_integer_cardinality_3; have := contraction_like_map.instance_algebraic_integer_cardinality_4; have := contraction_like_map.algebraic_integer_cardinality_bound_main; have := contraction_like_map.gcd_in_span_bound; have := contraction_like_map.zmod_char_group_homomorphism; have := contraction_like_map.map_int_poly_to_rat
  have := padic_centralizer_bound.q_properties_instance; have := padic_centralizer_bound.set; have := structure_good_function.ultralimit; have := matroid_isomorphism.homomorphism_unit_property_rational_embedding_idempotent; have := has_real_valuation_class.analytic_continuation_bound_instance
  have : step_5_property := by apply main_conclusion_weight_decomposition_proximity <;> with_reducible assumption
  have : galois_orbit_coverage := by apply graded_operator_exponential_and_filtration.star_preserves_lie_bracket <;> with_reducible assumption
  have : separation_bound := by apply graded_operator_exponential_and_filtration.separation_bound_under_negation <;> with_reducible assumption
  have : existence_of_ideals_IJ := by apply main_result_with_three_hypotheses_weight_decomposition_proximity <;> with_reducible assumption
  have : inversion_conjugacy := by apply main_result_instance_two <;> with_reducible assumption
  have : weight_decomposition_proximity.step_2_commutator_property := by apply spectral_projection_implies_morphism_coefficient <;> with_reducible assumption
  have : weight_inclusion := by apply structure_ambient_group_axioms.affine_set <;> with_reducible assumption
  have : step_4_factorization_property := by apply structure_ambient_group_axioms.aeval_plus_one_bound <;> with_reducible assumption
  have : ranking_property := by apply structure_ambient_group_axioms.to_mvpolynomial <;> with_reducible assumption
  have : extension_step_statement := by apply pairing_with_nu_definition.min_gap_nnreal <;> with_reducible assumption
  have : idempotent_decomposition_bound := by apply dual_space_involution_construction.faithfulness_of_pairing <;> with_reducible assumption
  have : existence_of_main_setup := by apply algebraic_integrality_bounds_2.trace_zero_sl2_subalgebra <;> with_reducible assumption
  have : N_bound_property := by apply opaque_main_result_with_ranking_and_interpolation <;> with_reducible assumption
  have : heat_kernel_expansion := by apply padic_centralizer_bound.norm_bound_via_real_span <;> with_reducible assumption
  have : main_covering_bound_weight_decomposition_proximity := by apply padic_centralizer_bound.eq_on_X_from_aeq <;> with_reducible assumption
  have : orbit_covering_bound := by apply Ab.trivial_property_holds_group_action_eigenspace <;> with_reducible assumption
  have : specialized_covering_bound := by apply padic_centralizer_bound.single_element_orbit_bound_from_trivial_and_special <;> with_reducible assumption
  have : transfer_existence_weight_decomposition_proximity := by apply pure_shimura_bounds_composite_structure.idempotent_extension_conditional <;> with_reducible assumption
  have : transfer_bounded_covering := by apply pure_shimura_bounds_composite_structure.dim_implies_structural_property <;> with_reducible assumption
  have : global_element_property := by apply matrix_valuation_torsion.diagonal_torus_element_root_group_frobenius <;> with_reducible assumption
  have : approximation_existence_weight_decomposition_proximity := by apply p_adic_norm_denominator_and_twist_reduction.idempotent_extension_to_smaller_motive_main <;> with_reducible assumption
  have : local_membership_condition_weight_decomposition_proximity_3 := by apply pure_shimura_bounds_composite_structure.zmod_to_one_point <;> with_reducible assumption
  have : global_approximation_bound := by apply valuation_filtration_and_conjugate_bounds.opaque_main_interpolation_result <;> with_reducible assumption
  have : trace_valuation_bound_weight_decomposition_proximity_3 := by apply basis_good_condition.conjunction_implies_target <;> with_reducible assumption
  have : hat_predicate := by apply basis_good_condition.property_B_monotone_in_R <;> with_reducible assumption
  have : bounded_quadratic_form_condition_main_reduction_assembly := by apply nat_le_mul_class.block_extract_lower_right <;> with_reducible assumption
  have : linear_recurrence_and_polynomial_bounds := by apply nat_le_mul_class.scaled_matrix <;> with_reducible assumption
  have : universal_equivalence_and_implication_subgroup_valuation_equivalence := by apply independent_set_and_group_action_invariance.transfer_prop_b <;> with_reducible assumption
  apply galois_valuation_matrix_polynomial.conclusion_from_routes S <;> with_reducible assumption
end almost_complex_lattice_automorphic.lie_adjugation_intertwining.holds_free_lattice_evaluation
