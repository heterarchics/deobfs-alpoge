import Proofs.conjunction_from_growth_bound
import Proofs.lie_algebra_span_density_2
import Proofs.subgroup_finiteness_dimension
import Proofs.automorphic_form_group_action
import Proofs.bounded_factorization_galois
import Proofs.galois_approximation_lift_2
import Proofs.galois_descent_dependence
import Proofs.subgroup_monotone_bounds

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.galois_stability_and_bound_framework
open field_axiom_consequences fast_growing_bounds_algebraic.F.holds_free_lattice_evaluation fast_growing_bounds_algebraic.J analytic_homogeneous_polynomial_framework
variable (o : axiom_bundle)
include o
theorem subgroup_finiteness_property_base : B.efficient_domain_existence := B.dependence_transfer.subgroup_finiteness_property_base (height_submodule_existence_from_axioms o) (prop_F_holds_axiom_bundle_derivations_10 o) (prop_F_holds_axiom_bundle_derivations_11 o) (field_prop_4_dimension_equals_height_from_axioms o) (prop_F_holds_axiom_bundle_derivations_3 o) (implies_axiom_bundle_field_properties_4 o) (field_structure_lie_algebra_invariant_property o)
  (field_property_five_instance_axiom_bundle_field_properties o) (local_dimension_property_from_structure o) (torsion_base_equivalence_from o) (diophantine_group_condition_from_structure_axiom_bundle_field_properties o) (automorphic_function_algebra_from_structure o) (function_space_separation_from o) (object_implies_property_b2 o) (prop_e_subgroup_bound_via_pairing o) (def_base_existence_from_structure o)
theorem fiber_norm_scaling : B.normal_subgroup_invariance := B.approx_pair_polynomial_approximation_bounds_2.normal_subgroup_invariance_conclusion (implies_axiom_bundle_field_properties_4 o) (subobject_property_three_instance o)
theorem lt_def_2 (F : ℕ → ℕ) (g : fast_growing_extends_ackermann F) (re : self_referential_property (iterate_99 (iterate_99 (iterate_99 F)))) : Q.definable_set_for_groups (iterate_99 (iterate_99 (iterate_99 (iterate_99 F)))) :=
  have g1 := g_implies_g_iterated g.tofast_growing_structure
  have g2 := g_implies_g_iterated g1
  Q.lt_def_2 (implies_axiom_bundle_field_properties_4 o) (object_implies_property_b2 o) (subgroup_finiteness_property_base o) (torsion_base_equivalence_from o) (function_space_separation_from o) _
    ⟨g_implies_g_iterated g2, fun R => (g.f_i_nonzero R).trans ((operator_increases_value g.tofast_growing_structure R).trans ((operator_increases_value g1 R).trans (operator_increases_value g2 R)))⟩ re
    (Q.p_lifts_to_ring (field_structure_lie_algebra_invariant_property o) (complementary_submodule_orthogonality_axiom_bundle_field_properties o) _ g2 (basis_existence_decomposition.matrix_eigenvalue_lattice.at_5 ⟨g1, fun _ => le_rfl⟩)
      (basis_existence_decomposition.separable_minpoly_eigenbounds.field_extension_implies_property_g (basis_existence_decomposition.linear_combination_of_evaluations g1.le) ⟨g1, fun _ => le_rfl⟩ (basis_existence_decomposition.matrix_eigenvalue_lattice.at_5 ⟨g.tofast_growing_structure, fun _ => le_rfl⟩)))
theorem extended_iterate_finite_decomposition (compatible_structure_canonical_family : self_referential_minimal_divisor_alt) (F : ℕ → ℕ) (g : fast_growing_extends_ackermann F) (re : self_referential_property (iterate_99 (iterate_99 (iterate_99 F)))) (constant_real_part_h_lder : self_referential_property (iterate_99 (iterate_99 (iterate_99 (iterate_99 F)))))
    (ok : sufficient_hypotheses_structure (iterate_99 (iterate_99 (iterate_99 (iterate_99 F))))) : iterative_sequence_structure := triple_lift.top (closure_transfer_across_spans o)
  (fast_growing_bounds_algebraic.F.scaled_matrix_bound (of_lb_and o) (implies_axiom_bundle_field_properties_4 o) (field_property_five_instance_axiom_bundle_field_properties o) (torsion_base_equivalence_from o) (diophantine_group_condition_from_structure_axiom_bundle_field_properties o) (automorphic_function_algebra_from_structure o) (function_space_separation_from o) (object_implies_property_b2 o)
    (almost_complex_lattice_automorphic.transcendence_degree.M.lie_algebra_slice_properties (field_structure_lie_algebra_invariant_property o) (field_structure_slice_set_lattice_property o) (field_property_four_instance o) (local_dimension_property_from_structure o) (diag_self o) (auxiliary_main o)))
  (shadowing_orbit_matrix_bounds.action_preserves_membership (implies_axiom_bundle_field_properties_4 o) (subobject_property_three_instance o) (automorphic_function_algebra_from_structure o) (subobject_property_four_instance o) (growth_bound_and_summability_from o) (function_space_separation_from o))
  (jacobian_criterion_structure.property_R_monotone (substructure_chart_polynomial_property_holds o) (matrix_product_vector.theorem_homogeneous_map_transfer_and_scaling (analytic_function_algebra_closure_axiom_bundle_field_properties o) (local_inverse_analytic_property_holds o) (implies_axiom_bundle_field_properties_4 o)) matrix_product_vector.homogeneous_map_transfer_property_unconditional galois_approximation_bounds.neighborhood_property_conclusion galois_approximation_bounds.lift_commute_and_matrix_identity polynomial_aeval_transfer.analytic_lift_with_order_preservation polynomial_aeval_transfer.bounded_vanishing_extends) automorphic_pair_conclusion.co_exp_ad_eq_xi
  (iterate_growth_properties.trace_divisibility_bound (galois_descent_criterion_axiom_bundle_derivations o) (implies_axiom_bundle_field_properties_4 o) (subobject_property_three_instance o) (automorphic_function_algebra_from_structure o) (function_space_separation_from o) degree_bounds_and_linear_dependence.zero_set_degree_bound_degree_bounds_and_linear_dependence (factorization_of_derivative.long_implication_chain_one_conclusion degree_bounds_and_linear_dependence.zero_set_degree_bound_degree_bounds_and_linear_dependence)) compatible_structure_canonical_family
  (automorphic_pair_conclusion.holds_bounded_factorization_and_galois_approximation K.holds_free_lattice_evaluation.K_satisfies_bounded_equivalence_instance K.holds_free_lattice_evaluation.witt_ideal K.holds_free_lattice_evaluation.pair_action_identity K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality) (automorphic_pair_conclusion.swap_sum_components (implies_axiom_bundle_field_properties_4 o) (object_implies_property_b2 o) (subgroup_finiteness_property_base o) (fiber_norm_scaling o) (height_submodule_existence_from_axioms o)) _ ok constant_real_part_h_lder (lt_def_2 o F g re)
end fast_growing_bounds_algebraic.galois_stability_and_bound_framework
