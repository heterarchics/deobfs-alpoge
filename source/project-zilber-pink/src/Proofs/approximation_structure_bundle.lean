import Proofs.congruence_approximation
import Proofs.axiom_bundle_consequences
import Proofs.idempotent_height_bound
import Proofs.frobenius_hypothesis_property
import Proofs.homogeneous_poly_vanishing_3
import Proofs.unit_ball_approximation
import Proofs.diophantine_fraction_bounds

set_option autoImplicit false
namespace diophantine_approximation_bounds_7.J
open almost_complex_lattice_automorphic combined_hypotheses_consequences
theorem J_first_opaque_conclusion (o : axiom_bundle) : fast_growing_bounds_algebraic.irreducible_triple_structure.list_extension_existence :=
  fast_growing_bounds_algebraic.irreducible_triple_structure.iterate_growth_properties.zmod_char_group_homomorphism
theorem J_second_opaque_conclusion (o : axiom_bundle) : fast_growing_bounds_algebraic.irreducible_triple_structure.main_theorem_hypotheses_conjunction_approximation_hypotheses_valuation_definitions :=
  fast_growing_bounds_algebraic.irreducible_triple_structure.iterate_growth_properties.eval_at_o
theorem J_main_approximation_statement (o : axiom_bundle) : fast_growing_bounds_algebraic.irreducible_triple_structure.main_approximation_statement_approximation_hypotheses_valuation_definitions :=
  (J_second_opaque_conclusion o) (def_base_existence_from_structure o) (generic_point_dense_in_prime_variety_holds o) (domain_regularization_property_holds o) (matrix_interpolation_property_from_structure_field_axiom_consequences o)
theorem J_matrix_vanishing_hypotheses (o : axiom_bundle) : fast_growing_bounds_algebraic.irreducible_triple_structure.matrix_vanishing_hypotheses_chain :=
  fast_growing_bounds_algebraic.irreducible_triple_structure.iterate_growth_properties.matrix_vanishing_hypotheses_result
theorem J_zero_set_degree_bound (o : axiom_bundle) : fast_growing_bounds_algebraic.irreducible_triple_structure.schmidt_subspace_theorem_analytic_homogeneous_polynomial_framework :=
  fast_growing_bounds_algebraic.irreducible_triple_structure.diophantine_homogeneous_fraction_bounds.zero_set_degree_bound_degree_bounds_and_linear_dependence
theorem J_matrix_vanishing_implication (o : axiom_bundle) : fast_growing_bounds_algebraic.irreducible_triple_structure.matrix_vanishing_implication :=
  (J_matrix_vanishing_hypotheses o) (domain_regularization_property_holds o) (J_zero_set_degree_bound o)
theorem good_structure_from_state_machine_and_finiteness (o : axiom_bundle) (S : zeta_measure_structure) (n : fast_growing_bounds_algebraic.J.efficient_domain_existence S) : good_structure_congruence_approximation S :=
  ⟨n.2, field_axiom_consequences.prop_n_for_all_structures (implies_property_combined_hypotheses_consequences_2 o) S, analytic (up fast_growing_bounds_algebraic.J.ad_cubic_commute 16 900) (analytic (up (fast_growing_bounds_algebraic.J.multilinear_component_sum n) 16 900) (analytic (up (prop_g_at_index_three_from_structure o) 16 900) (up (existence_result_index14_bound817 o S n) 16 900))),
    up (prop_e_at_degree_six o) 16 900, up (prop_at_two o) 16 900, up (mod13_index801_property o S n) 16 900, up (integral_basis_change_vanishing_at_index_6 o) 16 900,
    up (nonzero_common_vanishing_at_degree_bound_798 o) 16 900, up (common_vanishing_bound_step_13_1 o S n) 16 900, up (common_vanishing_13_12_Z_via o S n) 16 900, up (existence_result_index13_bound1 o) 16 900,
    up (existence_result_14_815_instance o S n) 16 900, fast_growing_bounds_algebraic.analytic_diophantine_approximation.holds_free_lattice_evaluation.opaque_structural_consequence (implies_property_combined_hypotheses_consequences_2 o), prop_26 o, J_first_opaque_conclusion o, J_main_approximation_statement o, J_matrix_vanishing_implication o,
    diophantine_approximation_bound_combined_hypotheses_consequences_2 o, divisibility_property_from o, bounded_degree_property_from_axiom_bundle o, intermediate_field_bound_from_axiom_bundle o, degree_injection_property_from_axiom_bundle o⟩
theorem good_implies_target (h : zeta_frobenius_hypotheses.combined_hypotheses_zeta_frobenius_hypotheses_2) : uniform_bounded_finiteness := (fast_growing_bounds_algebraic.universal_constructible_structure_exists (prop_of ⟨h⟩)).elim fun S n => mid (good_structure_from_state_machine_and_finiteness ⟨h⟩ S n)
end diophantine_approximation_bounds_7.J
