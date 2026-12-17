import Proofs.big_conjunction_hypotheses
import Proofs.closure_under_relation
import Proofs.rho_lift_bracket_identity
import Proofs.countable_submodule_transfer
import Proofs.quotient_subalgebra_separation

set_option autoImplicit false
namespace automorphic_transfer_framework.C
open almost_complex_lattice_automorphic

theorem existence_implies_conjunction (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (from_a : submodule_correspondence_property) (trace_nonneg_from_posdef : local_contractibility) (l1 : dimension_and_lattice_properties) (choice_q_H_pi_bound : analytic_parametrization_property_automorphic_transfer_framework) (m_divisible_by_three : analytic_continuation_property_automorphic_transfer_framework_2) (compact_intersection_finiteness_instance : compact_intersection_finiteness) (iterated_power_tower_bounded_height_finiteness : polynomial_step_bound) (slice_by_index : finite_set_linear_traversal)
    (weighted_matrix_sum : rank_comparison_and_fiber_condition) (w_is_grade_zero : countable_cover_property) (emb : embedding_existence_automorphic_transfer_framework) (dom : weight_inclusion) (aut : structural_axioms) (analytic_implies_invariance_instance : separation_and_eigenvalue_conditions) (grp : ring_structure_axiom) (measurable_set_inclusion_from_theta_theta_operator_algebra_3 : theta_function_space_inclusion) (weight_ker_subgroup : gamma_function_space_inclusion) (mod : property_existence_and_separation) (alg : property_dimension_bound)
    (S : zeta_measure_structure) (sp : def_spec_with_algebraic_point S) (variable_radius_two : property_finiteness S) (zp : main_subgroup_property) : def_main_conjecture ∧ def_maximal_existence ∧ def_density_implication :=
  big_conjunction_under_full_hypotheses a x y trace_nonneg_from_posdef l1 w_is_grade_zero emb dom aut analytic_implies_invariance_instance grp measurable_set_inclusion_from_theta_theta_operator_algebra_3 weight_ker_subgroup mod alg (main_rank_bound.bijection_correspondence_property_holds a)
    (Sc.closure_under_relation_from_many_hypotheses a x (analytic_coordinate_subalgebra.map_to_V a) from_a trace_nonneg_from_posdef compact_intersection_finiteness_instance weighted_matrix_sum alg aut grp (linear_map_determinant_properties.den a x aut) (linear_map_determinant_properties.property_linear_map_determinant_properties_2 a x aut) (linear_map_determinant_properties.imaginary_part_invariance a aut) analytic_implies_invariance_instance emb) S
    (T.opaque_main_implication_from_hypotheses a x y choice_q_H_pi_bound trace_nonneg_from_posdef l1 m_divisible_by_three iterated_power_tower_bounded_height_finiteness slice_by_index mod weighted_matrix_sum alg w_is_grade_zero S sp variable_radius_two) zp

end automorphic_transfer_framework.C
