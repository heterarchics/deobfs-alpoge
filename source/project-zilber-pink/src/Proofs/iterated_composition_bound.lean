import Proofs.composite_hypothesis_bundle
import Proofs.integral_element_bounds
import Proofs.proportional_vector_bounds
import Proofs.matrix_rational_approximation_bounds
import Proofs.bounded_degree_poly_eval
import Proofs.complex_ball_norm_bounds
import Proofs.ackermann_growth_bounds_4

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.Z.holds_free_lattice_evaluation
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.Z
theorem weight_function_sieve_bilinear_intersection_axioms (o : partial_hypotheses_bundle) : degree_bound_from_log_prime := have i := (fast_growing_bounds_algebraic.K.is_ad_invariant.witt_ideal K.holds_free_lattice_evaluation.is_K K.holds_free_lattice_evaluation.pair_action_identity K.holds_free_lattice_evaluation.bounded_field_operations_property_holds K.holds_free_lattice_evaluation.K_satisfies_bounded_equivalence_instance K.holds_free_lattice_evaluation.main_K_tensor_ranking_instance)
  has_poly_coeff_bound_zero o i (fun y => analytic_root_selection.main_result_placeholder_bounded_degree_poly_eval y i K.holds_free_lattice_evaluation.is_K K.holds_free_lattice_evaluation.K_satisfies_bounded_equivalence_instance) (integral_element_bounds.main_result_reduced_hypotheses_integral_element_bounds o.h0 o.f1 o.p1 o.two_pow_le_ack_three) field_extension_existence.group_property_G (field_extension_existence.char_p_lifting (OpSubgroupStructure.fderiv_re_eq_mul_re o.cn o.matrix_entry_bound_conjTranspose almost_complex_lattice_automorphic.Z.A.den almost_complex_lattice_automorphic.Z.A.evaluation_norm_bound))
theorem fin {F : ℕ → ℕ} (g : fast_growing_structure F) (r : fast_growing_bounds_algebraic.self_referential_property F) (s : diophantine_approximation_and_covering.determinant_action_invariance F) : exists_torsion_bound (iterate_99 (iterate_99 F)) := submodule_join_and_sequence.finite_dim_intermediate_field _ (N.g_implies_g_iterated g) (submodule_join_and_sequence.functor_preserves_divisibility_main F g r s)
theorem iterated_triple_composition_bound (o : partial_hypotheses_bundle) {F : ℕ → ℕ} {S : zeta_measure_structure} (g : fast_growing_structure F) (n : uniform_filtration_lift_structure F S) (r : fast_growing_bounds_algebraic.self_referential_property F) (c : diophantine_approximation_and_covering.image_density_property F) (t : diophantine_approximation_and_covering.domain_topology_conditions F) (m : diophantine_approximation_and_covering.prop_holds_diophantine_approximation_and_covering_11 F)
    (p : diophantine_approximation_and_covering.polynomial_growth_in_theta F S) (d : diophantine_approximation_and_covering.iterative_auxiliary_existence F S) (q : diophantine_approximation_and_covering.local_analytic_chart_bound F S) (f : exists_torsion_bound F) : height_growth_for_collection (iterate_99 (one_le_pow_2 (iterate_99 (iterate_99 F)))) S :=
  diophantine_coboundary_action.iterated_triple_composition_bound (weight_function_sieve_bilinear_intersection_axioms o) _ S (N.g_implies_g_iterated g) (diophantine_coboundary_action.compact_in_large_ball F S g n r c t m p d q f)
end fast_growing_bounds_algebraic.Z.holds_free_lattice_evaluation
