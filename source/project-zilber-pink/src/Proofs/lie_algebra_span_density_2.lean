import Proofs.lie_algebra_span_density
import Proofs.polynomial_zero_set_decomposition
import Proofs.iterated_ackermann_bounds
import Proofs.denominator_approximation
import Proofs.matrix_injectivity_field_extension

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.Q
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic.J fast_growing_bounds_algebraic.K

theorem main_construction_result_lie_algebra_span_density (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : almost_complex_lattice_automorphic.F.gram_matrix_determinant) (sp : transfer_structure_congruence.step_2_commutator_property) (fr : good_tuple_structure_polynomial_representation_and_determinant_solvers.realization_and_frame_condition) (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (ch : good_tuple_structure_polynomial_representation_and_determinant_solvers.domain_topology_conditions) (nu : good_tuple_structure_polynomial_representation_and_determinant_solvers.ackermann_growth_bounds_3) (embed_to_r_vector : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_form_invariance_equiv)
    (theta_specialization : good_tuple_structure_polynomial_representation_and_determinant_solvers.analytic_torsor_property) (main_bounded_result : approximate_eigenvector_condition) (subgroup_finiteness_property_base : B.efficient_domain_existence) (n1 : matrix_quadratic_form_bounds.F.height_bound_implications) (submatrix_2 : fast_growing_bounds_algebraic.F.spec_condition_for_adjoined) (fa : fast_growing_bounds_algebraic.F.reduction_exists) (F : ℕ → ℕ) (g : fast_growing_extends_ackermann F)
    (re : self_referential_property (iterate_99 (iterate_99 (iterate_99 F)))) (ok : sufficient_hypotheses_structure (iterate_99 (iterate_99 (iterate_99 (iterate_99 F))))) : existence_of_theta_zeta_configuration :=
  have g1 := g_implies_g_iterated g.tofast_growing_structure
  have g2 := g_implies_g_iterated g1
  have eta2_over_eta3_cubed : fast_growing_extends_ackermann (iterate_99 (iterate_99 (iterate_99 F))) := ⟨g_implies_g_iterated g2, fun R => (g.f_i_nonzero R).trans ((operator_increases_value g.tofast_growing_structure R).trans ((operator_increases_value g1 R).trans (operator_increases_value g2 R)))⟩
  fast_growing_bounds_algebraic.F.iterated_tower_bounds.conjunction_of_six_properties_iterated_tower_bounds submatrix_2 fa (swap_sum_components lv theta_specialization subgroup_finiteness_property_base n1) _ ok (fast_growing_bounds_algebraic.F.quantitative_property_from_growth lv fr ho ch nu embed_to_r_vector holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality holds_free_lattice_evaluation.pair_action_identity (holds_free_lattice_evaluation.to_mvpolynomial ℂ) holds_free_lattice_evaluation.witt_ideal _ eta2_over_eta3_cubed)
    (lt_def_2 lv theta_specialization subgroup_finiteness_property_base main_bounded_result embed_to_r_vector _ eta2_over_eta3_cubed re (p_lifts_to_ring le_H_plus_one_times_pi sp _ g2 (basis_existence_decomposition.matrix_eigenvalue_lattice.at_5 ⟨g1, fun _ => le_rfl⟩)
      (basis_existence_decomposition.separable_minpoly_eigenbounds.field_extension_implies_property_g (basis_existence_decomposition.linear_combination_of_evaluations g1.le) ⟨g1, fun _ => le_rfl⟩ (basis_existence_decomposition.matrix_eigenvalue_lattice.at_5 ⟨g.tofast_growing_structure, fun _ => le_rfl⟩))))

end fast_growing_bounds_algebraic.Q
