import Proofs.divisibility_uniform_bound
import Proofs.measure_dimension_bound
import Proofs.ackermann_bound_monotonicity
import Proofs.block_diagonal_matrix
import Proofs.slice_dimension_bound
import Proofs.fiber_subalgebra_lie
import Proofs.fixed_point_implies
import Proofs.covering_bound_nonvanishing
import Proofs.homogeneous_polynomial_nonvanishing
import Proofs.submodule_span_power_growth
import Proofs.zilber_pink_final
import Proofs.group_action_height_bounds_2
import Proofs.homogeneous_polynomial_counting
import Proofs.homogeneous_poly_lift_coefficients
import Proofs.homogenize_polynomial_ideal
import Proofs.subvariety_growth_bounds

set_option autoImplicit false
namespace approximation_growth_bounds.combined_six_hypotheses_bundle
open matrix_quadratic_form_bounds axiom_bundle_derivations

theorem subgroup_witness_condition_instance : X.subgroup_witness_condition := X.subgroup_witness_condition_from_hypotheses of_lb_and main_conjecture_statement_holds_approximation_growth_bounds approximation_growth_bounds.good_implies_target

theorem property_theta_series_analytic_framework : main_implication_approximation_growth_bounds :=
  have c := P.analytic_framework_implies_fourier_decomposition J.weighted_step_sum
  def_complement_element.property_theta_series_analytic_framework J.weighted_step_sum def_complement_element.property_transfer_e1_to_pade_approximation_main_2 (def_complement_element.shift_deriv J.weighted_step_sum c def_complement_element.property_transfer_e1_to_pade_approximation_main_2 (P.boundedness_of_ratios_implies_composite_bundle J.weighted_step_sum c P.bilinear_decomposition_holds def_complement_element.property_transfer_e1_to_pade_approximation_main_2)) (def_complement_element.countable_orbit_implies_algebraic_galois_eigenvalue_adjoint_action J.weighted_step_sum c def_complement_element.property_transfer_e1_to_pade_approximation_main_2)

theorem uniform_bound_implies_growth_holds : uniform_bounded_finiteness :=
  have b := U.product_structure_property.fromBlocks_2 (derive_symplectic_action_axiom ⟨⟩)
  have g := U.adjoin_closure_property.f_implies_property of_lb_and b
  have l := U.subring_containment_property.of_exists_and_bound of_lb_and (prop_holds_axiom_bundle_derivations_3 ⟨⟩) (prop_holds_axiom_bundle_derivations_4 ⟨⟩) (prop_holds_axiom_bundle_derivations_6 ⟨⟩) (prop_holds_axiom_bundle_derivations_7 ⟨⟩) U.zilber_pink_proof.zilber_pink_proved
  U.top
    (U.degree_growth_transfer.main_result_homogeneous_polynomial_nonvanishing of_lb_and (prop_8 ⟨⟩) b (U.ultrafilter_limit_structure_probabilistic_independence_bounds_3.down_lemma (prop_6_2 ⟨⟩) (prop_9_2 ⟨⟩) (prop_11_axiom_bundle_derivations ⟨⟩) (prop_13_axiom_bundle_derivations ⟨⟩) b)
      (U.fiber_subalgebra_lie.squared_preservation of_lb_and (prop_6_2 ⟨⟩) (prop_8 ⟨⟩) b) g
      (U.dependence_transfer_lemma.separating_extension (field_prop_2_threshold_at_least_one_from_axioms ⟨⟩) (field_prop_3_main_conclusion_with_hypotheses_from_axioms ⟨⟩) (field_prop_4_dimension_equals_height_from_axioms ⟨⟩) (prop_12_adjoin_divisibility_from_axioms ⟨⟩)))
    l (U.auxiliary_system_transfer.rel_from_commuting_products of_lb_and b g U.algebraic_group_decomposition.to_onnf_abbrev U.zilber_pink_proof.zilber_pink_proved)
    (U.approximation_descent.of_exists_and_bound of_lb_and (prop_holds_axiom_bundle_derivations_3 ⟨⟩) (prop_holds_axiom_bundle_derivations_4 ⟨⟩) (prop_holds_axiom_bundle_derivations_6 ⟨⟩) (prop_holds_axiom_bundle_derivations_7 ⟨⟩) U.algebraic_group_decomposition.to_onnf_abbrev U.zilber_pink_proof.zilber_pink_proved l) (U.iterate_covering_property.main_convergence_proved J.finset_membership_characterization of_lb_and)
    (U.main_conclusion_subvariety_transcendence_framework of_lb_and J.finset_membership_characterization main_conjecture_statement_holds_approximation_growth_bounds base_case_analytic_bound property_theta_series_analytic_framework implies_main_result def_complement_element.finsupp_of_tuple (gaussian_sum_period_domain.frame_with_hypothesis_implies J.frame_structure_instance lie_algebra_divisibility_approximation_growth_bounds_3)
      (def_complement_element.eqn (finite_zero_set_completeness_axiom_bundle_derivations ⟨⟩) def_complement_element.cut) J.alternative_bound_from_bundle_holds (gaussian_sum_period_domain.frame_implies J.frame_structure_instance))

end approximation_growth_bounds.combined_six_hypotheses_bundle
