import Proofs.frame_structure_instance
import Proofs.valuation_subring_corollaries
import Proofs.theta_series_analytic_2
import Proofs.fourier_decomposition
import Proofs.diophantine_dependence_transfer

set_option autoImplicit false
namespace approximation_growth_bounds.J
open matrix_quadratic_form_bounds axiom_bundle_derivations

theorem weighted_step_sum : P.analytic_framework_hypotheses := P.M.implies_moderate_growth_and_theta_summability (analytic_sum_exp_series_from_axioms ⟨⟩)
theorem finset_membership_characterization (g M : ℕ) (hM : 0 < M) (T : Finset (separating_model_data g M)) : T ∈ all_valid_partitions_finset g M ↔ number_theoretic_transfer.covering_set_property T :=
  membership_iff_valid_partition.trans (extended_scheme_height_properties.predicate_equivalence_on_covering_set hM T)
theorem alternative_bound_from_bundle_holds : large_radius_conclusion := combined_result conjunction_of_all_analytic_properties.2.2.2.2.2.1 gaussian_sum_period_domain.symplectic_matrix_entry_coefficient_bound

structure composite_structure : Prop where
  top : goal_g
  good : base_data_existence_prop
  property_transfer_e1_to_pade_approximation_main_2 : P.p_henselian_separation_property
  shift_deriv : P.implies_analyticity_conditions
  countable_orbit_implies_algebraic_galois_eigenvalue_adjoint_action : P.implies_polynomial_dependence
  property_theta_series_analytic_framework : P.implies_final_result
  finsupp_of_tuple : property_with_bound
  lie_subalgebra_divisibility_bound_bilinear_form_shift_operator_2 : lie_algebra_divisibility_approximation_growth_bounds_2
  cut : Q.algebraic_dependence_transfer_algebraic_dependence_transfer_2
  eqn : Q.diophantine_finite_zero_set_consequence

theorem property_from_good (o : composite_structure) : reduction_axioms :=
  have c := P.analytic_framework_implies_fourier_decomposition weighted_step_sum
  o.top o.good block_diagonalization_theorem base_case_analytic_bound
    (o.property_theta_series_analytic_framework weighted_step_sum o.property_transfer_e1_to_pade_approximation_main_2 (o.shift_deriv weighted_step_sum c o.property_transfer_e1_to_pade_approximation_main_2 (P.boundedness_of_ratios_implies_composite_bundle weighted_step_sum c P.bilinear_decomposition_holds o.property_transfer_e1_to_pade_approximation_main_2)) (o.countable_orbit_implies_algebraic_galois_eigenvalue_adjoint_action weighted_step_sum c o.property_transfer_e1_to_pade_approximation_main_2)) implies_main_result o.finsupp_of_tuple
    (gaussian_sum_period_domain.frame_with_hypothesis_implies frame_structure_instance o.lie_subalgebra_divisibility_bound_bilinear_form_shift_operator_2) (o.eqn (finite_zero_set_completeness_axiom_bundle_derivations ⟨⟩) o.cut) alternative_bound_from_bundle_holds (gaussian_sum_period_domain.frame_implies frame_structure_instance)

end approximation_growth_bounds.J
