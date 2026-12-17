import Proofs.frame_structure_instance
import Proofs.valuation_subring_corollaries
import Proofs.theta_series_analytic_2
import Proofs.fourier_decomposition
import Proofs.diophantine_dependence_transfer

set_option autoImplicit false
namespace approximation_growth_bounds.J
open matrix_quadratic_form_bounds axiom_bundle_derivations

theorem weighted_step_sum : P.analytic_framework_hypotheses := P.M.implies_moderate_growth_and_theta_summability (analytic_sum_exp_series_from_axioms ⟨⟩)
theorem finset_membership_characterization (g M : ℕ) (hM : 0 < M) (T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)) : T ∈ all_valid_partitions_finset g M ↔ number_theoretic_transfer.covering_set_property T :=
  membership_iff_valid_partition.trans (extended_scheme_height_properties.predicate_equivalence_on_covering_set hM T)
theorem alternative_bound_from_bundle_holds : alternative_bound_from_bundle := combined_result conjunction_of_all_analytic_properties.2.2.2.2.2.1 matrix_bound_from_data.symplectic_matrix_entry_coefficient_bound

structure lie_lattice_structured_proposition : Prop where
  top : final_contradiction
  good : base_data_existence_prop
  property_transfer_e1_to_pade_approximation_main_2 : P.nondegeneracy_and_determinant_conditions_theta_series_analytic_framework
  shift_deriv : P.implies_analyticity_conditions
  hahn_series_algebra_map_rational : P.implies_polynomial_dependence
  property_theta_series_analytic_framework : P.implies_final_result
  homogeneous_independent_count_bound : property_with_bound
  lie_subalgebra_divisibility_bound_bilinear_form_shift_operator_2 : lie_algebra_divisibility_approximation_growth_bounds_2
  cut : Q.algebraic_dependence_transfer_algebraic_dependence_transfer_2
  eqn : Q.diophantine_finite_zero_set_consequence

theorem property_from_good (o : lie_lattice_structured_proposition) : reduction_axioms :=
  have c := P.linear_combination_polynomials weighted_step_sum
  o.top o.good block_diagonalization_theorem base_case_analytic_bound
    (o.property_theta_series_analytic_framework weighted_step_sum o.property_transfer_e1_to_pade_approximation_main_2 (o.shift_deriv weighted_step_sum c o.property_transfer_e1_to_pade_approximation_main_2 (P.implies_boundedness_of_ratios_theta_series_analytic_framework_3 weighted_step_sum c P.bilinear_decomposition_holds o.property_transfer_e1_to_pade_approximation_main_2)) (o.hahn_series_algebra_map_rational weighted_step_sum c o.property_transfer_e1_to_pade_approximation_main_2)) implies_main_result o.homogeneous_independent_count_bound
    (matrix_bound_from_data.frame_with_hypothesis_implies frame_structure_instance o.lie_subalgebra_divisibility_bound_bilinear_form_shift_operator_2) (o.eqn (finite_zero_set_completeness_axiom_bundle_derivations ⟨⟩) o.cut) alternative_bound_from_bundle_holds (matrix_bound_from_data.frame_implies frame_structure_instance)

end approximation_growth_bounds.J
