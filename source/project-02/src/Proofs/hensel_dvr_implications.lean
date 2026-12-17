import Proofs.hensel_lift_criterion

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
open integral_covering_and_lifting.coefficient_bundle

def log_height_nat_bounds : Prop := bounded_integral_presentation → determinant_ideal_condition → homogeneous_polynomials

def growth_condition_quadratic_plus_monotone : Prop := gradient_vanishing_mod_ideal → simple_derivative_bound

def gradient_vanishing_implies_residue_nondegeneracy : Prop := gradient_vanishing_mod_ideal → counting_bound_axioms

def gradient_vanishing_implies_integrality_over_dvr : Prop := gradient_vanishing_mod_ideal → integrality_resultants

def alg_closed_implies_area_formula : Prop := bounded_integral_presentation → holomorphic_polynomial_eval

def prop_a_implies_b_implies_c_diophantine_approximation_main_7 : Prop := bounded_integral_presentation → holomorphic_polynomial_eval → laurent_series_analysis

def pair_step_bound_implies_hensel_subalgebra : Prop := pair_with_step_bound → hensel_laurent_derivatives

def hensel_subalgebra_implies_local_normalization_diophantine_approximation_main_7_3 : Prop := hensel_laurent_derivatives → local_normalization

def localization_and_integral_closure : Prop := bounded_integral_presentation → kernel_intersection_bound

def prop_w_implies_v_implies_v2 : Prop := hensel_laurent_derivatives → kernel_intersection_bound → hahn_series_homogeneous

def prop_v_implies_v2_implies_w : Prop := pair_with_step_bound → hahn_series_homogeneous → height_bound_transcendence

def five_hypotheses_implies_integral_closure_clearing : Prop := pair_with_step_bound → hensel_laurent_derivatives → kernel_intersection_bound → height_bound_transcendence → integral_closure_and_clearing_denominators

def pair_with_step_bound_implies_smoothness_of_discriminant : Prop := pair_with_step_bound → hahn_series_splitting

def prop_v_implies_implies : Prop := pair_with_step_bound → hahn_series_splitting → main_statement_prop

def prop_v_implies_implies_diophantine_approximation_main_7_3 : Prop := pair_with_step_bound → main_statement_prop → finitely_many_exceptional_places

def eight_hypotheses_implies_extended_curve_data : Prop := pair_with_step_bound → hensel_laurent_derivatives → local_normalization → height_bound_transcendence → integral_closure_and_clearing_denominators → hahn_series_splitting → main_statement_prop →
    extended_curve_data

def nine_hypotheses_implies_bound_propagation : Prop := adelic_structure.log_height_multiplicativity_conjecture_discriminant_height_main_2 → adelic_structure.conductor_properties_conjecture → homogeneous_polynomials → simple_derivative_bound → counting_bound_axioms →
    integrality_resultants → laurent_series_analysis → extended_curve_data → bound_propagation_property

def bound_propagation_implies_dominated_function_transfer : Prop := bound_propagation_property → constructible_set_conclusion_bundle

structure valuation_subring_axioms : Prop where
  kernel_relation_in_quotient : bounded_integral_presentation
  bezout_ideal_power_membership_weighted_homogeneity_frobenius_app : determinant_ideal_condition
  discriminant : log_height_nat_bounds
  lattice_reduction_bound_integral_section_main : gradient_vanishing_mod_ideal
  growth_condition_mono : growth_condition_quadratic_plus_monotone
  nodal : gradient_vanishing_implies_residue_nondegeneracy
  grad_vanishing_implies_integrality : gradient_vanishing_implies_integrality_over_dvr
  change_of_variables_partition : alg_closed_implies_area_formula
  approx_main_impl : prop_a_implies_b_implies_c_diophantine_approximation_main_7
  pair_step_hensel : pair_step_bound_implies_hensel_subalgebra
  position : hensel_subalgebra_implies_local_normalization_diophantine_approximation_main_7_3
  kernel : localization_and_integral_closure
  cech : prop_w_implies_v_implies_v2
  implies_valuation_transcendence : prop_v_implies_v2_implies_w
  integral_closure_clearing : five_hypotheses_implies_integral_closure_clearing
  smooth_discriminant : pair_with_step_bound_implies_smoothness_of_discriminant
  number_field_subalgebra_property_holds : prop_v_implies_implies
  uniform_boundedness_holds : prop_v_implies_implies_diophantine_approximation_main_7_3
  pointed : eight_hypotheses_implies_extended_curve_data
  nine_hypotheses_implies_bound_propagation_2 : nine_hypotheses_implies_bound_propagation
  extend_nnreal_function : bound_propagation_implies_dominated_function_transfer

theorem valuation_subring_axioms.top (s : valuation_subring_axioms)
    (log_height_prop : adelic_structure.log_height_multiplicativity_conjecture_discriminant_height_main_2)
    (h_conductor_props : adelic_structure.conductor_properties_conjecture)
    (cells : pair_with_step_bound) : constructible_set_conclusion_bundle ∧ finitely_many_exceptional_places := by
  have kernel_relation_in_quotient : bounded_integral_presentation := s.kernel_relation_in_quotient
  have bezout_ideal_power_membership_weighted_homogeneity_frobenius_app : determinant_ideal_condition := s.bezout_ideal_power_membership_weighted_homogeneity_frobenius_app
  have discriminant : homogeneous_polynomials := s.discriminant kernel_relation_in_quotient bezout_ideal_power_membership_weighted_homogeneity_frobenius_app
  have lattice_reduction_bound_integral_section_main : gradient_vanishing_mod_ideal := s.lattice_reduction_bound_integral_section_main
  have growth_condition_mono : simple_derivative_bound := s.growth_condition_mono lattice_reduction_bound_integral_section_main
  have nodal : counting_bound_axioms := s.nodal lattice_reduction_bound_integral_section_main
  have grad_vanishing_implies_integrality : integrality_resultants := s.grad_vanishing_implies_integrality lattice_reduction_bound_integral_section_main
  have change_of_variables_partition : holomorphic_polynomial_eval := s.change_of_variables_partition kernel_relation_in_quotient
  have approx_main_impl : laurent_series_analysis := s.approx_main_impl kernel_relation_in_quotient change_of_variables_partition
  have pair_step_hensel : hensel_laurent_derivatives := s.pair_step_hensel cells
  have position : local_normalization := s.position pair_step_hensel
  have kernel : kernel_intersection_bound := s.kernel kernel_relation_in_quotient
  have cech : hahn_series_homogeneous := s.cech pair_step_hensel kernel
  have implies_valuation_transcendence : height_bound_transcendence := s.implies_valuation_transcendence cells cech
  have integral_closure_clearing : integral_closure_and_clearing_denominators := s.integral_closure_clearing
    cells pair_step_hensel kernel implies_valuation_transcendence
  have smooth_discriminant : hahn_series_splitting := s.smooth_discriminant cells
  have number_field_subalgebra_property_holds : main_statement_prop := s.number_field_subalgebra_property_holds cells smooth_discriminant
  have uniform_boundedness_holds : finitely_many_exceptional_places := s.uniform_boundedness_holds cells number_field_subalgebra_property_holds
  have pointed : extended_curve_data := s.pointed
    cells pair_step_hensel position implies_valuation_transcendence integral_closure_clearing smooth_discriminant number_field_subalgebra_property_holds
  have nine_hypotheses_implies_bound_propagation_2 : bound_propagation_property := s.nine_hypotheses_implies_bound_propagation_2
    log_height_prop h_conductor_props discriminant growth_condition_mono nodal grad_vanishing_implies_integrality approx_main_impl pointed
  have extend_nnreal_function : constructible_set_conclusion_bundle := s.extend_nnreal_function nine_hypotheses_implies_bound_propagation_2
  exact ⟨extend_nnreal_function, uniform_boundedness_holds⟩

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
