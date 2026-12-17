import Proofs.derivation_quadratic_form
import Proofs.bounded_integral_coefficients

namespace derivation_frame_existence

structure auxiliary_prop_structure : Prop where
  finite_cover_val_subring : finite_cover_valuation_subring
  log_deriv_decomp : logarithmic_derivative_decomposition
  h_height_specialization : height_bound_algebraic_independent_specialization_derivation_frame_existence_3
  derivation_stabilizing_submodule : existence_of_good_subalgebras
  valuation_bound_derivation : valuation_bound_with_derivations_derivation_frame_existence

structure main_axiom_structure : Prop where
  nullstellensatz_exists : nullstellensatz_certificates_exist
  operational_identities : subst_operational_identities
  h_subst_implies_integral : subst_operational_identities → integral_model_coefficient_characterization
  derivation_axioms_2 : derivation_axioms
  E_element_sum_zero : filter_structure_shift_lift_convexity
  h_support_condition : subst_operational_identities → nonvanishing_transformation_degree_ge_3
  lift : Lift
  implies_unimodular_subst : subst_operational_identities → nonvanishing_transformation_degree_ge_3 → Lift → valuation_reduction
  covering_slice : subst_operational_identities → derivation_coefficient_control
  base : subst_operational_identities → derivation_axioms → valuation_reduction → derivation_coefficient_control → Base
  desc : derivation_axioms → reducible_to_good_system
  global_frame : reducible_to_good_system → global_frame_existence_property
  flow : local_extension_map
  gram_det_props : gram_determinant_properties
  positive : subst_operational_identities → gram_determinant_properties → derivation_independence_property
  gl_invariance : subst_operational_identities → derivation_form_gl_invariance
  derivation_coeff_bound : gram_determinant_properties → derivation_coefficient_bound_derivation_frame_existence
  log_product_decomposition_log_height_infinite_place_bound : subst_operational_identities → local_extension_map → derivation_localization_bound
  valuation_bound_main_statement_holds : nullstellensatz_certificates_exist → subst_operational_identities → gram_determinant_properties → derivation_localization_bound → exterior_power_derivations
  h_preservation : nullstellensatz_certificates_exist → subst_operational_identities → preservation_of_algebraic_independence
  core : height_bounds_and_homogenization → nullstellensatz_certificates_exist → subst_operational_identities → integral_model_coefficient_characterization → derivation_axioms → filter_structure_shift_lift_convexity → derivation_independence_property → derivation_form_gl_invariance → derivation_coefficient_bound_derivation_frame_existence →
    exterior_power_derivations → preservation_of_algebraic_independence → existence_of_good_subalgebras → valuation_bound_with_derivations_derivation_frame_existence → Core
  variant_with_algebraic_independence_2 : nullstellensatz_certificates_exist → subst_operational_identities → integral_model_coefficient_characterization → derivation_axioms → Core → variant_with_algebraic_independence
  consistent_selection_sum : nullstellensatz_certificates_exist → subst_operational_identities → integral_model_coefficient_characterization → valuation_reduction → derivation_coefficient_control → finite_cover_valuation_subring → reduction_to_finite_valuation_sets
  transcendence_degree_valuation_existence_holds : subst_operational_identities → derivation_axioms → derivation_coefficient_control → Base → global_frame_existence_property → logarithmic_derivative_decomposition → variant_with_algebraic_independence → reduction_to_finite_valuation_sets → main_frame_existence_theorem
  lift_to_QD : ultraproduct_transfer_framework
  valuation_facts : valuation_theoretic_facts
  height_bound_14 : height_bound_properties_derivation_frame_existence
  height_bound_expression_valuation_height_bounds_5 : algebraic_dependence_height_bound_derivation_frame_existence
  eval_poly_ring_hom : subst_operational_identities → ultraproduct_transfer_framework → height_bound_properties_derivation_frame_existence → algebraic_dependence_height_bound_derivation_frame_existence → bivariate_eval_subalgebra
  h_degree_at_least_three : nullstellensatz_certificates_exist → subst_operational_identities → integral_model_coefficient_characterization → main_frame_existence_theorem → height_bound_algebraic_independent_specialization_derivation_frame_existence_3 → height_bound_properties_derivation_frame_existence → bivariate_eval_subalgebra → degree_at_least_three_specialization_property
  holds_commutation_under_algebra_map : degree_at_least_three_specialization_property → main_structure_unitary_approximation_setup
  prop_f_instance : nullstellensatz_certificates_exist → subst_operational_identities → valuation_theoretic_facts → scaling_to_integral_coefficients
  valuation_substitution_prop : subst_operational_identities → valuation_substitution_properties
  norm_bounds : subst_operational_identities → complex_substitution_norm_bounds
  reduced : hermite_reduction_conditions
  traceDual : valuation_theoretic_facts → trace_span_decomposition
  trace_bnd_implies_norm_bnd : trace_bounded_implies_norm_bounded_derivation_frame_existence_3
  dualBasis : hermite_reduction_conditions → derivations_existence_statement
  reduce_to_single_pivot : valuation_theoretic_facts → derivations_existence_statement → trace_span_decomposition → trace_bounded_implies_norm_bounded_derivation_frame_existence_3 → dual_extension_main_theorem
  h_bounded_degree_galois : bounded_degree_galois_closure
  glue : field_structure_main_convergence
  height_poly_eval : finite_generation_integral_matrices
  polynomial_bound_implies_main : subst_operational_identities → valuation_theoretic_facts → height_bound_properties_derivation_frame_existence → scaling_to_integral_coefficients → valuation_substitution_properties → complex_substitution_norm_bounds → dual_extension_main_theorem → bounded_degree_galois_closure → main_structure_unitary_approximation_setup → filtered_submodule_main_theorem
  computable_height_bound_for_transformed_polynomials : subst_operational_identities → valuation_theoretic_facts → height_bound_properties_derivation_frame_existence → filtered_submodule_main_theorem → computable_height_bound_exists_computable_height_bounds_4
  computable_integer_coefficient_bound_under_jacobian : subst_operational_identities → valuation_theoretic_facts → scaling_to_integral_coefficients → valuation_substitution_properties → complex_substitution_norm_bounds → hermite_reduction_conditions → filtered_submodule_main_theorem → computable_integer_coefficient_bound_exists_computable_height_bounds_4
  finiteness : subst_operational_identities → valuation_theoretic_facts → scaling_to_integral_coefficients → valuation_substitution_properties → finite_generation_integral_matrices → filtered_submodule_main_theorem → finite_witness_bounded_limit
  explicit_height_bound_theorem : nullstellensatz_certificates_exist → subst_operational_identities → integral_model_coefficient_characterization → valuation_theoretic_facts → height_bound_properties_derivation_frame_existence → field_structure_main_convergence → filtered_submodule_main_theorem → height_bound_theorem
  finite_set_covers_transformed_polynomials : height_bound_theorem → computable_enumeration_number_fields

theorem main_result_derivation_frame_existence (hm : height_bounds_and_homogenization) (l : main_axiom_structure) (x : auxiliary_prop_structure) : main_frame_existence_theorem :=
  have pointwise_subset_of_family_eq := l.operational_identities
  have gi := l.h_subst_implies_integral pointwise_subset_of_family_eq
  have pointwise_eq_of_set_family := l.implies_unimodular_subst pointwise_subset_of_family_eq (l.h_support_condition pointwise_subset_of_family_eq) l.lift
  have sl := l.covering_slice pointwise_subset_of_family_eq
  have co := l.core hm l.nullstellensatz_exists pointwise_subset_of_family_eq gi l.derivation_axioms_2 l.E_element_sum_zero (l.positive pointwise_subset_of_family_eq l.gram_det_props) (l.gl_invariance pointwise_subset_of_family_eq)
    (l.derivation_coeff_bound l.gram_det_props) (l.valuation_bound_main_statement_holds l.nullstellensatz_exists pointwise_subset_of_family_eq l.gram_det_props (l.log_product_decomposition_log_height_infinite_place_bound pointwise_subset_of_family_eq l.flow))
    (l.h_preservation l.nullstellensatz_exists pointwise_subset_of_family_eq) x.derivation_stabilizing_submodule x.valuation_bound_derivation
  l.transcendence_degree_valuation_existence_holds pointwise_subset_of_family_eq l.derivation_axioms_2 sl (l.base pointwise_subset_of_family_eq l.derivation_axioms_2 pointwise_eq_of_set_family sl) (l.global_frame (l.desc l.derivation_axioms_2)) x.log_deriv_decomp
    (l.variant_with_algebraic_independence_2 l.nullstellensatz_exists pointwise_subset_of_family_eq gi l.derivation_axioms_2 co) (l.consistent_selection_sum l.nullstellensatz_exists pointwise_subset_of_family_eq gi pointwise_eq_of_set_family sl x.finite_cover_val_subring)

theorem main_composite_bound (hm : height_bounds_and_homogenization) (l : main_axiom_structure) (x : auxiliary_prop_structure) :
    finite_witness_bounded_limit ∧ computable_height_bound_exists_computable_height_bounds_4 ∧ computable_integer_coefficient_bound_exists_computable_height_bounds_4 ∧ height_bound_theorem ∧ computable_enumeration_number_fields :=
  have pointwise_subset_of_family_eq := l.operational_identities
  have gi := l.h_subst_implies_integral pointwise_subset_of_family_eq
  have ge := l.holds_commutation_under_algebra_map (l.h_degree_at_least_three l.nullstellensatz_exists pointwise_subset_of_family_eq gi (main_result_derivation_frame_existence hm l x) x.h_height_specialization l.height_bound_14
    (l.eval_poly_ring_hom pointwise_subset_of_family_eq l.lift_to_QD l.height_bound_14 l.height_bound_expression_valuation_height_bounds_5))
  have ta := l.prop_f_instance l.nullstellensatz_exists pointwise_subset_of_family_eq l.valuation_facts
  have upper_half_digit := l.polynomial_bound_implies_main pointwise_subset_of_family_eq l.valuation_facts l.height_bound_14 ta (l.valuation_substitution_prop pointwise_subset_of_family_eq) (l.norm_bounds pointwise_subset_of_family_eq)
    (l.reduce_to_single_pivot l.valuation_facts (l.dualBasis l.reduced) (l.traceDual l.valuation_facts) l.trace_bnd_implies_norm_bnd) l.h_bounded_degree_galois ge
  have sz := l.explicit_height_bound_theorem l.nullstellensatz_exists pointwise_subset_of_family_eq gi l.valuation_facts l.height_bound_14 l.glue upper_half_digit
  ⟨l.finiteness pointwise_subset_of_family_eq l.valuation_facts ta (l.valuation_substitution_prop pointwise_subset_of_family_eq) l.height_poly_eval upper_half_digit, l.computable_height_bound_for_transformed_polynomials pointwise_subset_of_family_eq l.valuation_facts l.height_bound_14 upper_half_digit,
    l.computable_integer_coefficient_bound_under_jacobian pointwise_subset_of_family_eq l.valuation_facts ta (l.valuation_substitution_prop pointwise_subset_of_family_eq) (l.norm_bounds pointwise_subset_of_family_eq) l.reduced upper_half_digit, sz, l.finite_set_covers_transformed_polynomials sz⟩

end derivation_frame_existence
