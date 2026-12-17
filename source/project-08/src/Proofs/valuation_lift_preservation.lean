module
public import Proofs.matrix_block_valuation_bounds
public import Proofs.matrix_factorization_lift
public import Proofs.nullstellensatz_det_bounds
public import Proofs.product_formula_bound
public import Proofs.derivation_approximation_lift
public import Proofs.nullstellensatz_height_lift
public import Proofs.nullstellensatz_lift
public import Proofs.evaluation_divisibility
public import Proofs.mv_poly_coeff_bounds
public import Proofs.integrality_degree_monotone
public import Proofs.height_rational_combination
public import Proofs.bounded_dependence_coefficients
public import Proofs.derivation_span_transfer_2
public import Proofs.approximation_degree_monotone
public import Proofs.height_bound_monotonicity_3

@[expose] public section

namespace bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois.lift_preservation_proofs

theorem lift_implies_matrix_decomposition_holds : lift_implies_matrix_decomposition_property := lift_implies_matrix_decomposition

theorem lift_implies_determinant_bounds_holds : lift_implies_determinant_bounds := nullstellensatz_main

theorem product_formula_implies_finite_support_log_sum_lift_preservation_proofs : product_formula_implies_finite_support_log_bound := valuation_section_main_result

theorem lift_preservation_a_holds : lift_preserves_derivation_span_characterization := lift_preservation_main_result_nullstellensatz_lift_framework

theorem lift_preservation_b_holds : prop_lift_preservation_b := lift_preservation_b

theorem main_prop_implication_b : derivation_lie_algebra := derivation_span_preservation_implication

theorem lift_preservation_c_holds : prop_lift_preservation_c := lift_preservation_property_assertion

theorem lift_preservation_d_holds : prop_lift_preservation_d := main_lift_preservation_result_nullstellensatz_lift_framework

theorem lift_preservation_e_lift_preservation_proofs : weight_valuation_wronskian := prop_lift_preservation_e_nullstellensatz_lift_framework_3

theorem implication_c_holds_lift_preservation_proofs : prop_implication_c_nullstellensatz_lift_framework := prop_implication_c_instance

theorem finite_set_extension_holds : finite_set_extension_to_large_set := main_theorem_v

theorem universal_implication_holds : prop_universal_implication := valuation_bound_implies_derivation_measure_monotone

theorem dichotomy_conjecture_preserved_under_lift : prop_lift_preservation_f := lift_preservation_f_dichotomy

theorem complex_lift_main_result : prop_complex_lift_statement := main_result_nullstellensatz_lift_framework

theorem all : lift_implies_matrix_decomposition_property ∧
    lift_implies_determinant_bounds ∧
    product_formula_implies_finite_support_log_bound ∧
    lift_preserves_derivation_span_characterization ∧
    prop_lift_preservation_b ∧
    derivation_lie_algebra ∧
    prop_lift_preservation_c ∧
    prop_lift_preservation_d ∧
    weight_valuation_wronskian ∧
    prop_implication_c_nullstellensatz_lift_framework ∧
    finite_set_extension_to_large_set ∧
    prop_universal_implication ∧
    prop_lift_preservation_f ∧
    prop_complex_lift_statement :=
  ⟨lift_implies_matrix_decomposition,
    nullstellensatz_main,
    valuation_section_main_result,
    lift_preservation_main_result_nullstellensatz_lift_framework,
    lift_preservation_b,
    derivation_span_preservation_implication,
    lift_preservation_property_assertion,
    main_lift_preservation_result_nullstellensatz_lift_framework,
    prop_lift_preservation_e_nullstellensatz_lift_framework_3,
    prop_implication_c_instance,
    main_theorem_v,
    valuation_bound_implies_derivation_measure_monotone,
    lift_preservation_f_dichotomy,
    main_result_nullstellensatz_lift_framework⟩

end bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois.lift_preservation_proofs
