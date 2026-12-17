import Proofs.spectral_matrix_composition
import Proofs.witt_vector_scalar_action

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open bounded_height_framework_2.algebraic_number_theory_minkowski

theorem witt_vector_diagonal_congruence_one (h_witt_congruence : witt_vector_congruence_property) (gram : analytic_bounds_and_unit_det) (sub : valuation_eq_restriction_det) (h_unit_det_eq : unit_det_p_adic_equality)
    (poly_radius_teichmuller : teichmuller_diagonal_matrix) (h_witt_vector_7 : elementary_matrix_witt_vector) (one : diagonal_matrix_scalar_property) : witt_vector_diagonal_congruent_one :=
  fun lim => one lim h_witt_congruence sub gram h_unit_det_eq poly_radius_teichmuller h_witt_vector_7

theorem witt_vector_xi_property_implies_conclusion (h_witt_congruence : witt_vector_congruence_property) (gram : analytic_bounds_and_unit_det) (sub : valuation_eq_restriction_det) (normal : uniform_to_system) (h_unit_det_eq : unit_det_p_adic_equality)
    (poly_radius_teichmuller : teichmuller_diagonal_matrix) (h_witt_vector_7 : elementary_matrix_witt_vector) (one : diagonal_matrix_scalar_property) (unit : teichmuller_unit_factorization)
    (elem_matrix_witt : elementary_matrix_witt) (shear_map : elementary_row_addition) : xi_property_implies :=
  spectral_decomposition_composition h_witt_congruence gram sub normal h_unit_det_eq poly_radius_teichmuller
    (witt_vector_diagonal_congruence_one h_witt_congruence gram sub h_unit_det_eq poly_radius_teichmuller h_witt_vector_7 one) unit elem_matrix_witt shear_map

end bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
