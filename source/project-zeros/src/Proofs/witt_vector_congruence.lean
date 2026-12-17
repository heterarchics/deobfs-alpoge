module

public import Proofs.spectral_matrix_composition
public import Proofs.witt_vector_scalar_property

@[expose] public section

noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties
open spectral_character_approximation.witt_vector_p_adic_framework

theorem witt_vector_diagonal_congruence_one (h_witt_congruence : witt_vector_congruence_property) (gram : analytic_bounds_and_unit_det) (sub : valuation_eq_restriction_det) (h_unit_det_eq : unit_det_p_adic_equality)
    (witt_vector_predicate_teichmuller : teichmuller_diagonal_matrix) (h_witt_vector_2 : elementary_matrix_witt_vector) (one : diagonal_matrix_scalar_property) : witt_vector_diagonal_congruent_one :=
  fun lim => one lim h_witt_congruence sub gram h_unit_det_eq witt_vector_predicate_teichmuller h_witt_vector_2

theorem witt_vector_xi_property_implies_conclusion (h_witt_congruence : witt_vector_congruence_property) (gram : analytic_bounds_and_unit_det) (sub : valuation_eq_restriction_det) (normal : measure_scalar_approximation) (h_unit_det_eq : unit_det_p_adic_equality)
    (witt_vector_predicate_teichmuller : teichmuller_diagonal_matrix) (h_witt_vector_2 : elementary_matrix_witt_vector) (one : diagonal_matrix_scalar_property) (unit : teichmuller_unit_factorization)
    (elem_matrix_witt : elementary_matrix_witt) (rel_update : elementary_row_addition) : xi_property_implies :=
  spectral_decomposition_composition h_witt_congruence gram sub normal h_unit_det_eq witt_vector_predicate_teichmuller
    (witt_vector_diagonal_congruence_one h_witt_congruence gram sub h_unit_det_eq witt_vector_predicate_teichmuller h_witt_vector_2 one) unit elem_matrix_witt rel_update

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties
