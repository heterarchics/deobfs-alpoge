import Proofs.spectral_matrix_composition
import Proofs.witt_vector_scalar_action

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.regularity_lift_condition
open bounded_height_framework.algebraic_number_theory_minkowski

theorem witt_vector_diagonal_congruence_one (h_witt_congruence : witt_vector_congruence_property) (gram : analytic_bounds_and_unit_det) (sub : active_vertex_implies_extending_reduced_basis) (h_unit_det_eq : unit_det_p_adic_equality)
    (trunc_mk_coeff1 : teichmuller_diagonal_matrix) (h_witt_vector_4 : elementary_matrix_witt_vector) (one : diagonal_matrix_scalar_property) : witt_vector_diagonal_congruent_one :=
  fun lim => one lim h_witt_congruence sub gram h_unit_det_eq trunc_mk_coeff1 h_witt_vector_4

theorem witt_vector_xi_property_implies_conclusion (h_witt_congruence : witt_vector_congruence_property) (gram : analytic_bounds_and_unit_det) (sub : active_vertex_implies_extending_reduced_basis) (normal : uniform_to_system) (h_unit_det_eq : unit_det_p_adic_equality)
    (trunc_mk_coeff1 : teichmuller_diagonal_matrix) (h_witt_vector_4 : elementary_matrix_witt_vector) (one : diagonal_matrix_scalar_property) (unit : prop_full_chain_to)
    (elem_matrix_witt : elementary_matrix_witt) (shear_map : elementary_row_addition) : xi_property_implies :=
  spectral_decomposition_composition h_witt_congruence gram sub normal h_unit_det_eq trunc_mk_coeff1
    (witt_vector_diagonal_congruence_one h_witt_congruence gram sub h_unit_det_eq trunc_mk_coeff1 h_witt_vector_4 one) unit elem_matrix_witt shear_map

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.regularity_lift_condition
