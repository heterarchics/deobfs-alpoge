import Proofs.special_linear_generation
import Proofs.witt_vector_properties

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open bounded_height_framework_2.algebraic_number_theory_minkowski

theorem matrix_properties_composition (mul : hessenberg_distance_frame) (congr : witt_congruence_const_coeff) (commute_with_ring_hom : preserves_transvections) (sc : preserves_diagonal_teichmuller)
    (fin : special_linear_generates) : xi_implies_property := by
  intro feasible_set_def frame p _ _ W n ζ ξ κ hn hp ex rule
  refine fin frame p W n ζ ξ κ hn hp ex rule ?_
  intro B _ _ g hg
  have hm := mul p W n ζ ξ κ hn hp ex rule (B := B)
  exact (feasible_set_def p n B (fun g => row_op_closed_property ξ g) (fun a b c hab => commute_with_ring_hom p W n ζ ξ κ hn hp ex rule a b c hab)
    (fun a t => sc p W n ζ ξ κ hn hp ex rule a t) hm.1 hm.2
    (fun g h hgh hg => congr p W n ζ ξ κ hn hp ex rule g h hgh hg)).2 g hg

theorem spectral_decomposition_composition (h_witt_congruence : witt_vector_congruence_property) (gram : analytic_bounds_and_unit_det) (sub : valuation_eq_restriction_det) (normal : uniform_to_system) (h_unit_det_eq : unit_det_p_adic_equality)
    (poly_radius_teichmuller : teichmuller_diagonal_matrix) (one : witt_vector_diagonal_congruent_one) (unit : teichmuller_unit_factorization) (elem_matrix_witt : elementary_matrix_witt) (shear_map : elementary_row_addition) :
    xi_property_implies := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule tr
  have u : unit_row_scaling_property ξ := unit lim h_unit_det_eq poly_radius_teichmuller one p W n ζ ξ κ hn hp ex rule tr
  have as : additivity_property_witt_vector_teichmuller_main_properties ξ ∧ scalar_mul_property ξ := h_witt_congruence lim p W n ζ ξ κ hn hp ex rule tr
  exact ⟨rule.base, rule.pull, rule.r_equivariance_under_sl2z, as.1, as.2, gram lim p W n ζ ξ κ hn hp ex rule tr,
    sub lim p W n ζ ξ κ hn hp ex rule tr, normal lim p W n ζ ξ κ hn hp ex rule tr, u,
    shear_map lim h_unit_det_eq elem_matrix_witt p W n ζ ξ κ hn hp ex rule tr u⟩

end bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
