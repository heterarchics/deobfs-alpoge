import Proofs.bounded_coefficient_relation
import Proofs.tower_bound_extraction
import Proofs.diophantine_approximation_10
import Proofs.opaque_ackermann_bound
import Proofs.bounded_witness_exists
import Proofs.bounded_witness_transfer
import Proofs.valuation_embedding

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.H.X
open W fast_growing_bounds_algebraic fast_growing_bounds_algebraic.gl_scaling_invariance fast_growing_bounds_algebraic.polynomial_growth_bound
theorem bounded_coefficient_existence_exponential_bounds_separability_subfields {R : ℕ} (f_preserves_bound : growth_param_conditions R) (bs' : divisibility_base_property) (lie_main_result : m_def_5) (pr : matrix_determinant_diophantine_approximation.compact_escape_bound) (bounded_of_succ : generic_point_dense_in_prime_variety_smoothness_elimination_density_2) (standard_derivative_on_ratfunc : derivations_extend_to_transcendence_basis) (sc : jacobian_determinant_bound_smoothness_elimination_density) (b_jacobi_identity : transfer_data_property) (tb : zero_set_measure_bound)
    (block_to_move_alt : function_growth_property) (sd : dense_nondegenerate_coefficients_smoothness_elimination_density_2) {n : ℕ} (h : n ≤ R) : ∃ c ≤ A 114 R, polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : comparison_with_auxiliary_multiplier => h n) c :=
  have scaling_factor_existence := F.existence_bounded_coefficient_n f_preserves_bound lie_main_result h
  shifted_value (j := 2) (k := 112) (galois_descent_valuation.bounded_witness_transfer (tower_one_lower_bound f_preserves_bound) b_jacobi_identity (shifted_value (j := 30) (k := 82) (equivalence_on_closed_ball (tower_one_lower_bound f_preserves_bound) lie_main_result standard_derivative_on_ratfunc (base_three_property_automorphism_valuation_transfer h)
    (fun e l => (homogeneous_polynomial_dehomogenization.existence_bound_A1_real f_preserves_bound matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main tb (l.trans h)).imp fun _ p => ⟨p.1.trans (Nat.cast_le.2 (A_monotone_lie_algebra_determinant_bounds (by decide))), p.2⟩)
    (p_lifts_to_ring (submodule_span_and_algebraicity.existence_bound_A3 f_preserves_bound (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements (j := 0) f_preserves_bound (by decide)))) (p_lifts_to_ring scaling_factor_existence) (fun e l => p_lifts_to_ring (Y.exists_bounded_coefficient_galois_field_extension_polynomial_bounds f_preserves_bound tb (l.trans h)))
    (shifted_value (j := 21) (k := 61) (etale_lifting.existence_of_bound_from_multiple_hypotheses (tower_one_lower_bound f_preserves_bound) bs' lie_main_result pr bounded_of_succ (differentiability_determinant.analytic_at_coefficient lie_main_result pr sc) (base_three_property_automorphism_valuation_transfer h)
      (fun e l => p_lifts_to_ring (LT.A.structure_equiv_lift.bounded_predicate_extraction f_preserves_bound base_case_bound_1280_witness (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements (j := 0) f_preserves_bound (by norm_num)) (l.trans h))) (p_lifts_to_ring (K.existence_bound_a43 f_preserves_bound bs' lie_main_result pr bounded_of_succ block_to_move_alt sd h)) (p_lifts_to_ring scaling_factor_existence)
      fun e l => shifted_value (j := 60) (k := 1) (Y.existence_bounded_coefficient_A60 (tower_one_lower_bound f_preserves_bound) (base_three_property_automorphism_valuation_transfer (l.trans h)) (gl_scaling_invariance.ad (j := 0) f_preserves_bound (l.trans h) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)))))))))
end almost_complex_lattice_automorphic.smoothness_elimination_density.H.X
