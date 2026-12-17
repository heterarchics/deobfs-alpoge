import Proofs.frame_homomorphism_existence_2
import Proofs.adjoint_coprime_matrix

set_option autoImplicit false
namespace diophantine_approximation_bounds_7.frame_homomorphism_existence
open almost_complex_lattice_automorphic automorphic_transfer_framework
theorem deriv_vanishes_on_generated (pd : transfer_structure_congruence.matrix_entries_are_polynomials_of_degree_le) (F : ℕ → ℕ) (g : fast_growing_bounds_algebraic.fast_growing_structure F) : pairing_property F := fun D D' R a b =>
  let ⟨E, e, h⟩ := pd D D'; ⟨E, e, h, divisibility_monotone_in_bound_frame_homomorphism_existence (diophantine_approximation_bounds_7.inverse_square_sum_bounds.coprime_diagonal_matrix_property h a b) (fast_growing_bounds_algebraic.K.count_in_set (fast_growing_bounds_algebraic.K.sc_from_growth g a.1) (R + R) 1)⟩
theorem existence_frame_homomorphism_existence (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (y : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (l1 : dimension_and_lattice_properties) (h_mu_property : theta_series_lie_algebra.existence_of_cover 8) (al : diophantine_height_bound.property_dimension_bound 8)
    (fa : ∀ S, bounded_N_property S → ∀ g M, good_triples_height.OpSubgroupStructure 8 g M → ∀ i : separating_model_data g M, Nonempty (pair_nb_condition S i)) : prop_d_via_conjunction_transfer :=
  main_existence_result_frame_homomorphism_existence a x y l1 h_mu_property al fa (deriv_vanishes_on_generated y.pd)
end diophantine_approximation_bounds_7.frame_homomorphism_existence
