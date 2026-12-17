import Proofs.spectral_decomposition_triangular
import Proofs.adjoint_intertwining

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.spectral_decomposition_core.C

theorem zmod_char_group_homomorphism (gamma_existence_2 : matrix_quadratic_form_bounds.self_referential_property) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) (cancellation_mod_three : matrix_quadratic_form_bounds.sl2_triple_structure_matrix_determinant_diophantine_approximation) (iterated_ack_right_bound : matrix_quadratic_form_bounds.ring_hom_row_transfer) : list_extension_existence := trivial_polynomial_system gamma_existence_2 choice_q_H_pi_bound cancellation_mod_three iterated_ack_right_bound

theorem norm_bound_via_real_span : heat_kernel_expansion := fun ℓ _ D g a => by
  obtain ⟨L', J, h, e, A, A', α, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := local_lattice_approximation ℓ D.mem g a.1 a.2
  exact ⟨L', J, h, e, A, A', α, h1, h2, h3, h4, fun i k => (h5 i k).trans_eq (by simp), fun i k => (reduction_coordinate_height_dichotomy i k).trans_eq (by simp)⟩

end almost_complex_lattice_automorphic.spectral_decomposition_core.C
