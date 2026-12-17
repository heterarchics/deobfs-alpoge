import Proofs.matrix_lie_algebra_bound
import Proofs.lie_algebra_transfer
import Proofs.weighted_adjoint_eigenvalues
set_option autoImplicit false
namespace almost_complex_lattice_automorphic.R
theorem base_result_lie_algebra_commutation : all_subsets_satisfy_property := fun _ _ _ h _ h' => (L.eval_shift_hom h h').imp fun _ a => a.2
theorem equiv_transfer (gamma_existence_2 : matrix_quadratic_form_bounds.self_referential_property) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) (cancellation_mod_three : matrix_quadratic_form_bounds.sl2_triple_structure_matrix_determinant_diophantine_approximation) (iterated_ack_right_bound : matrix_quadratic_form_bounds.ring_hom_row_transfer) : self_referential_property := truncated_composition_in_kernel gamma_existence_2 choice_q_H_pi_bound cancellation_mod_three iterated_ack_right_bound base_result_lie_algebra_commutation
end almost_complex_lattice_automorphic.R
