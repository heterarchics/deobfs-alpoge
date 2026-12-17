import Mathlib
import Proofs.lie_algebra_structure_constants
import Proofs.weight_root_trichotomy
import Proofs.root_system_coroot_brackets

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.evaluation_subspace

theorem lie_algebra_diagonalization_via_cartan : lie_algebra_diagonalization :=
  rational_structure_and_chain_length_implies
    (by intro L _ _ _ _ H _; exact chevalley_basis_existence_frame_derivation_lift H)
    (by intro L _ _ _ _ H _ h h3 hinj α β hα; exact chain_length_at_most_two_frame_derivation_lift_2 h h3 hinj α β hα)

end almost_complex_lattice_automorphic.evaluation_subspace
