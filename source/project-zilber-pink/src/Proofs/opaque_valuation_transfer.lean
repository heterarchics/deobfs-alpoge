import Proofs.algebraic_transfer_localization
import Proofs.invariant_submodule_levi

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.C
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.evaluation_subspace
theorem zmod_multiplication_identity (ch : N.arc_relation_property) (property_N : N.structural_axioms) (lv : F.theta_abelian_variety_heights) (cons_vector_def : frame_orthogonality_property) (full_witness_property : submodule_ad_invariance) : lie_bound_existence :=
  fun D _ _ _ _ _ _ _ _ _ _ _ _ _ is ⟨f, _, _, e0, e1, le⟩ => U.row_decomposition_via_inverse_matrix ch property_N lv cons_vector_def (full_witness_property D) is f e0 e1 le
end fast_growing_bounds_algebraic.C
