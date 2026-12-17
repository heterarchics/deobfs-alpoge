import Mathlib
import Proofs.period_matrix_transforms
import Proofs.tau_matrix_decomposition
import Proofs.matrix_linear_map_lift
import Proofs.hermitian_matrix_properties
import Proofs.real_complex_matrix_embedding
import Proofs.symplectic_tangent_space
import Proofs.conjugate_torus_intertwining
import Proofs.hermitian_cayley_transform
import Proofs.cartan_subalgebra_decomposition
set_option autoImplicit false

namespace matrix_quadratic_form_bounds

theorem slice_lie_algebra_structure_instance : transfer_data_structure_lie_adjugation_intertwining := by
  intro g τ₀ h
  refine ⟨fun s hs => ⟨tangent_space_symplectic_structure.preserves_property_tangent_space_symplectic_structure h hs, tangent_space_symplectic_structure.in_tangent_space h s⟩,
    fun Y hY hS => tangent_space_symplectic_structure.unique_symmetric_preimage h hY hS, fun s hs => ⟨period_matrix_intertwining.intertwining_relation_transformed_unitary h hs,
      hermitian_cayley_transform.positive_definite_element h hs⟩, fun 𝔩 slice_witness => cartan_decomposition.slice_characterization 𝔩 slice_witness ?_⟩
  intro Y hY hS
  exact (tangent_space_symplectic_structure.unique_symmetric_preimage h hY hS).exists

end matrix_quadratic_form_bounds
