module
public import Proofs.subspace_theorem_height
public import Proofs.dual_derivations_transcendence
public import Proofs.transcendence_basis_representation

@[expose] public section
namespace bounded_height_framework_2.distance_completeness

theorem proves : transcendence_basis_derivation := by
  intro hK h_theta_transform_3 h_dual_derivations k _ _ V τ hτ
  obtain ⟨b⟩ := h_theta_transform_3 k V.K V.dim (hK k V)
  obtain ⟨hT, shift_deriv, fderiv_of_smooth_map_differentiable⟩ := transcendence_basis_derivation.transcendence_basis_dual_derivations b h_dual_derivations τ hτ
  exact ⟨fun f => transcendence_basis_derivation.transcendence_basis_representation hT f, shift_deriv, fderiv_of_smooth_map_differentiable⟩

end bounded_height_framework_2.distance_completeness
