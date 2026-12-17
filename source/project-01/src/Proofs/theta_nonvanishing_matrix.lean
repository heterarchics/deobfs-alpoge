module
public import Proofs.theta_modular_chain

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations

theorem main_theta_nonvanishing_implies_matrix_nonzero : implies_to_matrix_nonzero := by
  intro intro_g_2 g
  refine ⟨2, two_pos, fun M hM aux_combined τ hτ h_nonzero_degree_zero => ?_⟩
  obtain ⟨c', -, hc'⟩ :=
    intro_g_2 g 2 M τ (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) le_rfl hM aux_combined hτ
  exact hc' (congrFun h_nonzero_degree_zero c')

end bounded_height_framework_2.gaussian_theta_transformations
