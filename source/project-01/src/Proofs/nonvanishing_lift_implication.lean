module
public import Proofs.integral_criterion_algebra_homs

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Filter Topology

theorem nonvanishing_lift_sequence_implication : implication_prop_3 := by
  intro h_intro_var_58 h_last_intro_4 B A _ _ _ _ _ _ _ _ ι hι h hh y₀
  obtain ⟨u, hu, hlift⟩ := h_intro_var_58 B A ι hι h hh
  obtain ⟨y, h_y_le_u_sq, hy⟩ := h_last_intro_4 B u hu y₀
  choose x hxh hx using fun n => hlift (y n) (h_y_le_u_sq n)
  refine ⟨x, hxh, fun b => ?_⟩
  have hxy : ∀ n, x n (ι b) = y n b := fun n => by
    rw [← AlgHom.comp_apply, hx n]
  simpa only [hxy] using hy b

end bounded_height_framework_2.gaussian_theta_transformations
