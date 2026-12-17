module
public import Proofs.gaussian_theta_kernel_transfer

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

private lemma unit_coefficient_vanishing {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M} {ε : derivation_rank_kernel_structure g M → ℂ}
    (hε : ∀ c, ‖ε c‖ = 1) (h : ∀ c, ε c * theta_series_zero_linear_term M τ (σ c) = 0) (c : derivation_rank_kernel_structure g M) :
    theta_series_zero_linear_term M τ c = 0 := by
  have kernel_nonzero : ε (σ.symm c) ≠ 0 := by
    intro h0
    have := hε (σ.symm c)
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have := h (σ.symm c)
  rw [Equiv.apply_symm_apply] at this
  exact (mul_eq_zero.mp this).resolve_left kernel_nonzero

theorem trivial_nonvanishing_scalar_instance : nonvanishing_scalar := by
  intro g M τ σ ε v κ b₀ hb₀ hε hb boolean_component_weight hκ
  subst hκ
  have h : ∀ c, ε c * theta_series_zero_linear_term M τ (σ c) = 0 := fun c => by
    simpa using congrFun boolean_component_weight c
  have hsup : (⨆ c, ‖theta_series_zero_linear_term M τ c‖) = 0 := by
    simp only [unit_coefficient_vanishing hε h, norm_zero, Real.iSup_const_zero]
  rw [hsup] at hb
  norm_num at hb
  linarith

end bounded_height_framework.gaussian_theta_transformations
