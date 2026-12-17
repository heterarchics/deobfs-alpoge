module
public import Proofs.theta_transformation_determinant

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix

theorem symplectic_theta_determinant_condition_gaussian_theta_transformations_2 (hL : theta_transformation_uniqueness)
    (hN : theta_transformation_determinant) : symplectic_theta_determinant_condition_gaussian_theta_transformations_3 := by
  intro g
  obtain ⟨K₁, hK₁, hL'⟩ := hL g
  obtain ⟨K₂, hK₂, hN'⟩ := hN g
  refine ⟨K₁ * K₂, Nat.mul_pos hK₁ hK₂, fun M hM eval_homogeneous_division_equivalence γ hγ hcong τ hτ A h hθ => ?_⟩
  obtain ⟨hunit, rfl⟩ :=
    hL' M hM (dvd_trans (Dvd.intro K₂ rfl) eval_homogeneous_division_equivalence) γ hγ hcong τ hτ A h hθ
  have h0 := hN' M hM (dvd_trans (Dvd.intro_left K₁ rfl) eval_homogeneous_division_equivalence) γ hγ hcong τ hτ _ h hθ
  rw [h0, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv', mul_inv_cancel₀ hunit.ne_zero]

end bounded_height_framework.gaussian_theta_transformations
