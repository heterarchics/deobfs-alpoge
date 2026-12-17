module
public import Proofs.gowers_sphere_energy_bounds

public section

namespace bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds

theorem orthogonality_from_equal_norm_sum_gowers_sphere_energy_bounds_3 : orthogonality_from_equal_norm_sum_gowers_sphere_energy_bounds_2 := by
  intro d m x₁ x₂ x₃ x₄ h₁ h₂ h₃ h₄ h
  have hx : x₄ = x₁ + x₂ - x₃ := by rw [h]; abel
  subst hx
  simp only [squared_norm, dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_sub,
    dotProduct_comm x₂ x₁, dotProduct_comm x₃ x₁, dotProduct_comm x₃ x₂] at h₁ h₂ h₃ h₄ ⊢
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds
