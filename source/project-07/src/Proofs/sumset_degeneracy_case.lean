module
public import Proofs.gowers_sphere_energy_bounds

@[expose] public section

namespace bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds

theorem cases : sumset_degeneracy_trichotomy := by
  intro d x₁ x₂ x₃ x₄ _
  by_cases h : x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨hu, boolean_component_weight, hw⟩ := h
  have hv' : x₁ - x₃ ≠ 0 := sub_ne_zero.mpr boolean_component_weight
  have hw' : x₁ - x₄ ≠ 0 := sub_ne_zero.mpr hw
  rcases le_total (squared_norm (primitive_part (x₁ - x₃))) (squared_norm (primitive_part (x₁ + x₂))) with h1 | h1 <;>
  rcases le_total (squared_norm (primitive_part (x₁ - x₄))) (squared_norm (primitive_part (x₁ + x₂))) with h2 | h2 <;>
  rcases le_total (squared_norm (primitive_part (x₁ - x₄))) (squared_norm (primitive_part (x₁ - x₃))) with h3 | h3 <;>
  first
    | exact Or.inl ⟨hu, hv', hw', by omega, by omega⟩
    | exact Or.inr (Or.inl ⟨hv', hu, hw', by omega, by omega⟩)
    | exact Or.inr (Or.inr ⟨hw', hu, hv', by omega, by omega⟩)

end bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds
