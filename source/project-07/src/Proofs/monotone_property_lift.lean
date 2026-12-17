module
public import Proofs.lattice_point_conjectures

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.main_existence_theorem

theorem monotone_property_holds : monotone_property := by
  intro K K' hle hK n m hm r hr S hS hdiff
  have eval_depth_eq : 0 ≤ (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := by positivity
  have hcast : (K n : ℝ) ≤ (K' n : ℝ) := by exact_mod_cast hle n
  calc (S.card : ℝ)
      ≤ (K n : ℝ) * (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := hK n m hm r hr S hS hdiff
    _ ≤ (K' n : ℝ) * (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hcast eval_depth_eq

end bounded_height_framework.divisor_bound_lattice_geometry.main_existence_theorem
