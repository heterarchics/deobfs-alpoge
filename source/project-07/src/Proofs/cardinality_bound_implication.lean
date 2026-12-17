module
public import Proofs.cardinality_bound_propositions

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.main_existence_theorem

theorem second_implication_holds : second_implication_proposition := by
  intro m₀ h_diff_2 n m hm r hr S hS hdiff
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hbound := h_diff_2 (1 / ((n : ℝ) + 1)) hε m hm r hr S hS hdiff
  have eval_depth_eq : 0 ≤ (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := by positivity
  have hceil : threshold_function_definition m₀ (1 / ((n : ℝ) + 1)) ≤ (⌈threshold_function_definition m₀ (1 / ((n : ℝ) + 1))⌉₊ : ℝ) := Nat.le_ceil _
  calc (S.card : ℝ)
      ≤ threshold_function_definition m₀ (1 / ((n : ℝ) + 1)) * (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := hbound
    _ ≤ (⌈threshold_function_definition m₀ (1 / ((n : ℝ) + 1))⌉₊ : ℝ) * (m : ℝ) ^ (1 / ((n : ℝ) + 1)) * (1 + r ^ 2 / √(m : ℝ)) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hceil eval_depth_eq

end bounded_height_framework.divisor_bound_lattice_geometry.main_existence_theorem
