module
public import Proofs.clamped_ramp_bounds

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve
namespace geometric_sum_coefficient_bounds

theorem bounded_by_one_step_function_integral_and_exponential_bounds (A α : ℕ) (x : ℝ) : clamped_linear_ramp A α x ≤ 1 := min_le_left _ _

theorem at_zero_smooth_weight_sieve (A α : ℕ) : clamped_linear_ramp A α 0 = 0 := by
  unfold clamped_linear_ramp
  rw [mul_zero, zero_sub, max_eq_right (by have : (0 : ℝ) ≤ α := Nat.cast_nonneg α; linarith), min_eq_right zero_le_one]

theorem measurable_geometric_sum_coefficient_bounds (A α : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) : Measurable fun μ => clamped_linear_ramp A α (φ μ) := by
  unfold clamped_linear_ramp
  exact measurable_const.min (((measurable_const.mul hφ).sub measurable_const).max measurable_const)

end geometric_sum_coefficient_bounds
end additive_combinatorics_sieve
