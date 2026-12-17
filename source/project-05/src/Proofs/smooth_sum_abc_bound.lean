module
public import Proofs.radical_abc_bound

public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

theorem positive_epsilon_implies_smooth_sum_bound_main : prop_positive_epsilon_implies_conclusion_l := by
  intro hprim ε K _ hK a b y ha hb hab hy
  have delta_bound_hypothesis : (radical_diophantine_approximation_height_bounds (a * b * (a + b)) : ℝ) ≤ (4 : ℝ) ^ y := by
    exact_mod_cast hprim _ y (by positivity) hy
  have hc := hK a b (a + b) ha hb hab rfl
  have hK0 : 0 ≤ K := by
    by_contra h
    have : K * (radical_diophantine_approximation_height_bounds (a * b * (a + b)) : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_le.mp h).le (by positivity)
    have : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by positivity
    linarith
  calc ((a + b : ℕ) : ℝ) ≤ K * (radical_diophantine_approximation_height_bounds (a * b * (a + b)) : ℝ) ^ (1 + ε) := hc
    _ ≤ K * ((4 : ℝ) ^ y) ^ (1 + ε) := by gcongr
    _ = K * (4 : ℝ) ^ ((y : ℝ) * (1 + ε)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

end valuation_height_bounds_4
