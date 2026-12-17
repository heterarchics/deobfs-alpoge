module
public import Proofs.smooth_cutoff_prime_sum
public import Mathlib

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.CoefficientData

theorem identity_y_times_f (y : ℝ) : y * smooth_cutoff_kernel y = 1 - (max (1 - y) 0) ^ 4 := by
  rcases eq_or_ne y 0 with rfl | hy
  · norm_num [smooth_cutoff_kernel]
  · rw [smooth_cutoff_kernel, mul_div_assoc']
    exact mul_div_cancel_left₀ _ hy

theorem piecewise_fn_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ smooth_cutoff_kernel y := by
  have h1 : max (1 - y) 0 ≤ 1 := max_le (by linarith) zero_le_one
  have h4 : (max (1 - y) 0) ^ 4 ≤ 1 := pow_le_one₀ (le_max_right _ _) h1
  exact div_nonneg (by linarith) hy.le

theorem f_bounded_by_four {y : ℝ} (hy : 0 < y) : smooth_cutoff_kernel y ≤ 4 := by
  rw [smooth_cutoff_kernel, div_le_iff₀ hy]
  rcases le_or_gt 1 y with h | h
  · rw [max_eq_right (by linarith)]
    norm_num
    linarith
  · rw [max_eq_left (by linarith)]
    nlinarith [sq_nonneg y, mul_nonneg (sq_nonneg y) (sq_nonneg (y - 2))]

theorem y_times_f_monotone : Monotone fun y : ℝ => y * smooth_cutoff_kernel y := by
  intro a b hab
  simp only [identity_y_times_f]
  have h : max (1 - b) 0 ≤ max (1 - a) 0 := max_le_max (by linarith) le_rfl
  have h4 : (max (1 - b) 0) ^ 4 ≤ (max (1 - a) 0) ^ 4 := pow_le_pow_left₀ (le_max_right _ _) h 4
  linarith

end additive_combinatorics_sieve.CoefficientData
