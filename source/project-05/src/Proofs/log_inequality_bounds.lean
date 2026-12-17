module
public import Proofs.factorial_growth_bound_2
public import Proofs.factorial_shift_bounds

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds valuation_height_bounds_4

open scoped Nat

namespace log_inequalities_2

theorem log_inequality_2_plus_4log4_le_log2400 : 2 + 4 * Real.log 4 ≤ Real.log 2400 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h_log_split : Real.log 2400 = Real.log (2400 / 256) + 8 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have he : Real.exp 2 ≤ 2400 / 256 := by
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hl : 2 ≤ Real.log (2400 / 256) := (Real.le_log_iff_exp_le (by norm_num)).mpr he
  rw [h4, h_log_split]
  linarith

theorem four_log_four_le_six : 4 * Real.log 4 ≤ 6 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [h4]
  linarith [Real.log_two_lt_d9]

end log_inequalities_2

open log_inequalities_2 bounded_height_framework.squarefree_gap_density.factorial_bounds in
theorem alias_equal_sums_powers_main : log_inequalities_2 := by
  intro hR hLog K₀ hK b hb n hn
  unfold bound_K0_B at hn
  have hn1 : b.natAbs < n := by omega
  have hnA : 2400 * ((K₀ + 1) * b.natAbs ^ 3) ^ 2 ≤ n := by omega
  have h_log_factorial_bound := factorial_upper_bound_factorial_bounds hR hK hb hn1
  rw [abs_of_nonneg (Nat.cast_nonneg K₀)] at h_log_factorial_bound
  set A : ℝ := ((K₀ : ℝ) + 1) * |(b : ℝ)| ^ 3 with hA
  set P := largest_prime_factor ((Nat.factorial n : ℤ) + b).natAbs with hP
  have h_coefficient_norm : |(b : ℝ)| = (b.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hb1 : (1 : ℝ) ≤ |(b : ℝ)| := by
    rw [h_coefficient_norm]
    exact_mod_cast Int.natAbs_pos.mpr hb
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (by linarith [(Nat.cast_nonneg K₀ : (0 : ℝ) ≤ K₀)]) (one_le_pow₀ hb1)
  have a_sq_bound : 2400 * A ^ 2 ≤ (n : ℝ) := by
    rw [hA, h_coefficient_norm]
    exact_mod_cast hnA
  have hx1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hy : 2 + 4 * Real.log 4 + 2 * Real.log A ≤ Real.log n := by
    have hl := Real.log_le_log (by positivity) a_sq_bound
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
    push_cast at hl
    linarith [log_inequality_2_plus_4log4_le_log2400]
  have hpos : (0 : ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  have nonvanishing_log_representation := Real.log_le_log hpos h_log_factorial_bound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at nonvanishing_log_representation
  push_cast at nonvanishing_log_representation
  have diophantine_approximation_height_bound_3 := hLog n
  have hL : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have ha : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have h1 : (n : ℝ) * (2 + 4 * Real.log 4 + 2 * Real.log A) ≤ (n : ℝ) * Real.log n :=
    mul_le_mul_of_nonneg_left hy (by linarith)
  have h2 : Real.log A ≤ (n : ℝ) * Real.log A := by nlinarith
  have h3 : (n : ℝ) * Real.log n ≤ 4 * Real.log 4 * P := by nlinarith
  have h4 : 4 * Real.log 4 * (P : ℝ) ≤ 6 * P :=
    mul_le_mul_of_nonneg_right four_log_four_le_six hP0
  linarith

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
