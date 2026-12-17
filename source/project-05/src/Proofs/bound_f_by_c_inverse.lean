module
public import Proofs.radical_abc_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

private lemma bound_F_by_c_inverse_fourth {c F r : ℝ} (hc : 0 < c) (hF : 0 < F)
    (ideal_restriction_norm_bound : c * F ^ (1 - (1 / 4) : ℝ) ≤ r) (bound_monotone_exponent : r ^ 2 ≤ F) : F ≤ c⁻¹ ^ 4 := by
  set x : ℝ := F ^ (1 / 4 : ℝ) with h_x_def
  have hx : 0 < x := Real.rpow_pos_of_pos hF _
  have h_x_le_shift : x ^ 4 = F := by
    rw [h_x_def, ← Real.rpow_natCast, ← Real.rpow_mul hF.le]; norm_num
  have hx3 : F ^ (1 - (1 / 4) : ℝ) = x ^ 3 := by
    rw [h_x_def, ← Real.rpow_natCast, ← Real.rpow_mul hF.le]; norm_num
  rw [hx3] at ideal_restriction_norm_bound
  have hsq : (c * x ^ 3) ^ 2 ≤ x ^ 4 :=
    (pow_le_pow_left₀ (by positivity) ideal_restriction_norm_bound 2).trans (h_x_le_shift ▸ bound_monotone_exponent)
  have hsq_sum : (c * x) ^ 2 * x ^ 4 ≤ 1 * x ^ 4 := by
    linarith [show (c * x ^ 3) ^ 2 = (c * x) ^ 2 * x ^ 4 by ring]
  have hcx : c * x ≤ 1 := by nlinarith [le_of_mul_le_mul_right hsq_sum (pow_pos hx 4), mul_pos hc hx]
  have hxc : x ≤ c⁻¹ := by rw [← one_div, le_div_iff₀ hc]; linarith
  rw [← h_x_le_shift]
  exact pow_le_pow_left₀ hx.le hxc 4

theorem hypothesis_and_conclusion_implies_target : hypothesis_and_fibonacci_conclusion_implies_target := by
  intro term_zudnvw delta_bound_hypothesis
  obtain ⟨c, hc, hb⟩ := delta_bound_hypothesis (1 / 4) (by norm_num)
  refine (Set.finite_Iic (⌈c⁻¹ ^ 4⌉₊ + 1)).subset fun n hn => ?_
  have hpos : 0 < Nat.fib n := hn.1
  have hn1 : 1 ≤ n := Nat.fib_pos.mp hpos
  have bound_monotone_exponent : radical_diophantine_approximation_height_bounds (Nat.fib n) ^ 2 ≤ Nat.fib n := term_zudnvw 2 _ hn
  have hle := bound_F_by_c_inverse_fourth hc (by exact_mod_cast hpos) (hb n hn1)
    (by exact_mod_cast bound_monotone_exponent)
  have hceil : Nat.fib n ≤ ⌈c⁻¹ ^ 4⌉₊ := by exact_mod_cast hle.trans (Nat.le_ceil _)
  have := Nat.le_fib_add_one n
  simp only [Set.mem_Iic]
  omega

end valuation_height_bounds_4
