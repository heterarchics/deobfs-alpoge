module

public import Proofs.abc_quality_growth_bound

@[expose] public section

namespace valuation_height_bounds_4.abc_discriminant_gcd

open diophantine_approximation_height_bounds Real

private theorem power_inequality_absorb {c M : ℝ} (hc : 0 < c)
    (h : c ≤ M * c ^ ((6 : ℝ) / 7)) : c ≤ M ^ 7 := by
  have hsplit : c = c ^ ((1 : ℝ) / 7) * c ^ ((6 : ℝ) / 7) := by
    rw [← rpow_add hc]; norm_num
  have bounded_integral_power_and_root : c ^ ((1 : ℝ) / 7) ≤ M := by
    nth_rw 1 [hsplit] at h
    exact le_of_mul_le_mul_right h (rpow_pos_of_pos hc _)
  calc c = (c ^ ((1 : ℝ) / 7)) ^ 7 := by
        rw [← rpow_natCast, ← rpow_mul hc.le]; norm_num
    _ ≤ M ^ 7 := pow_le_pow_left₀ (rpow_nonneg hc.le _) bounded_integral_power_and_root 7

theorem abc_growth_bound_for_all_K : growth_bound_holds_for_all_valid_K := by
  intro K hK L hL a b ha hb hab delta_bound_hypothesis
  have hc : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by positivity
  have habc := hK 34 a b (a + b) ha hb hab rfl
  rw [show (1 : ℝ) + 1 / ((34 : ℕ) + 1 : ℝ) = 36 / 35 by norm_num] at habc
  have l_pos : 0 ≤ L := zero_le_one.trans hL
  have not_lt_hyp : (radical_diophantine_approximation_height_bounds (a * b * (a + b)) : ℝ) ^ ((36 : ℝ) / 35) ≤
      L ^ ((36 : ℝ) / 35) * ((a + b : ℕ) : ℝ) ^ ((6 : ℝ) / 7) := by
    calc (radical_diophantine_approximation_height_bounds (a * b * (a + b)) : ℝ) ^ ((36 : ℝ) / 35)
        ≤ (L * ((a + b : ℕ) : ℝ) ^ ((5 : ℝ) / 6)) ^ ((36 : ℝ) / 35) :=
          rpow_le_rpow (Nat.cast_nonneg _) delta_bound_hypothesis (by norm_num)
      _ = L ^ ((36 : ℝ) / 35) * ((a + b : ℕ) : ℝ) ^ ((6 : ℝ) / 7) := by
          rw [mul_rpow l_pos (rpow_nonneg hc.le _), ← rpow_mul hc.le]; norm_num
  have log_bound : ((a + b : ℕ) : ℝ) ≤ ((K 34 : ℝ) * L ^ ((36 : ℝ) / 35)) ^ 7 := by
    refine power_inequality_absorb hc ?_
    calc ((a + b : ℕ) : ℝ) ≤ (K 34 : ℝ) * (radical_diophantine_approximation_height_bounds (a * b * (a + b)) : ℝ) ^ ((36 : ℝ) / 35) := habc
      _ ≤ (K 34 : ℝ) * (L ^ ((36 : ℝ) / 35) * ((a + b : ℕ) : ℝ) ^ ((6 : ℝ) / 7)) :=
          mul_le_mul_of_nonneg_left not_lt_hyp (Nat.cast_nonneg _)
      _ = (K 34 : ℝ) * L ^ ((36 : ℝ) / 35) * ((a + b : ℕ) : ℝ) ^ ((6 : ℝ) / 7) := by ring
  calc ((a + b : ℕ) : ℝ) ≤ ((K 34 : ℝ) * L ^ ((36 : ℝ) / 35)) ^ 7 := log_bound
    _ = (K 34 : ℝ) ^ 7 * L ^ ((36 : ℝ) / 5) := by
        rw [mul_pow, ← rpow_natCast (L ^ _), ← rpow_mul l_pos]; norm_num
    _ ≤ (K 34 : ℝ) ^ 7 * L ^ 8 := by
        gcongr
        rw [← rpow_natCast]
        exact rpow_le_rpow_of_exponent_le hL (by norm_num)

end valuation_height_bounds_4.abc_discriminant_gcd
