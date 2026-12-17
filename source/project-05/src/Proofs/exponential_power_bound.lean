module
public import Proofs.height_bound_exponential

public section

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main

theorem exponential_to_power_bound_2 : exponential_to_power_bound := by
  intro d H A n
  have hH : Real.log (H : ℝ) ≤ (H : ℝ) := Real.log_le_self (Nat.cast_nonneg H)
  have nonvanishing_log_representation : 0 ≤ Real.log (H : ℝ) := Real.log_natCast_nonneg H
  have hA : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hn : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  have exp_nilpotent_intertiner : ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + Real.log H) ≤ ((d * A * (1 + H) : ℕ) : ℝ) := by
    push_cast
    have hy : 0 ≤ (A : ℝ) * (1 + Real.log H) := by positivity
    calc ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + Real.log H)
        = ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * ((A : ℝ) * (1 + Real.log H)) := by ring
      _ ≤ (d : ℝ) * ((A : ℝ) * (1 + Real.log H)) := mul_le_mul_of_nonneg_right (by linarith) hy
      _ ≤ (d : ℝ) * ((A : ℝ) * (1 + (H : ℝ))) := by gcongr
      _ = (d : ℝ) * A * (1 + H) := by ring
  calc Real.exp (((d : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + Real.log H))
      ≤ Real.exp ((d * A * (1 + H) : ℕ) : ℝ) := Real.exp_le_exp.mpr exp_nilpotent_intertiner
    _ = Real.exp 1 ^ (d * A * (1 + H)) := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ (3 : ℝ) ^ (d * A * (1 + H)) :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) _
    _ = ((3 ^ (d * A * (1 + H)) : ℕ) : ℝ) := by push_cast; rfl

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
