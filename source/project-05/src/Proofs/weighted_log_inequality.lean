module
public import Proofs.height_bound_exponential

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main

open Real

namespace exponential_to_base_bound

theorem one_plus_log_le_three_log {H : ℝ} (hH : 2 ≤ H) : 1 + log H ≤ 3 * log H := by
  have h2 : log 2 ≤ log H := Real.log_le_log (by norm_num) hH
  have h2' := Real.log_two_gt_d9
  linarith

theorem bounded_poly_exponent_bound {q A n : ℕ} {H : ℝ} (hH : 2 ≤ H) :
    ((q : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + log H) ≤ ((3 * q * A : ℕ) : ℝ) * log H := by
  have hL := one_plus_log_le_three_log hH
  have nonvanishing_log_representation : 0 ≤ log H := Real.log_nonneg (by linarith)
  have hpos : 0 ≤ 1 + log H := by linarith
  have hinv : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  calc ((q : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * A * (1 + log H) ≤ q * A * (1 + log H) := by
        gcongr
        linarith
    _ ≤ q * A * (3 * log H) := by gcongr
    _ = ((3 * q * A : ℕ) : ℝ) * log H := by push_cast; ring

end exponential_to_base_bound

open exponential_to_base_bound in
theorem exponential_to_base_bound_theorem : exponential_to_base_bound := by
  intro q H A n hH
  have h_apply_4 : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have h_h_pos : (0 : ℝ) < H := by linarith
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos h_h_pos, mul_comm (log (H : ℝ))]
  exact Real.exp_le_exp.mpr (bounded_poly_exponent_bound h_apply_4)

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
