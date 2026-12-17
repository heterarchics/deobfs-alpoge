module
public import Proofs.coprime_factorization_bounds

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2

theorem sqrt_bound_for_dimension_two_alt : sqrt_bound_for_dim_two_alt_via_height_condition := by
  intro d κ _hd hk
  obtain ⟨h2, hineq⟩ := hk
  have hκ : 0 < κ := by linarith
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have house_pow_le_pow_house : κ ^ (2 * 2) = κ ^ 4 := by norm_num
  rw [house_pow_le_pow_house] at hineq
  have h1 : 4 * κ ^ 2 ≤ (4 * (κ - 1)) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : (0 : ℝ) ≤ 3 * κ - 2)]
  have hA : (d : ℝ) * (4 * κ ^ 2) ≤ κ ^ 4 :=
    le_trans (mul_le_mul_of_nonneg_left h1 moller_character_formula) hineq
  have hB : κ ^ 2 * (4 * d) ≤ κ ^ 2 * κ ^ 2 := by linarith
  have hC : 4 * (d : ℝ) ≤ κ ^ 2 := le_of_mul_le_mul_left hB (by positivity)
  calc Real.sqrt (2 * d) ≤ Real.sqrt (κ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = κ := Real.sqrt_sq hκ.le

end bounded_height_framework.diophantine_approximation_bounds_2
