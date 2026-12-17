import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.zeta_zero_sum_growth_bound
import Proofs.zeta_integral_bounds

namespace invariant_function_structure
namespace zeta_zero_counting_bounds

open Complex

theorem core_function_difference_identity (x y : ℝ) (hx : 2 ≤ x) (hxy : x ≤ y) :
    Core.riemann_zeta_partial_integral y 1 - Core.riemann_zeta_partial_integral x 1 = (((y - x) * (x + y - 3) / 2 : ℝ) : ℂ) := by
  have hy : 2 ≤ y := le_trans hx hxy
  rw [Core.zeta_integral_at_one y hy, Core.zeta_integral_at_one x hx, ← Complex.ofReal_sub]
  congr 1
  ring

theorem core_function_difference_bound (x y : ℝ) (hx : 2 ≤ x) (hxy : x ≤ y) :
    ‖Core.riemann_zeta_partial_integral y 0 - Core.riemann_zeta_partial_integral x 0‖ ≤ (y - x) * (Real.log y + 1) := by
  have hy : 2 ≤ y := le_trans hx hxy
  rw [Core.zeta_integral_at_zero y hy, Core.zeta_integral_at_zero x hx, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have h1 : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  have h2 : Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
  rw [Real.log_div hy0.ne' hx0.ne'] at h1
  rw [Real.log_div hx0.ne' hy0.ne'] at h2
  have h_coeff_eq_15 : x * (Real.log y - Real.log x) ≤ y - x := by
    calc x * (Real.log y - Real.log x) ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left h1 hx0.le
      _ = y - x := by field_simp
  have h2' : y * (Real.log x - Real.log y) ≤ x - y := by
    calc y * (Real.log x - Real.log y) ≤ y * (x / y - 1) := mul_le_mul_of_nonneg_left h2 hy0.le
      _ = x - y := by field_simp
  have linear_le_tower : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have h_log_two : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have h_last_bound_4 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hd : 0 ≤ y - x := sub_nonneg.2 hxy
  have m1 : 0 ≤ (y - x) * Real.log 2 := mul_nonneg hd h_last_bound_4
  have double_poly_map : 0 ≤ (y - x) * (Real.log x + 1 - 2 * Real.log 2) := mul_nonneg hd (by linarith)
  rw [abs_of_nonneg]
  · nlinarith
  · nlinarith

end zeta_zero_counting_bounds
end invariant_function_structure
