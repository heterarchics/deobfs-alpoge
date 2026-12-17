module
public import Proofs.weierstrass_isogeny_lattice

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module

theorem log_power_bound_by_eighth_root {x : ℝ} (hx : 1 ≤ x) (m : ℕ) :
    log x ^ m ≤ (8 * m) ^ m * x ^ (1 / 8 : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 8)
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have entropy_subadditive_2 : (0 : ℝ) < 8 * m := by positivity
    set t := log x / (8 * m) with ht
    have height_of_finite_family_nonneg : 0 ≤ t := div_nonneg (Real.log_nonneg hx) entropy_subadditive_2.le
    have hte : t ≤ exp t := by linarith [Real.add_one_le_exp t]
    have nonvanishing_log_representation : log x = 8 * m * t := by rw [ht]; field_simp
    have house_pow_le_pow_house : t ^ m ≤ exp t ^ m := pow_le_pow_left₀ height_of_finite_family_nonneg hte m
    have exp_nilpotent_intertiner : exp t ^ m = x ^ (1 / 8 : ℝ) := by
      rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (by linarith), nonvanishing_log_representation]
      congr 1
      ring
    rw [nonvanishing_log_representation, mul_pow, ← exp_nilpotent_intertiner]
    exact mul_le_mul_of_nonneg_left house_pow_le_pow_house (by positivity)

end valuation_height_bounds_4
