module
public import Proofs.cubic_fourier_moments

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.cubic_moment_bounds

namespace log_inequalities

theorem nat_log_two_le_real_log_ratio (N : ℕ) (hN : 1 ≤ N) :
    ((Nat.log 2 N : ℕ) : ℝ) ≤ Real.log N / Real.log 2 := by
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ h2]
  have house_pow_le_pow_house : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hpos : (0 : ℝ) < ((2 ^ Nat.log 2 N : ℕ) : ℝ) := by positivity
  have := Real.log_le_log hpos house_pow_le_pow_house
  rw [Nat.cast_pow, Real.log_pow] at this
  simpa using this

theorem log_le_power_over_delta {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) : Real.log x ≤ x ^ δ / δ := by
  have hx0 : 0 < x := by linarith
  have hy : 0 < x ^ δ := Real.rpow_pos_of_pos hx0 δ
  have h1 : Real.log (x ^ δ) ≤ x ^ δ - 1 := Real.log_le_sub_one_of_pos hy
  rw [Real.log_rpow hx0] at h1
  rw [le_div_iff₀ hδ]
  linarith

end log_inequalities

open log_inequalities in
theorem log_power_subpolynomial_bound_proof : log_inequalities := by
  intro ε hε N hN
  set δ : ℝ := ε / 7 with h_det_eq_7
  have hδ : 0 < δ := by positivity
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx0 : (0 : ℝ) ≤ N := by linarith
  set y : ℝ := (N : ℝ) ^ δ with h_y_def_2
  have hy1 : 1 ≤ y := Real.one_le_rpow hx hδ.le
  have hL := nat_log_two_le_real_log_ratio N hN
  have nonvanishing_log_representation := log_le_power_over_delta hx hδ
  have hL' : ((Nat.log 2 N : ℕ) : ℝ) ≤ y / (δ * Real.log 2) := by
    calc ((Nat.log 2 N : ℕ) : ℝ) ≤ Real.log N / Real.log 2 := hL
      _ ≤ (y / δ) / Real.log 2 := div_le_div_of_nonneg_right nonvanishing_log_representation h2.le
      _ = y / (δ * Real.log 2) := by rw [div_div]
  have hA : 2 / (δ * Real.log 2) = 14 / (ε * Real.log 2) := by
    rw [h_det_eq_7]; field_simp; ring
  have h_poly_coeff_nonneg : 0 ≤ 14 / (ε * Real.log 2) := by positivity
  have hbase : (((2 * Nat.log 2 N + 3 : ℕ) : ℝ)) ≤ (14 / (ε * Real.log 2) + 3) * y := by
    push_cast
    have e1 : 2 * ((Nat.log 2 N : ℕ) : ℝ) ≤ 14 / (ε * Real.log 2) * y := by
      calc 2 * ((Nat.log 2 N : ℕ) : ℝ) ≤ 2 * (y / (δ * Real.log 2)) := by linarith
        _ = 2 / (δ * Real.log 2) * y := by ring
        _ = 14 / (ε * Real.log 2) * y := by rw [hA]
    nlinarith
  have house_pow_le_pow_house := pow_le_pow_left₀ (by positivity) hbase 7
  calc (((2 * Nat.log 2 N + 3 : ℕ) : ℝ)) ^ 7 ≤ ((14 / (ε * Real.log 2) + 3) * y) ^ 7 := house_pow_le_pow_house
    _ = (14 / (ε * Real.log 2) + 3) ^ 7 * (N : ℝ) ^ ε := by
      have h_one_le_pow_7 : y ^ 7 = (N : ℝ) ^ ε := by
        rw [h_y_def_2, ← Real.rpow_natCast (x := (N : ℝ) ^ δ), ← Real.rpow_mul hx0, h_det_eq_7]
        norm_num
      rw [mul_pow, h_one_le_pow_7]

end bounded_height_framework.divisor_bound_lattice_geometry.cubic_moment_bounds
