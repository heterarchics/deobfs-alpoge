module
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

theorem log_inequality_bound {d S₀ N : ℝ} (hd : 1 ≤ d) (h_regulator_bound : 1 ≤ S₀)
    (hN : 1000 * d * S₀ ^ 2 ≤ N) :
    d * N * (Real.log S₀ + 6) + 2 * S₀ * d ^ 2 * Real.log (3 * N) < d * N * Real.log (N / 2) := by
  have hS : 0 < S₀ := by linarith
  have moller_character_formula : 0 < d := by linarith
  have valuation_bound_submodule_2 : 0 < N := lt_of_lt_of_le (by positivity) hN
  set u := N / (2 * S₀) with h_u_exists_2
  have h_nu_in_lattice : N = 2 * S₀ * u := by rw [h_u_exists_2]; field_simp
  have hu0 : 0 < u := by positivity
  have hdu : 500 * d * S₀ ≤ u := by
    rw [h_u_exists_2, le_div_iff₀ (by positivity)]; nlinarith
  have bound_500d : 500 * d ≤ u := by nlinarith
  have cover_by_balls_2 : S₀ ≤ u := by nlinarith
  have h_log_bound_16 : (6.2 : ℝ) ≤ Real.log 500 := by
    have h_log_512_eq : Real.log 512 = 9 * Real.log 2 := by
      rw [show (512 : ℝ) = 2 ^ 9 by norm_num, Real.log_pow]; norm_num
    have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 500 / 512 by norm_num)
    have h2 : Real.log 500 = Real.log 512 + Real.log (500 / 512) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have := Real.log_two_gt_d9
    norm_num at h1
    linarith
  have log_u_bound_2 : (6.2 : ℝ) ≤ Real.log u :=
    h_log_bound_16.trans (Real.log_le_log (by norm_num) (by linarith))
  have log_three_n_bound : Real.log (3 * N) ≤ 5 + 2 * Real.log u := by
    rw [h_nu_in_lattice, show 3 * (2 * S₀ * u) = 6 * S₀ * u by ring,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity)]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
    have := Real.log_le_log hS cover_by_balls_2
    linarith
  have h_log_split : Real.log (N / 2) = Real.log S₀ + Real.log u := by
    rw [h_nu_in_lattice, show 2 * S₀ * u / 2 = S₀ * u by ring, Real.log_mul (by positivity) (by positivity)]
  have h2 : 500 * d * (Real.log u - 6) ≤ u * (Real.log u - 6) :=
    mul_le_mul_of_nonneg_right bound_500d (by linarith)
  have h3 : d * (5 + 2 * Real.log u) < 500 * d * (Real.log u - 6) := by nlinarith
  have key : 2 * S₀ * d ^ 2 * Real.log (3 * N) < d * N * (Real.log u - 6) :=
    calc 2 * S₀ * d ^ 2 * Real.log (3 * N) ≤ 2 * S₀ * d * (d * (5 + 2 * Real.log u)) := by
          have h := mul_le_mul_of_nonneg_left log_three_n_bound (show 0 ≤ 2 * S₀ * d ^ 2 by positivity)
          nlinarith
      _ < 2 * S₀ * d * (500 * d * (Real.log u - 6)) :=
          mul_lt_mul_of_pos_left h3 (by positivity)
      _ ≤ 2 * S₀ * d * (u * (Real.log u - 6)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = d * N * (Real.log u - 6) := by rw [h_nu_in_lattice]; ring
  rw [h_log_split]
  nlinarith
