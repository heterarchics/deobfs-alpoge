module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.grid_index_bounds.log_and_power_bounds

theorem exp_floor_log_bound {x A₁ η : ℝ} (hx : 3 ≤ x) (hA₁ : 0 ≤ A₁) (h_cc_nonzero : 0 < η) (eta_le_one : η ≤ 1) :
    Real.exp (-((⌊Real.log (x ^ (-A₁)) / η⌋ : ℤ) * η)) ≤ x ^ (A₁ + 2) := by
  have hx0 : 0 < x := by linarith
  have nonvanishing_log_representation : Real.log (x ^ (-A₁)) = -A₁ * Real.log x := Real.log_rpow hx0 _
  set a := Real.log (x ^ (-A₁)) / η with ha
  have hfl : a - 1 < ((⌊a⌋ : ℤ) : ℝ) := Int.sub_one_lt_floor a
  have h2 : (a - 1) * η < ((⌊a⌋ : ℤ) : ℝ) * η := mul_lt_mul_of_pos_right hfl h_cc_nonzero
  have h3 : a * η = -A₁ * Real.log x := by rw [ha, div_mul_cancel₀ _ h_cc_nonzero.ne', nonvanishing_log_representation]
  have linear_le_tower : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
  have h_log_two_2 : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  rw [Real.rpow_def_of_pos hx0]
  apply Real.exp_le_exp.mpr
  nlinarith

theorem quadratic_bound_in_l {x A ℓ n : ℝ} {k : ℕ} (hk : (2 : ℝ) ^ k ≤ x ^ (2 * A + 2)) (homogeneous_ideal_mem : 4 ≤ A)
    (hL : 1 ≤ Real.log x) (hℓ : 1 ≤ ℓ) (hn : 100 * (6 * A + 8) * Real.log x ^ 2 * ℓ ^ 2 ≤ n) :
    100 * (((k + 1 : ℕ) : ℝ) + 1) * ℓ ≤ n := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hL
    linarith
  have hax : 0 < |x| := abs_pos.mpr hx0
  have h1 : (2 : ℝ) ^ k ≤ |x| ^ (2 * A + 2) :=
    hk.trans ((le_abs_self _).trans (Real.abs_rpow_le_abs_rpow _ _))
  have h2 : (k : ℝ) * Real.log 2 ≤ (2 * A + 2) * Real.log x := by
    have h := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow, Real.log_rpow hax, Real.log_abs] at h
  have linear_le_tower : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have k_at_least_three : (k : ℝ) ≤ 3 * (A + 1) * Real.log x := by
    nlinarith [mul_le_mul_of_nonneg_left linear_le_tower.le transition_matrix_existence,
      mul_nonneg (by linarith : (0 : ℝ) ≤ A + 1) (by linarith : (0 : ℝ) ≤ Real.log x)]
  have transfer_prop_a : (k : ℝ) + 2 ≤ (3 * A + 5) * Real.log x := by nlinarith
  have hu : 1 ≤ Real.log x * ℓ := by nlinarith
  have hs1 : ((k : ℝ) + 2) * ℓ ≤ (3 * A + 5) * (Real.log x * ℓ) := by
    have h := mul_le_mul_of_nonneg_right transfer_prop_a (by linarith : (0 : ℝ) ≤ ℓ)
    linarith
  have pow_le_pow_base : (6 * A + 8) * 1 ≤ (6 * A + 8) * (Real.log x * ℓ) :=
    mul_le_mul_of_nonneg_left hu (by linarith)
  have pfaffian_as_determinant_of_submatrix : (3 * A + 5) * (Real.log x * ℓ) ≤ (6 * A + 8) * (Real.log x * ℓ) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (6 * A + 8) * (Real.log x * ℓ) - (3 * A + 5))
      (by linarith : (0 : ℝ) ≤ Real.log x * ℓ)]
  push_cast
  nlinarith

theorem base_log_T_leq_log_hT {x A T y n : ℝ} (hT : 100 ≤ T) (h_t_eq_s : T ≤ y) (hL : 2 ≤ Real.log x) (homogeneous_ideal_mem : 4 ≤ A)
    (hn : 100 * (6 * A + 8) * Real.log x ^ 2 * Real.log y ^ 2 ≤ n) :
    (100 * Real.log T) ^ 2 ≤ n := by
  have valuation_subring_integral : 0 < T := by linarith
  have h1 : Real.log T ≤ Real.log y := Real.log_le_log valuation_subring_integral h_t_eq_s
  have h0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hsq : Real.log T * Real.log T ≤ Real.log y * Real.log y :=
    mul_le_mul h1 h1 h0 (le_trans h0 h1)
  have hL2 : 4 ≤ Real.log x ^ 2 := by nlinarith
  have hc : (10000 : ℝ) ≤ 100 * (6 * A + 8) * Real.log x ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 6 * A + 8 - 32)
      (by linarith : (0 : ℝ) ≤ Real.log x ^ 2 - 4)]
  have hy2 : 0 ≤ Real.log y ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hc hy2]

end spectral_character_approximation.main_sieve_estimate.grid_index_bounds.log_and_power_bounds
