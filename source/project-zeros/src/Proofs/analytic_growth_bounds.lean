module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.grid_index_bounds.analytic_bounds_for_main_estimate

theorem analytic_bounds_for_main_estimate_2 {Θ T : ℝ} {K N₃ N₄ : ℕ} (hΘ : 10 ^ 4 ≤ Θ) (hT : 100 ≤ T) (hK : 10 ^ 8 ≤ K)
    (matroid_iso : Θ ^ K ≤ T ^ (1 / 10 ^ 5 : ℝ)) (hN₃ : (N₃ : ℝ) ≤ 2 * (Θ ^ 2100) ^ 300)
    (h_iterate_bound_7 : (N₄ : ℝ) ≤ 2 * (Θ ^ 2100) ^ 700) :
    (N₄ : ℝ) ≤ T ^ (1 / 2000 : ℝ) ∧
    Θ ^ 300 * (T ^ (-(13 / 20 : ℝ)) + T ^ (-(9 / 10 : ℝ))) ≤ T ^ (-(3 / 5 : ℝ)) ∧
    (Θ ^ 2100) ^ 100 * Real.sqrt (N₃ * N₄) *
        (Θ ^ 300 * (T ^ (-(13 / 20 : ℝ)) + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ))) ≤
      T ^ (-(3 / 5 : ℝ)) := by
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have h_theta_ineq : (6 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have valuation_subring_integral : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) hT
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have hK' : (100000000 : ℕ) ≤ K := le_trans (by norm_num) hK
  have house_pow_le_pow_house : ∀ n : ℕ, Θ ^ (K * n) ≤ (T ^ (1 / 10 ^ 5 : ℝ)) ^ n := fun n => by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg h_cast_nonneg_4 _) matroid_iso n
  have t_lower_bound_7 : T ^ (1 / 2000 : ℝ) = (T ^ (1 / 10 ^ 5 : ℝ)) ^ (50 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    congr 1
    norm_num
  have h_pow_le_pow_48 : T ^ (1 / 20 : ℝ) = (T ^ (1 / 10 ^ 5 : ℝ)) ^ (5000 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    congr 1
    norm_num
  have hX : Θ ^ 1260301 ≤ T ^ (1 / 20 : ℝ) := by
    rw [h_pow_le_pow_48]
    exact le_trans (pow_le_pow_right₀ h_defect_lower_bound (by omega)) (house_pow_le_pow_house 5000)
  have ha0 : (0 : ℝ) ≤ T ^ (-(13 / 20 : ℝ)) := Real.rpow_nonneg valuation_subring_integral.le _
  have corollary_Q : (0 : ℝ) ≤ T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg valuation_subring_integral.le _
  have hba : T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(13 / 20 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hca : T ^ (-(3 / 5 : ℝ)) = T ^ (1 / 20 : ℝ) * T ^ (-(13 / 20 : ℝ)) := by
    rw [← Real.rpow_add valuation_subring_integral]
    congr 1
    norm_num
  have exp_t_lower_bound : (1 : ℝ) ≤ Θ ^ 300 := one_le_pow₀ h_defect_lower_bound
  have hmid : Θ ^ 300 * (T ^ (-(13 / 20 : ℝ)) + T ^ (-(9 / 10 : ℝ))) ≤
      2 * Θ ^ 300 * T ^ (-(13 / 20 : ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_left hba (pow_nonneg h_cast_nonneg_4 300)]
  refine ⟨?_, ?_, ?_⟩
  · calc (N₄ : ℝ) ≤ 2 * (Θ ^ 2100) ^ 700 := h_iterate_bound_7
      _ ≤ Θ * Θ ^ 1470000 := by nlinarith [pow_nonneg h_cast_nonneg_4 1470000]
      _ = Θ ^ 1470001 := by ring
      _ ≤ Θ ^ (K * 50) := pow_le_pow_right₀ h_defect_lower_bound (by omega)
      _ ≤ (T ^ (1 / 10 ^ 5 : ℝ)) ^ (50 : ℕ) := house_pow_le_pow_house 50
      _ = T ^ (1 / 2000 : ℝ) := t_lower_bound_7.symm
  · have h2 : 2 * Θ ^ 300 ≤ T ^ (1 / 20 : ℝ) := by
      refine le_trans ?_ (le_trans (pow_le_pow_right₀ h_defect_lower_bound (by norm_num : 301 ≤ 1260301)) hX)
      nlinarith [pow_nonneg h_cast_nonneg_4 300]
    calc Θ ^ 300 * (T ^ (-(13 / 20 : ℝ)) + T ^ (-(9 / 10 : ℝ))) ≤
          2 * Θ ^ 300 * T ^ (-(13 / 20 : ℝ)) := hmid
      _ ≤ T ^ (1 / 20 : ℝ) * T ^ (-(13 / 20 : ℝ)) := mul_le_mul_of_nonneg_right h2 ha0
      _ = T ^ (-(3 / 5 : ℝ)) := hca.symm
  · have hN : (N₃ : ℝ) * N₄ ≤ (2 * Θ ^ 1050000) ^ 2 := by
      calc (N₃ : ℝ) * N₄ ≤ (2 * (Θ ^ 2100) ^ 300) * (2 * (Θ ^ 2100) ^ 700) :=
            mul_le_mul hN₃ h_iterate_bound_7 (Nat.cast_nonneg _) (by positivity)
        _ = (2 * Θ ^ 1050000) ^ 2 := by ring
    have hs : Real.sqrt (N₃ * N₄) ≤ 2 * Θ ^ 1050000 := by
      calc Real.sqrt (N₃ * N₄) ≤ Real.sqrt ((2 * Θ ^ 1050000) ^ 2) := Real.sqrt_le_sqrt hN
        _ = 2 * Θ ^ 1050000 := Real.sqrt_sq (by positivity)
    have cone_witt_cond : Θ ^ 300 * (T ^ (-(13 / 20 : ℝ)) + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ)) ≤
        3 * Θ ^ 300 * T ^ (-(13 / 20 : ℝ)) := by
      nlinarith [mul_le_mul_of_nonneg_right exp_t_lower_bound ha0]
    have hfst : (Θ ^ 2100) ^ 100 * Real.sqrt (N₃ * N₄) ≤ 2 * Θ ^ 1260000 := by
      calc (Θ ^ 2100) ^ 100 * Real.sqrt (N₃ * N₄) ≤ (Θ ^ 2100) ^ 100 * (2 * Θ ^ 1050000) :=
            mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 2 * Θ ^ 1260000 := by ring
    have reduction_coordinate_height_dichotomy : 6 * Θ ^ 1260300 ≤ T ^ (1 / 20 : ℝ) := by
      refine le_trans ?_ hX
      nlinarith [pow_nonneg h_cast_nonneg_4 1260300]
    calc (Θ ^ 2100) ^ 100 * Real.sqrt (N₃ * N₄) *
          (Θ ^ 300 * (T ^ (-(13 / 20 : ℝ)) + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ))) ≤
          (2 * Θ ^ 1260000) * (3 * Θ ^ 300 * T ^ (-(13 / 20 : ℝ))) :=
          mul_le_mul hfst cone_witt_cond (by positivity) (by positivity)
      _ = 6 * Θ ^ 1260300 * T ^ (-(13 / 20 : ℝ)) := by ring
      _ ≤ T ^ (1 / 20 : ℝ) * T ^ (-(13 / 20 : ℝ)) := mul_le_mul_of_nonneg_right reduction_coordinate_height_dichotomy ha0
      _ = T ^ (-(3 / 5 : ℝ)) := hca.symm

end spectral_character_approximation.main_sieve_estimate.grid_index_bounds.analytic_bounds_for_main_estimate
