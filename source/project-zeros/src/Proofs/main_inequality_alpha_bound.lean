module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open Real

namespace additive_combinatorics_sieve.Field.main_inequality_bound

set_option maxHeartbeats 800000 in
theorem main_inequality_bound_alpha {T T' N β α κ n m F X D h_eps_bound_2 h_ratio e' c : ℝ} (hT : 100 ≤ T) (hT' : T' = T ^ 20)
    (hN1 : T ^ 8 ≤ N) (hN2 : N ≤ 2 * T ^ 8) (hβ : T ^ 20 ≤ β) (coroot_commutes_with_other_e : e' ≤ (T' ^ 2)⁻¹) (quadratic_form_real_part_nonnegativity : 0 ≤ n)
    (hnm : n ≤ m) (h_applied_8 : 24 * m ≤ T) (hκ : 0 ≤ κ) (h_tower_bound_2 : 16 * m * κ * T ≤ 1) (hF0 : 0 ≤ F) (hF : F ≤ 3 * (T ^ 3)⁻¹)
    (h_log_height_nonneg_4 : 0 ≤ X) (hX : X ≤ m * (2 * √T)) (hD0 : 0 ≤ D) (hD : D ≤ β * X)
    (h_eps_b_bound : h_eps_bound_2 ≤ n * β / T' + 20 * e' * β) (h_epsilon_2 : h_ratio ≤ 2 * n * β / T' + 20 * n * e' * β)
    (hc0 : 0 ≤ c) (hc : c ≤ T ^ 2)
    (log_bound_8 : N * (β * α - (β * (m * κ) + √T' * (h_eps_bound_2 + h_ratio) + 2 * F * β * X)) ≤
      (√(N * T) + 10 * N * (T ^ 3)⁻¹) * D +
        10 ^ 6 * c * N ^ 2 * (T + 1) / (T ^ 3)⁻¹ * Real.log (100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2)) :
    α ≤ 1 / (2 * T) := by
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx : 1 ≤ T := by linarith
  have valuation_bound_submodule_2 : 0 < N := lt_of_lt_of_le (by positivity) hN1
  have beta_ne_zero : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hm0 : 0 ≤ m := le_trans quadratic_form_real_part_nonnegativity hnm
  have h_mul_le_26 : √T ≤ T / 10 := by
    have eval_sum_result : (10 : ℝ) ≤ √T := by
      rw [show (10 : ℝ) = √((10 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have h := Real.mul_self_sqrt valuation_subring_integral.le
    nlinarith
  have h_boundary_result : √T' = T ^ 10 := by
    rw [hT', show T ^ 20 = (T ^ 10) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hsN : √(N * T) ≤ N * (T ^ 3)⁻¹ := by
    have aw_sq_bound : T ^ 7 ≤ N := le_trans (pow_le_pow_right₀ analytic_approx (by norm_num)) hN1
    have h1 : N * T ≤ (N * (T ^ 3)⁻¹) ^ 2 := by
      rw [show (N * (T ^ 3)⁻¹) ^ 2 = N ^ 2 / T ^ 6 by field_simp; try ring, le_div_iff₀ (by positivity)]
      calc N * T * T ^ 6 = N * T ^ 7 := by ring
        _ ≤ N * N := mul_le_mul_of_nonneg_left aw_sq_bound valuation_bound_submodule_2.le
        _ = N ^ 2 := by ring
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have h_witness_59 : X ≤ T ^ 2 / 120 := by
    calc X ≤ m * (2 * √T) := hX
      _ ≤ m * (T / 5) := mul_le_mul_of_nonneg_left (by linarith) hm0
      _ ≤ (T / 24) * (T / 5) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = T ^ 2 / 120 := by ring
  have h_param_power_bound : D ≤ β * (T ^ 2 / 120) := le_trans hD (mul_le_mul_of_nonneg_left h_witness_59 beta_ne_zero.le)
  have hAD : (√(N * T) + 10 * N * (T ^ 3)⁻¹) * D ≤ (11 / 120) * N * (β / T) := by
    calc (√(N * T) + 10 * N * (T ^ 3)⁻¹) * D ≤ (11 * N * (T ^ 3)⁻¹) * (β * (T ^ 2 / 120)) :=
          mul_le_mul (by linarith) h_param_power_bound hD0 (by positivity)
      _ = (11 / 120) * N * (β / T) := by field_simp; try ring
  have h_frac_bound_2 : 100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2 ≤ T ^ 17 := by
    have iterated_tower_bounds_2 : (400 : ℝ) ≤ T ^ 2 := by nlinarith
    calc 100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2 = 100 * N * (T + 1) * T ^ 6 := by field_simp; try ring
      _ ≤ 100 * (2 * T ^ 8) * (2 * T) * T ^ 6 := by gcongr <;> linarith
      _ = 400 * T ^ 15 := by ring
      _ ≤ T ^ 2 * T ^ 15 := by gcongr
      _ = T ^ 17 := by ring
  have h_log_abs_norm : Real.log T ≤ 2 * √T := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr valuation_subring_integral)
    rw [Real.log_sqrt valuation_subring_integral.le] at h
    linarith
  have nonvanishing_log_representation : Real.log (100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2) ≤ (17 / 5) * T := by
    have hpos : 0 < 100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2 := by positivity
    calc Real.log (100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2) ≤ Real.log (T ^ 17) := Real.log_le_log hpos h_frac_bound_2
      _ = 17 * Real.log T := by rw [Real.log_pow]; norm_num
      _ ≤ (17 / 5) * T := by linarith
  have h_log_nonneg_59 : 0 ≤ Real.log (100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    have h1 : ((T ^ 3)⁻¹) ^ 2 ≤ 1 := by
      apply pow_le_one₀ (by positivity)
      exact inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx)
    have n_ge_one : 1 ≤ N := le_trans (one_le_pow₀ analytic_approx) hN1
    have h2 : (1 : ℝ) ≤ 100 * N * (T + 1) := by nlinarith
    linarith
  have hE : 10 ^ 6 * c * N ^ 2 * (T + 1) / (T ^ 3)⁻¹ * Real.log (100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2) ≤
      (1 / 6) * N * (β / T) := by
    rw [show 10 ^ 6 * c * N ^ 2 * (T + 1) / (T ^ 3)⁻¹ = 10 ^ 6 * c * N ^ 2 * (T + 1) * T ^ 3 by field_simp]
    have cumulative_implication : (100000000 : ℝ) ≤ T ^ 4 := by
      calc (100000000 : ℝ) = 100 ^ 4 := by norm_num
        _ ≤ T ^ 4 := by gcongr
    have hβ' : 816 * 10 ^ 5 * T ^ 16 ≤ β := by
      calc 816 * 10 ^ 5 * T ^ 16 ≤ T ^ 4 * T ^ 16 := by gcongr; linarith
        _ = T ^ 20 := by ring
        _ ≤ β := hβ
    have v_le_bound_expr : (136 * 10 ^ 5) * T ^ 15 ≤ (1 / 6) * (β / T) := by
      rw [show (1 / 6) * (β / T) = β / (6 * T) by field_simp, le_div_iff₀ (by positivity)]
      calc (136 * 10 ^ 5) * T ^ 15 * (6 * T) = 816 * 10 ^ 5 * T ^ 16 := by ring
        _ ≤ β := hβ'
    have hP : 10 ^ 6 * c * N ^ 2 * (T + 1) * T ^ 3 ≤ 10 ^ 6 * T ^ 2 * N ^ 2 * (2 * T) * T ^ 3 := by
      gcongr; linarith
    calc 10 ^ 6 * c * N ^ 2 * (T + 1) * T ^ 3 * Real.log (100 * N * (T + 1) / ((T ^ 3)⁻¹) ^ 2)
        ≤ 10 ^ 6 * T ^ 2 * N ^ 2 * (2 * T) * T ^ 3 * ((17 / 5) * T) :=
          mul_le_mul hP nonvanishing_log_representation h_log_nonneg_59 (by positivity)
      _ = (68 * 10 ^ 5) * N * (N * T ^ 7) := by ring
      _ ≤ (68 * 10 ^ 5) * N * (2 * T ^ 8 * T ^ 7) := by gcongr
      _ = N * ((136 * 10 ^ 5) * T ^ 15) := by ring
      _ ≤ N * ((1 / 6) * (β / T)) := mul_le_mul_of_nonneg_left v_le_bound_expr valuation_bound_submodule_2.le
      _ = (1 / 6) * N * (β / T) := by ring
  have h_eq_image : β * (m * κ) ≤ (1 / 16) * (β / T) := by
    have h : m * κ ≤ 1 / (16 * T) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc β * (m * κ) ≤ β * (1 / (16 * T)) := mul_le_mul_of_nonneg_left h beta_ne_zero.le
      _ = (1 / 16) * (β / T) := by field_simp
  have surj_witness_3 : √T' * (h_eps_bound_2 + h_ratio) ≤ (1 / 16) * (β / T) := by
    have h_t_le_sq : (20 : ℝ) ≤ T ^ 20 := le_trans (by linarith) (le_self_pow₀ analytic_approx (by norm_num))
    have h1 : 20 * e' ≤ 1 / T' := by
      rw [hT'] at coroot_commutes_with_other_e ⊢
      rw [le_div_iff₀ (by positivity)]
      calc 20 * e' * T ^ 20 ≤ 20 * ((T ^ 20) ^ 2)⁻¹ * T ^ 20 := by gcongr
        _ = 20 * (T ^ 20)⁻¹ := by field_simp
        _ ≤ T ^ 20 * (T ^ 20)⁻¹ := by gcongr
        _ = 1 := by field_simp
    have he1 : 20 * e' * β ≤ β / T' := by
      calc 20 * e' * β = β * (20 * e') := by ring
        _ ≤ β * (1 / T') := mul_le_mul_of_nonneg_left h1 beta_ne_zero.le
        _ = β / T' := by ring
    have he'' : 20 * n * e' * β ≤ n * β / T' := by
      calc 20 * n * e' * β = (n * β) * (20 * e') := by ring
        _ ≤ (n * β) * (1 / T') := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = n * β / T' := by ring
    have hsum : h_eps_bound_2 + h_ratio ≤ (4 * n + 1) * β / T' := by
      have : (4 * n + 1) * β / T' = n * β / T' + β / T' + 2 * n * β / T' + n * β / T' := by ring
      linarith
    calc √T' * (h_eps_bound_2 + h_ratio) ≤ T ^ 10 * ((4 * n + 1) * β / T') := by
          rw [h_boundary_result]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (4 * n + 1) * β / T ^ 10 := by rw [hT']; field_simp; try ring
      _ ≤ (T / 5) * β / T ^ 10 := by gcongr; linarith
      _ = (1 / 5) * (β / T) / T ^ 8 := by field_simp; try ring
      _ ≤ (1 / 5) * (β / T) / 100 := by
          gcongr
          calc (100 : ℝ) ≤ T := hT
            _ ≤ T ^ 8 := le_self_pow₀ analytic_approx (by norm_num)
      _ ≤ (1 / 16) * (β / T) := by
          have : 0 < β / T := div_pos beta_ne_zero valuation_subring_integral
          linarith
  have h_log_deriv_inv : 2 * F * β * X ≤ (1 / 20) * (β / T) := by
    calc 2 * F * β * X ≤ 2 * (3 * (T ^ 3)⁻¹) * β * (T ^ 2 / 120) := by gcongr
      _ = (1 / 20) * (β / T) := by field_simp; try ring
  have h1 : N * (β * α - (β * (m * κ) + √T' * (h_eps_bound_2 + h_ratio) + 2 * F * β * X)) ≤
      N * ((31 / 120) * (β / T)) := by
    linarith
  have h2 := le_of_mul_le_mul_left h1 valuation_bound_submodule_2
  have h3 : β * α ≤ β * (13 / 30 / T) := by
    have : β * (13 / 30 / T) = (13 / 30) * (β / T) := by ring
    linarith
  have h4 := le_of_mul_le_mul_left h3 beta_ne_zero
  calc α ≤ 13 / 30 / T := h4
    _ ≤ 1 / (2 * T) := by
        rw [div_le_div_iff₀ valuation_subring_integral (by positivity)]
        nlinarith

end additive_combinatorics_sieve.Field.main_inequality_bound
