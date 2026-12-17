module
public import Proofs.log_theta_power_bounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.bounded_index_compression.polynomial_theta_error_bounds

theorem complex_polynomial_inequality_polynomial_theta_error_bounds {h N M L P C D lie_algebra_map_structure r_real n T is_pow_of_succ : ℝ} (hP : 1 ≤ P) (hN : 1 ≤ N) (hM : 1 ≤ M) (hn : 2 ≤ n)
    (hC : 1 ≤ C) (hh : 0 < h) (hD0 : 0 ≤ D) (hD : D ≤ h * M * lie_algebra_map_structure) (h_sum_elim_comp : 0 ≤ lie_algebra_map_structure) (nu_map_le_sub : 0 ≤ r_real)
    (hL : M * (1200 * n + 1) * P ≤ 640000 * L) (hlg : 0 ≤ is_pow_of_succ) (hT : T ^ 6 * is_pow_of_succ * 10 ^ 12 ≤ h) :
    N * (P * ((1200 * n + 1) * D + C * h * (M * (1200 * n + 1)) * (1202 * n) * (r_real + 1) + h) + T ^ 6 * is_pow_of_succ) +
        3 * T ^ 6 * is_pow_of_succ ≤ h * (N * L) * (10 ^ 12 * (C + 1) * (lie_algebra_map_structure + n * r_real + n)) := by
  have valuation_bound_submodule_2 : 0 ≤ N := by linarith
  have hP0 : 0 ≤ P := by linarith
  have omega1_relation : 0 ≤ M := by linarith
  have hK0 : 0 ≤ 1200 * n + 1 := by linarith
  have valuation_compat_3 : 0 ≤ C := by linarith
  have quadratic_form_real_part_nonnegativity : 0 ≤ n := by linarith
  have h_log_height_nonneg_2 : 0 ≤ h * N * M * (1200 * n + 1) * P :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hh.le valuation_bound_submodule_2) omega1_relation) hK0) hP0
  have h1 : N * (P * ((1200 * n + 1) * D)) ≤ h * N * M * (1200 * n + 1) * P * lie_algebra_map_structure := by
    have h_nonneg_prod_9 : 0 ≤ N * P * (1200 * n + 1) := mul_nonneg (mul_nonneg valuation_bound_submodule_2 hP0) hK0
    have := mul_le_mul_of_nonneg_left hD h_nonneg_prod_9
    calc N * (P * ((1200 * n + 1) * D)) = N * P * (1200 * n + 1) * D := by ring
      _ ≤ N * P * (1200 * n + 1) * (h * M * lie_algebra_map_structure) := this
      _ = h * N * M * (1200 * n + 1) * P * lie_algebra_map_structure := by ring
  have kt_bound : 1 ≤ M * (1200 * n + 1) := by nlinarith
  have lower_bound_mnp : 1 ≤ M * (1200 * n + 1) * P := by nlinarith
  have h3 : N * (P * h) ≤ h * N * M * (1200 * n + 1) * P := by
    have nonneg_product_5 : 0 ≤ N * P * h := mul_nonneg (mul_nonneg valuation_bound_submodule_2 hP0) hh.le
    have := mul_le_mul_of_nonneg_left kt_bound nonneg_product_5
    calc N * (P * h) = N * P * h * 1 := by ring
      _ ≤ N * P * h * (M * (1200 * n + 1)) := this
      _ = h * N * M * (1200 * n + 1) * P := by ring
  have valuation_power_ratio_2 : 0 ≤ T ^ 6 * is_pow_of_succ := mul_nonneg (by positivity) hlg
  have h_t : T ^ 6 * is_pow_of_succ ≤ h / 10 ^ 12 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have h_div_nonneg : 0 ≤ h / 10 ^ 12 := div_nonneg hh.le (by norm_num)
  have h4 : N * (T ^ 6 * is_pow_of_succ) + 3 * (T ^ 6 * is_pow_of_succ) ≤ h * N * M * (1200 * n + 1) * P := by
    have h_nonneg_mul : N * h ≤ h * N * M * (1200 * n + 1) * P := by
      have := mul_le_mul_of_nonneg_left lower_bound_mnp (mul_nonneg valuation_bound_submodule_2 hh.le)
      calc N * h = N * h * 1 := by ring
        _ ≤ N * h * (M * (1200 * n + 1) * P) := this
        _ = h * N * M * (1200 * n + 1) * P := by ring
    have a1 : N * (T ^ 6 * is_pow_of_succ) ≤ N * (h / 10 ^ 12) := mul_le_mul_of_nonneg_left h_t valuation_bound_submodule_2
    have a2 : h / 10 ^ 12 ≤ N * (h / 10 ^ 12) := le_mul_of_one_le_left h_div_nonneg hN
    have a3 : N * (h / 10 ^ 12) = N * h / 10 ^ 12 := by ring
    have a_le_t_minus_invR_times_J_with_Q : 0 ≤ N * h := mul_nonneg valuation_bound_submodule_2 hh.le
    linarith
  have hE : 0 ≤ lie_algebra_map_structure + n * r_real + n := by nlinarith [mul_nonneg quadratic_form_real_part_nonnegativity nu_map_le_sub]
  have hX : 0 ≤ h * N * (10 ^ 12 * (C + 1) * (lie_algebra_map_structure + n * r_real + n)) :=
    mul_nonneg (mul_nonneg hh.le valuation_bound_submodule_2) (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hE)
  have hR : h * N * M * (1200 * n + 1) * P * (1562500 * (C + 1) * (lie_algebra_map_structure + n * r_real + n)) ≤
      h * (N * L) * (10 ^ 12 * (C + 1) * (lie_algebra_map_structure + n * r_real + n)) := by
    have hL' := mul_le_mul_of_nonneg_left hL hX
    have e1 : h * N * M * (1200 * n + 1) * P * (1562500 * (C + 1) * (lie_algebra_map_structure + n * r_real + n)) =
        h * N * (10 ^ 12 * (C + 1) * (lie_algebra_map_structure + n * r_real + n)) * (M * (1200 * n + 1) * P) / 640000 := by ring
    have e2 : h * (N * L) * (10 ^ 12 * (C + 1) * (lie_algebra_map_structure + n * r_real + n)) =
        h * N * (10 ^ 12 * (C + 1) * (lie_algebra_map_structure + n * r_real + n)) * (640000 * L) / 640000 := by ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right hL' (by norm_num)
  have opaque_X_property_from_group_data : lie_algebra_map_structure + 1202 * n * C * (r_real + 1) + 2 ≤ 1562500 * (C + 1) * (lie_algebra_map_structure + n * r_real + n) := by
    nlinarith [mul_nonneg valuation_compat_3 h_sum_elim_comp, mul_nonneg (mul_nonneg quadratic_form_real_part_nonnegativity valuation_compat_3) nu_map_le_sub, mul_nonneg quadratic_form_real_part_nonnegativity nu_map_le_sub,
      mul_nonneg quadratic_form_real_part_nonnegativity valuation_compat_3]
  have hfin := mul_le_mul_of_nonneg_left opaque_X_property_from_group_data h_log_height_nonneg_2
  have eval_rename_sum_inr_eq_aeval_map : N * (P * (C * h * (M * (1200 * n + 1)) * (1202 * n) * (r_real + 1))) =
      1202 * n * C * (r_real + 1) * (h * N * M * (1200 * n + 1) * P) := by ring
  have bounded_rational_projection_from_linear_map : N * (P * ((1200 * n + 1) * D + C * h * (M * (1200 * n + 1)) * (1202 * n) * (r_real + 1) + h) +
      T ^ 6 * is_pow_of_succ) + 3 * T ^ 6 * is_pow_of_succ = N * (P * ((1200 * n + 1) * D)) +
      N * (P * (C * h * (M * (1200 * n + 1)) * (1202 * n) * (r_real + 1))) + N * (P * h) +
      (N * (T ^ 6 * is_pow_of_succ) + 3 * (T ^ 6 * is_pow_of_succ)) := by ring
  have bounded_height_and_index_main_implication : h * N * M * (1200 * n + 1) * P * (lie_algebra_map_structure + 1202 * n * C * (r_real + 1) + 2) =
      h * N * M * (1200 * n + 1) * P * lie_algebra_map_structure + 1202 * n * C * (r_real + 1) * (h * N * M * (1200 * n + 1) * P) +
      h * N * M * (1200 * n + 1) * P + h * N * M * (1200 * n + 1) * P := by ring
  rw [bounded_rational_projection_from_linear_map, eval_rename_sum_inr_eq_aeval_map]
  linarith

end spectral_character_approximation.main_sieve_estimate.bounded_index_compression.polynomial_theta_error_bounds
