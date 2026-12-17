module

public import Proofs.root_monotonicity_diophantine

@[expose] public section

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.main_inequality_variants

theorem main_inequality_v1_main_inequality_variants {N h D Θ K n partial_diag_product choice_q_H_pi_bound ε η S A b T q : ℝ} (hN1 : 1 ≤ N) (hh : 0 < h) (h_obtain_mid : D ≤ h * Θ)
    (h_defect_lower_bound : 1 ≤ Θ) (hK0 : 0 ≤ K) (hK : 2 * K ≤ Θ) (quadratic_form_real_part_nonnegativity : 0 ≤ n) (n_le_theta : n ≤ Θ) (hS0 : 0 ≤ S)
    (hE : 100 ≤ partial_diag_product * choice_q_H_pi_bound) (product_le_theta : partial_diag_product * choice_q_H_pi_bound ≤ Θ) (hε0 : 0 ≤ ε) (epsilon_minus_one_mem : ε ≤ 1 / 2) (h_cc_nonzero : 0 ≤ η) (eta_le_one : η ≤ 1 / 10000)
    (hQ : N * h * (S * (A + b)) ≤ N * h * ((K * n) * (5 * n))) (h_log_le_transfer : N * Θ ^ 4 ≤ q ^ 51)
    (hT : 10 ^ 11 * q ^ 51 ≤ T ^ 2) :
    (N * D + h) - N * (h * S * (partial_diag_product * choice_q_H_pi_bound - A - b)) +
        (K + K) * N * h * (20 * (ε + η) * n * (partial_diag_product * choice_q_H_pi_bound) ^ 2 + 10 / (partial_diag_product * choice_q_H_pi_bound)) ≤ h * T ^ 2 / 10 ^ 9 := by
  have valuation_bound_submodule_2 : 0 ≤ N := by linarith
  have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
  have h_e_eq_zero : 0 ≤ partial_diag_product * choice_q_H_pi_bound := by linarith
  have h_nonneg_mul : 0 ≤ N * h := mul_nonneg valuation_bound_submodule_2 hh.le
  have opaque_X_property_from_group_data : 20 * (ε + η) * n * (partial_diag_product * choice_q_H_pi_bound) ^ 2 + 10 / (partial_diag_product * choice_q_H_pi_bound) ≤ 41 * Θ ^ 3 := by
    have n_le_e : n * (partial_diag_product * choice_q_H_pi_bound) ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul n_le_theta (pow_le_pow_left₀ h_e_eq_zero product_le_theta 2) (sq_nonneg _) h_cast_nonneg_4
    have h_separation_3 : (ε + η) * (n * (partial_diag_product * choice_q_H_pi_bound) ^ 2) ≤ n * (partial_diag_product * choice_q_H_pi_bound) ^ 2 :=
      mul_le_of_le_one_left (mul_nonneg quadratic_form_real_part_nonnegativity (sq_nonneg _)) (by linarith)
    have eval_sum_result : 10 / (partial_diag_product * choice_q_H_pi_bound) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h3 : Θ ≤ Θ ^ 3 := by simpa using pow_le_pow_right₀ h_defect_lower_bound (show 1 ≤ 3 by norm_num)
    linarith
  have h_analytic_closure : 0 ≤ 20 * (ε + η) * n * (partial_diag_product * choice_q_H_pi_bound) ^ 2 + 10 / (partial_diag_product * choice_q_H_pi_bound) :=
    add_nonneg (mul_nonneg (mul_nonneg (by linarith) quadratic_form_real_part_nonnegativity) (sq_nonneg _)) (div_nonneg (by norm_num) h_e_eq_zero)
  have hm : (K + K) * N * h * (20 * (ε + η) * n * (partial_diag_product * choice_q_H_pi_bound) ^ 2 + 10 / (partial_diag_product * choice_q_H_pi_bound)) ≤ (Θ * N * h) * (41 * Θ ^ 3) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) valuation_bound_submodule_2) hh.le) opaque_X_property_from_group_data h_analytic_closure
      (mul_nonneg (mul_nonneg h_cast_nonneg_4 valuation_bound_submodule_2) hh.le)
  have f1 : N * D ≤ N * h * Θ := by have := mul_le_mul_of_nonneg_left h_obtain_mid valuation_bound_submodule_2; linarith
  have h_k_nonneg_2 : K * n * n ≤ Θ * Θ * Θ :=
    mul_le_mul (mul_le_mul (by linarith) n_le_theta quadratic_form_real_part_nonnegativity h_cast_nonneg_4) n_le_theta quadratic_form_real_part_nonnegativity (mul_nonneg h_cast_nonneg_4 h_cast_nonneg_4)
  have G_property_6 : N * h * (K * n * n) ≤ N * h * (Θ * Θ * Θ) := mul_le_mul_of_nonneg_left h_k_nonneg_2 h_nonneg_mul
  have pair_five_eq_ex : N * h * Θ ≤ N * h * Θ ^ 4 :=
    mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ h_defect_lower_bound (show 1 ≤ 4 by norm_num)) h_nonneg_mul
  have h_pow_le_mul_2 : N * h * Θ ^ 3 ≤ N * h * Θ ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_defect_lower_bound (by norm_num)) h_nonneg_mul
  have g_satisfies_property_8 : h ≤ N * h * Θ ^ 4 := by
    have : (1 : ℝ) ≤ N * Θ ^ 4 := one_le_mul_of_one_le_of_one_le hN1 (one_le_pow₀ h_defect_lower_bound)
    have := mul_le_mul_of_nonneg_left this hh.le
    linarith
  have g_satisfies_property_9 : h * (N * Θ ^ 4) ≤ h * q ^ 51 := mul_le_mul_of_nonneg_left h_log_le_transfer hh.le
  have pair_product_some_none_is_coord : h * (10 ^ 11 * q ^ 51) ≤ h * T ^ 2 := mul_le_mul_of_nonneg_left hT hh.le
  have h_coeff_eq_3 : 0 ≤ h * q ^ 51 := le_trans (mul_nonneg hh.le (mul_nonneg valuation_bound_submodule_2 (pow_nonneg h_cast_nonneg_4 _))) g_satisfies_property_9
  have hSE : 0 ≤ N * h * S * (partial_diag_product * choice_q_H_pi_bound) := mul_nonneg (mul_nonneg h_nonneg_mul hS0) h_e_eq_zero
  linarith

theorem main_inequality_v2_main_inequality_variants {N h D K n partial_diag_product choice_q_H_pi_bound ε η S A b T option_bool_fin_pair_type : ℝ} (hN1 : 1 ≤ N) (hh : 0 < h) (hK1 : 1 ≤ K) (hn1 : 1 ≤ n)
    (hε0 : 0 ≤ ε) (hE : 100 ≤ partial_diag_product * choice_q_H_pi_bound) (h_dichotomy_right : η * (partial_diag_product * choice_q_H_pi_bound) ^ 2 ≤ 1)
    (hQ : N * h * (S * (A + b)) ≤ N * h * ((K * n) * (5 * n))) (h_t : T ^ 6 * option_bool_fin_pair_type ≤ h) :
    (N * D + h) - N * (h * S * (partial_diag_product * choice_q_H_pi_bound - A - b)) +
        (K + K) * N * h * (20 * (ε + η) * n * (partial_diag_product * choice_q_H_pi_bound) ^ 2 + 10 / (partial_diag_product * choice_q_H_pi_bound)) + T ^ 6 * option_bool_fin_pair_type ≤
      N * (D - h * S * partial_diag_product * choice_q_H_pi_bound) + 1000 * h * K * N * (n ^ 2 + ε * n * (partial_diag_product * choice_q_H_pi_bound) ^ 2) := by
  have valuation_bound_submodule_2 : 0 ≤ N := by linarith
  have quadratic_form_real_part_nonnegativity : 0 ≤ n := by linarith
  have h_nonneg_prod_2 : 0 ≤ K * N * h := mul_nonneg (mul_nonneg (by linarith) valuation_bound_submodule_2) hh.le
  have opaque_X_property_from_group_data : 20 * (ε + η) * n * (partial_diag_product * choice_q_H_pi_bound) ^ 2 + 10 / (partial_diag_product * choice_q_H_pi_bound) ≤ 20 * ε * n * (partial_diag_product * choice_q_H_pi_bound) ^ 2 + 20 * n + 1 / 10 := by
    have h1 : η * (partial_diag_product * choice_q_H_pi_bound) ^ 2 * n ≤ n := mul_le_of_le_one_left quadratic_form_real_part_nonnegativity h_dichotomy_right
    have eval_sum_result : 10 / (partial_diag_product * choice_q_H_pi_bound) ≤ 1 / 10 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hm : (K + K) * N * h * (20 * (ε + η) * n * (partial_diag_product * choice_q_H_pi_bound) ^ 2 + 10 / (partial_diag_product * choice_q_H_pi_bound)) ≤
      (K + K) * N * h * (20 * ε * n * (partial_diag_product * choice_q_H_pi_bound) ^ 2 + 20 * n + 1 / 10) :=
    mul_le_mul_of_nonneg_left opaque_X_property_from_group_data (mul_nonneg (mul_nonneg (by linarith) valuation_bound_submodule_2) hh.le)
  have eta2_over_eta3_cubed : 0 ≤ K * N * h * (ε * n * (partial_diag_product * choice_q_H_pi_bound) ^ 2) := mul_nonneg h_nonneg_prod_2 (mul_nonneg (mul_nonneg hε0 quadratic_form_real_part_nonnegativity) (sq_nonneg _))
  have hn2 : n ≤ n ^ 2 := le_self_pow₀ hn1 (by norm_num)
  have squared_norm_bound_3 : 1 ≤ n ^ 2 := one_le_pow₀ hn1
  have analytic_zeta_polynomial_dependence_result : K * N * h * n ≤ K * N * h * n ^ 2 := mul_le_mul_of_nonneg_left hn2 h_nonneg_prod_2
  have integer_null_vector_existence_result : K * N * h ≤ K * N * h * n ^ 2 := le_mul_of_one_le_right h_nonneg_prod_2 squared_norm_bound_3
  have auxiliary_lie_divisor_coefficient_bound : h ≤ K * N * h * n ^ 2 := by
    have : (1 : ℝ) ≤ K * N * n ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK1 hN1) squared_norm_bound_3
    have := mul_le_mul_of_nonneg_left this hh.le
    linarith
  have h_k_nonneg_2 : N * h * ((K * n) * (5 * n)) = 5 * (K * N * h * n ^ 2) := by ring
  linarith

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.main_inequality_variants
