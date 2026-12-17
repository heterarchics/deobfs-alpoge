module
public import Mathlib

@[expose] public section

namespace additive_combinatorics_sieve.Field.field_galois_approximation.field_theta_lift_bounds

theorem log_expression_bounds {T β exists_le_A_k_R supported_by_K_only R : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ exists_le_A_k_R) (h_meet_step : exists_le_A_k_R ≤ T)
    (hc0 : 0 ≤ supported_by_K_only) (h_case : supported_by_K_only ≤ T) (hR : 1 ≤ R) :
    0 ≤ exists_le_A_k_R * (β * R) + supported_by_K_only * exists_le_A_k_R * (exists_le_A_k_R * (R + 2)) * Real.log (2 * (exists_le_A_k_R * (R + 2)) / (T ^ 200)⁻¹) ∧
    exists_le_A_k_R * (β * R) + supported_by_K_only * exists_le_A_k_R * (exists_le_A_k_R * (R + 2)) * Real.log (2 * (exists_le_A_k_R * (R + 2)) / (T ^ 200)⁻¹) ≤
      β * (19 * T ^ 204 * R ^ 2) := by
  have valuation_subring_integral : 0 < T := by linarith
  have hS : 0 < T ^ 200 := pow_pos valuation_subring_integral 200
  have hA : exists_le_A_k_R * (R + 2) ≤ 3 * T * R := by nlinarith
  have hA1 : 1 ≤ exists_le_A_k_R * (R + 2) := by nlinarith
  have h_log_nonneg_29 : 0 ≤ Real.log (2 * (exists_le_A_k_R * (R + 2)) / (T ^ 200)⁻¹) := by
    rw [div_inv_eq_mul]
    apply Real.log_nonneg
    have : 1 ≤ T ^ 200 := one_le_pow₀ (by linarith)
    nlinarith
  have nonvanishing_log_representation : Real.log (2 * (exists_le_A_k_R * (R + 2)) / (T ^ 200)⁻¹) ≤ 6 * T ^ 201 * R := by
    rw [div_inv_eq_mul]
    refine (Real.log_le_self (by positivity)).trans ?_
    have h1 : T ^ 201 = T * T ^ 200 := by ring
    rw [h1]
    have := mul_le_mul_of_nonneg_right hA hS.le
    nlinarith
  set auxiliary_structure_hypotheses_transcendence_flatness_framework := Real.log (2 * (exists_le_A_k_R * (R + 2)) / (T ^ 200)⁻¹) with h_indicator_sum
  have pow_le_house_pow : supported_by_K_only * exists_le_A_k_R ≤ T * T := mul_le_mul h_case h_meet_step (by linarith) valuation_subring_integral.le
  have h_aeval_ne_zero_2 : 0 ≤ supported_by_K_only * exists_le_A_k_R := mul_nonneg hc0 (by linarith)
  have h_product_bound : supported_by_K_only * exists_le_A_k_R * (exists_le_A_k_R * (R + 2)) ≤ T * T * (3 * T * R) :=
    mul_le_mul pow_le_house_pow hA (by linarith) (by positivity)
  have h_product_nonneg : 0 ≤ supported_by_K_only * exists_le_A_k_R * (exists_le_A_k_R * (R + 2)) := mul_nonneg h_aeval_ne_zero_2 (by linarith)
  have h2 : supported_by_K_only * exists_le_A_k_R * (exists_le_A_k_R * (R + 2)) * auxiliary_structure_hypotheses_transcendence_flatness_framework ≤ T * T * (3 * T * R) * (6 * T ^ 201 * R) :=
    mul_le_mul h_product_bound nonvanishing_log_representation h_log_nonneg_29 (by positivity)
  have h_pow_le_pow_30 : 0 ≤ supported_by_K_only * exists_le_A_k_R * (exists_le_A_k_R * (R + 2)) * auxiliary_structure_hypotheses_transcendence_flatness_framework := mul_nonneg h_product_nonneg h_log_nonneg_29
  have h3 : exists_le_A_k_R * (β * R) ≤ T * (β * R) := mul_le_mul_of_nonneg_right h_meet_step (by positivity)
  have t_pow_bound_2 : 0 ≤ exists_le_A_k_R * (β * R) := by positivity
  have e : T * T * (3 * T * R) * (6 * T ^ 201 * R) = 18 * (T ^ 204 * R ^ 2) := by ring
  have h_indep_family_2 : T ≤ T ^ 204 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 204 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_matrix_eq : R ≤ R ^ 2 := by nlinarith
  have h4 : T * R ≤ T ^ 204 * R ^ 2 := mul_le_mul h_indep_family_2 h_matrix_eq (by linarith) (by positivity)
  have h_log_height_nonneg_3 : 0 ≤ T ^ 204 * R ^ 2 := by positivity
  have h5 : 18 * (T ^ 204 * R ^ 2) ≤ 18 * (β * (T ^ 204 * R ^ 2)) := by
    have := mul_le_mul_of_nonneg_right hβ h_log_height_nonneg_3
    linarith
  have reduction_coordinate_height_dichotomy : T * (β * R) = β * (T * R) := by ring
  have h7 : β * (T * R) ≤ β * (T ^ 204 * R ^ 2) := mul_le_mul_of_nonneg_left h4 (by linarith)
  refine ⟨by linarith, ?_⟩
  have e2 : β * (19 * T ^ 204 * R ^ 2) = β * (T ^ 204 * R ^ 2) + 18 * (β * (T ^ 204 * R ^ 2)) := by ring
  rw [e2]
  linarith

theorem cubic_log_expression_bound {T β exists_le_A_k_R lifted_derivation supported_by_K_only R : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ exists_le_A_k_R) (h_meet_step : exists_le_A_k_R ≤ T)
    (moller_character_formula : 0 ≤ lifted_derivation) (h_moller_2 : lifted_derivation ≤ T) (hc0 : 0 ≤ supported_by_K_only) (h_case : supported_by_K_only ≤ T) (hR : 1 ≤ R) :
    lifted_derivation * (8 * (exists_le_A_k_R * (R + 2)) * exists_le_A_k_R ^ 3 * (exists_le_A_k_R * (β * R) + supported_by_K_only * exists_le_A_k_R * (exists_le_A_k_R * (R + 2)) *
      Real.log (2 * (exists_le_A_k_R * (R + 2)) / (T ^ 200)⁻¹))) / ((T ^ 200)⁻¹) ^ 3 ≤ β * (T ^ 1000 * R ^ 3) := by
  obtain ⟨hI0, hI⟩ := log_expression_bounds hT hβ hN1 h_meet_step hc0 h_case hR
  have valuation_subring_integral : 0 < T := by linarith
  have hA : exists_le_A_k_R * (R + 2) ≤ 3 * T * R := by nlinarith
  have h_poly_coeff_nonneg : 0 ≤ exists_le_A_k_R * (R + 2) := by nlinarith
  have h_scaled_bound_9 : exists_le_A_k_R ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by linarith) h_meet_step 3
  rw [div_eq_mul_inv, inv_pow, inv_inv]
  set I := exists_le_A_k_R * (β * R) + supported_by_K_only * exists_le_A_k_R * (exists_le_A_k_R * (R + 2)) * Real.log (2 * (exists_le_A_k_R * (R + 2)) / (T ^ 200)⁻¹) with eq_i_def
  have h1 : 8 * (exists_le_A_k_R * (R + 2)) * exists_le_A_k_R ^ 3 ≤ 8 * (3 * T * R) * T ^ 3 :=
    mul_le_mul (by linarith) h_scaled_bound_9 (by positivity) (by positivity)
  have eval_sum_result : 0 ≤ 8 * (exists_le_A_k_R * (R + 2)) * exists_le_A_k_R ^ 3 := mul_nonneg (by linarith) (by positivity)
  have h2 : 8 * (exists_le_A_k_R * (R + 2)) * exists_le_A_k_R ^ 3 * I ≤ 8 * (3 * T * R) * T ^ 3 * (β * (19 * T ^ 204 * R ^ 2)) :=
    mul_le_mul h1 hI hI0 (by positivity)
  have h3 : lifted_derivation * (8 * (exists_le_A_k_R * (R + 2)) * exists_le_A_k_R ^ 3 * I) ≤
      T * (8 * (3 * T * R) * T ^ 3 * (β * (19 * T ^ 204 * R ^ 2))) :=
    mul_le_mul h_moller_2 h2 (mul_nonneg eval_sum_result hI0) valuation_subring_integral.le
  have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (T ^ 200) ^ 3)
  refine h4.trans ?_
  have e : T * (8 * (3 * T * R) * T ^ 3 * (β * (19 * T ^ 204 * R ^ 2))) * (T ^ 200) ^ 3 =
      456 * T ^ 809 * (β * R ^ 3) := by ring
  rw [e]
  have h_pow_lower_bound_3 : (456 : ℝ) ≤ T ^ 191 := by
    have : T ^ 2 ≤ T ^ 191 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have h5 : 456 * T ^ 809 ≤ T ^ 1000 := by
    have e2 : T ^ 1000 = T ^ 809 * T ^ 191 := by ring
    rw [e2]
    have := mul_le_mul_of_nonneg_left h_pow_lower_bound_3 (pow_pos valuation_subring_integral 809).le
    linarith
  have := mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ β * R ^ 3)
  have g_inverse_lipschitz : β * (T ^ 1000 * R ^ 3) = T ^ 1000 * (β * R ^ 3) := by ring
  rw [g_inverse_lipschitz]
  exact this

theorem linear_log_expression_bound {T β exists_le_A_k_R supported_by_K_only matrix_entrywise_analytic_analytic_matrix_implicit_function R : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ exists_le_A_k_R) (h_meet_step : exists_le_A_k_R ≤ T)
    (hc0 : 0 ≤ supported_by_K_only) (h_case : supported_by_K_only ≤ T) (h_sup_nonneg : 0 ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function) (h_key_result_3 : matrix_entrywise_analytic_analytic_matrix_implicit_function ≤ β * T ^ 2) (hR : 1 ≤ R) :
    matrix_entrywise_analytic_analytic_matrix_implicit_function * (exists_le_A_k_R * (β * R) + supported_by_K_only * exists_le_A_k_R * (exists_le_A_k_R * (R + 2)) *
      Real.log (2 * (exists_le_A_k_R * (R + 2)) / (T ^ 200)⁻¹)) ≤ β ^ 2 * (T ^ 1000 * R ^ 3) := by
  obtain ⟨hI0, hI⟩ := log_expression_bounds hT hβ hN1 h_meet_step hc0 h_case hR
  have valuation_subring_integral : 0 < T := by linarith
  have h1 := mul_le_mul h_key_result_3 hI hI0 (by positivity)
  refine h1.trans ?_
  have e : β * T ^ 2 * (β * (19 * T ^ 204 * R ^ 2)) = β ^ 2 * (19 * T ^ 206 * R ^ 2) := by ring
  rw [e]
  have u_pow_pos : 19 * T ^ 206 ≤ T ^ 1000 := by
    have e2 : T ^ 1000 = T ^ 206 * T ^ 794 := by ring
    have : T ^ 2 ≤ T ^ 794 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h' : (19 : ℝ) ≤ T ^ 794 := by nlinarith
    rw [e2]
    have := mul_le_mul_of_nonneg_left h' (pow_pos valuation_subring_integral 206).le
    linarith
  have sq_le_cube : R ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ hR (by norm_num)
  have h2 : 19 * T ^ 206 * R ^ 2 ≤ T ^ 1000 * R ^ 3 :=
    mul_le_mul u_pow_pos sq_le_cube (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem cubic_log_bound_with_power_lambda {T β exists_le_A_k_R lifted_derivation supported_by_K_only Λ : ℝ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ exists_le_A_k_R) (h_meet_step : exists_le_A_k_R ≤ T)
    (moller_character_formula : 0 ≤ lifted_derivation) (h_moller_2 : lifted_derivation ≤ T) (hc0 : 0 ≤ supported_by_K_only) (h_case : supported_by_K_only ≤ T) (hΛ : (β * T) ^ (3 * cH + 1000) ≤ Λ) :
    lifted_derivation * (8 * (exists_le_A_k_R * (T ^ cH + 2)) * exists_le_A_k_R ^ 3 * (exists_le_A_k_R * (β * T ^ cH) + supported_by_K_only * exists_le_A_k_R * (exists_le_A_k_R * (T ^ cH + 2)) *
      Real.log (2 * (exists_le_A_k_R * (T ^ cH + 2)) / (T ^ 200)⁻¹))) / ((T ^ 200)⁻¹) ^ 3 ≤ Λ := by
  have hR : 1 ≤ T ^ cH := one_le_pow₀ (by linarith)
  refine (cubic_log_expression_bound hT hβ hN1 h_meet_step moller_character_formula h_moller_2 hc0 h_case hR).trans (le_trans ?_ hΛ)
  have valuation_subring_integral : 0 < T := by linarith
  have hb : β ≤ β ^ (3 * cH + 1000) := by
    have := pow_le_pow_right₀ hβ (show 1 ≤ 3 * cH + 1000 by omega)
    simpa using this
  have e : (β * T) ^ (3 * cH + 1000) = β ^ (3 * cH + 1000) * (T ^ 1000 * (T ^ cH) ^ 3) := by
    rw [mul_pow, ← pow_mul, pow_add T]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

theorem linear_log_bound_with_power {T β exists_le_A_k_R supported_by_K_only matrix_entrywise_analytic_analytic_matrix_implicit_function : ℝ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ exists_le_A_k_R) (h_meet_step : exists_le_A_k_R ≤ T)
    (hc0 : 0 ≤ supported_by_K_only) (h_case : supported_by_K_only ≤ T) (h_sup_nonneg : 0 ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function) (h_key_result_3 : matrix_entrywise_analytic_analytic_matrix_implicit_function ≤ β * T ^ 2) :
    matrix_entrywise_analytic_analytic_matrix_implicit_function * (exists_le_A_k_R * (β * T ^ cH) + supported_by_K_only * exists_le_A_k_R * (exists_le_A_k_R * (T ^ cH + 2)) *
      Real.log (2 * (exists_le_A_k_R * (T ^ cH + 2)) / (T ^ 200)⁻¹)) ≤ (β * T) ^ (3 * cH + 1000) := by
  have hR : 1 ≤ T ^ cH := one_le_pow₀ (by linarith)
  refine (linear_log_expression_bound hT hβ hN1 h_meet_step hc0 h_case h_sup_nonneg h_key_result_3 hR).trans ?_
  have valuation_subring_integral : 0 < T := by linarith
  have hb : β ^ 2 ≤ β ^ (3 * cH + 1000) := pow_le_pow_right₀ hβ (by omega)
  have e : (β * T) ^ (3 * cH + 1000) = β ^ (3 * cH + 1000) * (T ^ 1000 * (T ^ cH) ^ 3) := by
    rw [mul_pow, ← pow_mul, pow_add T]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

end additive_combinatorics_sieve.Field.field_galois_approximation.field_theta_lift_bounds
