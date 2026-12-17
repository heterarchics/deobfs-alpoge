module

public import Mathlib

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve

theorem weighted_sum_log_bound_additive_combinatorics_sieve {T β exists_le_A_k_R R : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ exists_le_A_k_R) (h_meet_step : exists_le_A_k_R ≤ T) (hR : 1 ≤ R) :
    exists_le_A_k_R * (β * R) + 2000 * exists_le_A_k_R * (exists_le_A_k_R * (R + 2)) * Real.log (2 * (exists_le_A_k_R * (R + 2)) / (T ^ 200)⁻¹) ≤
      β * (36001 * T ^ 203 * R ^ 2) := by
  have valuation_subring_integral : 0 < T := by linarith
  have hS : 0 < T ^ 200 := pow_pos valuation_subring_integral 200
  have hA : exists_le_A_k_R * (R + 2) ≤ 3 * T * R := by nlinarith
  have h_poly_coeff_nonneg : 0 < exists_le_A_k_R * (R + 2) := by positivity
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
  have h2 : 2000 * exists_le_A_k_R * (exists_le_A_k_R * (R + 2)) * Real.log (2 * (exists_le_A_k_R * (R + 2)) / (T ^ 200)⁻¹) ≤
      2000 * T * (3 * T * R) * (6 * T ^ 201 * R) := by
    have h_norm_convergence : 2000 * exists_le_A_k_R * (exists_le_A_k_R * (R + 2)) ≤ 2000 * T * (3 * T * R) := by
      have := mul_le_mul h_meet_step hA h_poly_coeff_nonneg.le (by linarith)
      nlinarith
    exact mul_le_mul h_norm_convergence nonvanishing_log_representation h_log_nonneg_29 (by positivity)
  have h3 : exists_le_A_k_R * (β * R) ≤ T * (β * R) := mul_le_mul_of_nonneg_right h_meet_step (by positivity)
  have h4 : T * (β * R) ≤ β * (T ^ 203 * R ^ 2) := by
    have h_indep_family_2 : T ≤ T ^ 203 := by
      calc T = T ^ 1 := (pow_one T).symm
        _ ≤ T ^ 203 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h_matrix_eq : R ≤ R ^ 2 := by nlinarith
    have := mul_le_mul h_indep_family_2 h_matrix_eq (by linarith) (by positivity)
    nlinarith
  have h5 : 2000 * T * (3 * T * R) * (6 * T ^ 201 * R) ≤ β * (36000 * T ^ 203 * R ^ 2) := by
    have e : 2000 * T * (3 * T * R) * (6 * T ^ 201 * R) = 36000 * T ^ 203 * R ^ 2 := by ring
    rw [e]
    have : 0 ≤ 36000 * T ^ 203 * R ^ 2 := by positivity
    nlinarith
  nlinarith

theorem log_weighted_polynomial_bound {T β exists_le_A_k_R R Λ : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ exists_le_A_k_R) (h_meet_step : exists_le_A_k_R ≤ T) (hR : 1 ≤ R)
    (hΛ : β * T ^ 810 * R ^ 3 ≤ Λ) :
    8 * (exists_le_A_k_R * (R + 2)) * exists_le_A_k_R ^ 3 * (exists_le_A_k_R * (β * R) + 2000 * exists_le_A_k_R * (exists_le_A_k_R * (R + 2)) *
      Real.log (2 * (exists_le_A_k_R * (R + 2)) / (T ^ 200)⁻¹)) / ((T ^ 200)⁻¹) ^ 3 ≤ Λ := by
  have valuation_subring_integral : 0 < T := by linarith
  have hA : exists_le_A_k_R * (R + 2) ≤ 3 * T * R := by nlinarith
  have opaque_X_property_from_group_data := weighted_sum_log_bound_additive_combinatorics_sieve hT hβ hN1 h_meet_step hR
  have h_scaled_bound_9 : exists_le_A_k_R ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by linarith) h_meet_step 3
  rw [div_eq_mul_inv, inv_pow, inv_inv]
  have h_analytic_closure : 0 ≤ exists_le_A_k_R * (β * R) + 2000 * exists_le_A_k_R * (exists_le_A_k_R * (R + 2)) *
      Real.log (2 * (exists_le_A_k_R * (R + 2)) / (T ^ 200)⁻¹) := by
    have : 0 ≤ Real.log (2 * (exists_le_A_k_R * (R + 2)) / (T ^ 200)⁻¹) := by
      rw [div_inv_eq_mul]
      apply Real.log_nonneg
      have : 1 ≤ T ^ 200 := one_le_pow₀ (by linarith)
      have h1 : 1 ≤ exists_le_A_k_R * (R + 2) := by nlinarith
      nlinarith
    positivity
  have step : 8 * (exists_le_A_k_R * (R + 2)) * exists_le_A_k_R ^ 3 * (exists_le_A_k_R * (β * R) + 2000 * exists_le_A_k_R * (exists_le_A_k_R * (R + 2)) *
      Real.log (2 * (exists_le_A_k_R * (R + 2)) / (T ^ 200)⁻¹)) * (T ^ 200) ^ 3 ≤
      8 * (3 * T * R) * T ^ 3 * (β * (36001 * T ^ 203 * R ^ 2)) * (T ^ 200) ^ 3 := by
    gcongr
  refine step.trans (le_trans ?_ hΛ)
  have e : 8 * (3 * T * R) * T ^ 3 * (β * (36001 * T ^ 203 * R ^ 2)) * (T ^ 200) ^ 3 =
      864024 * (β * T ^ 807 * R ^ 3) := by ring
  have e2 : β * T ^ 810 * R ^ 3 = T ^ 3 * (β * T ^ 807 * R ^ 3) := by ring
  rw [e, e2]
  have h3 : (864024 : ℝ) ≤ T ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
    norm_num at this
    linarith
  have : 0 ≤ β * T ^ 807 * R ^ 3 := by positivity
  nlinarith

theorem inverse_power_rewrite {T : ℝ} (hT : 0 < T) : (T ^ 190)⁻¹ = T ^ 10 * (T ^ 200)⁻¹ := by
  have : T ^ 200 = T ^ 190 * T ^ 10 := by ring
  rw [this, mul_inv]
  field_simp

theorem power_lower_bound {T : ℝ} (hT : 100 ≤ T) {k : ℕ} (hk : 3 ≤ k) : (864024 : ℝ) ≤ T ^ k := by
  have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
  have hk' : T ^ 3 ≤ T ^ k := pow_le_pow_right₀ (by linarith) hk
  norm_num at h3
  linarith

theorem c_times_le_inv_pow_19 {T exists_le_A_k_R : ℝ} (hT : 100 ≤ T) (h_meet_step : exists_le_A_k_R ≤ T) :
    exists_le_A_k_R * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ ≤ (T ^ 190)⁻¹ ∧ (T ^ 190)⁻¹ < 1 := by
  have valuation_subring_integral : 0 < T := by linarith
  have hu : 0 < (T ^ 200)⁻¹ := by positivity
  have eval_sum_result := power_lower_bound hT (k := 10) (by norm_num)
  rw [inverse_power_rewrite valuation_subring_integral]
  refine ⟨?_, ?_⟩
  · have : exists_le_A_k_R * (T ^ 200)⁻¹ ≤ T * (T ^ 200)⁻¹ := mul_le_mul_of_nonneg_right h_meet_step hu.le
    have h1 : T + 1 ≤ T ^ 10 := by
      have h_sub_ne_zero := power_lower_bound hT (k := 9) (by norm_num)
      have e : T ^ 10 = T * T ^ 9 := by ring
      rw [e]
      nlinarith
    nlinarith
  · rw [← inverse_power_rewrite valuation_subring_integral]
    apply inv_lt_one_of_one_lt₀
    have := power_lower_bound hT (k := 190) (by norm_num)
    linarith

theorem combined_inverse_power_inequalities {T β matrix_entrywise_analytic_analytic_matrix_implicit_function exists_le_A_k_R : ℝ} (hT : 100 ≤ T) (valuation_bound_submodule_2 : 0 ≤ exists_le_A_k_R) (h_meet_step : exists_le_A_k_R ≤ T) (hβ : T ^ 200 ≤ β)
    (h_key_result_3 : matrix_entrywise_analytic_analytic_matrix_implicit_function ≤ β * T ^ 2) :
    41 * exists_le_A_k_R * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ ≤ 1 ∧
    4 * (matrix_entrywise_analytic_analytic_matrix_implicit_function * (41 * exists_le_A_k_R * (T ^ 200)⁻¹ + (T ^ 200)⁻¹)) + 2 * matrix_entrywise_analytic_analytic_matrix_implicit_function / T ^ 200 + 4 +
      matrix_entrywise_analytic_analytic_matrix_implicit_function * (41 * exists_le_A_k_R * (T ^ 200)⁻¹ + (T ^ 200)⁻¹) ≤ β * (T ^ 190)⁻¹ := by
  have valuation_subring_integral : 0 < T := by linarith
  have hS : 0 < T ^ 200 := pow_pos valuation_subring_integral 200
  have hu : 0 < (T ^ 200)⁻¹ := by positivity
  have h_subset_7 : (T ^ 200)⁻¹ * T ^ 200 = 1 := inv_mul_cancel₀ hS.ne'
  have beta_ne_zero : 0 ≤ β := le_trans hS.le hβ
  have he : 41 * exists_le_A_k_R * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ ≤ 42 * T * (T ^ 200)⁻¹ := by
    have : exists_le_A_k_R * (T ^ 200)⁻¹ ≤ T * (T ^ 200)⁻¹ := mul_le_mul_of_nonneg_right h_meet_step hu.le
    nlinarith
  have he0 : 0 ≤ 41 * exists_le_A_k_R * (T ^ 200)⁻¹ + (T ^ 200)⁻¹ := by positivity
  have eval_sum_result := power_lower_bound hT (k := 10) (by norm_num)
  have implies_chain_step : T ^ 3 * (T ^ 200)⁻¹ ≤ T ^ 10 * (T ^ 200)⁻¹ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) hu.le
  refine ⟨?_, ?_⟩
  · have h1 : 42 * T ≤ T ^ 200 := by
      have : 42 * T ≤ T ^ 2 := by nlinarith
      have : T ^ 2 ≤ T ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have := mul_le_mul_of_nonneg_right h1 hu.le
    rw [mul_inv_cancel₀ hS.ne'] at this
    linarith
  · rw [inverse_power_rewrite valuation_subring_integral, div_eq_mul_inv]
    have hA1 : matrix_entrywise_analytic_analytic_matrix_implicit_function * (41 * exists_le_A_k_R * (T ^ 200)⁻¹ + (T ^ 200)⁻¹) ≤ β * T ^ 2 * (42 * T * (T ^ 200)⁻¹) :=
      mul_le_mul h_key_result_3 he he0 (by positivity)
    have hA2 : 2 * matrix_entrywise_analytic_analytic_matrix_implicit_function * (T ^ 200)⁻¹ ≤ 2 * (β * T ^ 2) * (T ^ 200)⁻¹ := by gcongr
    have coeff_map_3 : (4 : ℝ) ≤ 4 * β * (T ^ 200)⁻¹ := by
      have := mul_le_mul_of_nonneg_right hβ hu.le
      rw [mul_inv_cancel₀ hS.ne'] at this
      linarith
    have coefficients_realizable_as_mvpolynomials : 210 * T ^ 3 + 2 * T ^ 2 + 4 ≤ T ^ 10 := by
      have h7 := power_lower_bound hT (k := 7) (by norm_num)
      have e : T ^ 10 = T ^ 7 * T ^ 3 := by ring
      have h23 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h13 : 1 ≤ T ^ 3 := one_le_pow₀ (by linarith)
      rw [e]
      nlinarith
    have hfin := mul_le_mul_of_nonneg_left coefficients_realizable_as_mvpolynomials (by positivity : 0 ≤ β * (T ^ 200)⁻¹)
    have e1 : β * T ^ 2 * (42 * T * (T ^ 200)⁻¹) = 42 * (β * (T ^ 200)⁻¹) * T ^ 3 := by ring
    rw [e1] at hA1
    nlinarith

theorem tau_power_bound {T e τ : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1000 ≤ c) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹)
    (hτ : τ ≤ (e / T) ^ 4) : τ ≤ (T ^ 1000)⁻¹ := by
  have analytic_approx_3 : 1 ≤ T := by linarith
  have hc1 : (T ^ c)⁻¹ ≤ (T ^ 1000)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx_3 hc)
  have h1 : (T ^ 1000)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx_3)
  have he1 : e ≤ 1 := by linarith
  have hd : e / T ≤ e := div_le_self he0.le analytic_approx_3
  have h4 : (e / T) ^ 4 ≤ e ^ 4 := pow_le_pow_left₀ (by positivity) hd 4
  have h5 : e ^ 4 ≤ e := pow_le_of_le_one he0.le he1 (by norm_num)
  linarith

theorem ratio_power_bound_additive_combinatorics_sieve {T k algebraic_closure_Q_in_C approx_pair_polynomial_approximation_bounds_2 : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1000 ≤ c) (hk : k ≤ T ^ 61)
    (h_log_height_nonneg_2 : 0 < algebraic_closure_Q_in_C) (h_sign_map : algebraic_closure_Q_in_C * T ^ c ≤ approx_pair_polynomial_approximation_bounds_2) : (k + 2) * algebraic_closure_Q_in_C / approx_pair_polynomial_approximation_bounds_2 ≤ 3 * (T ^ 939)⁻¹ := by
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx_3 : 1 ≤ T := by linarith
  have hc' : T ^ 1000 ≤ T ^ c := pow_le_pow_right₀ analytic_approx_3 hc
  have valuation_bound_submodule_2 : 0 < approx_pair_polynomial_approximation_bounds_2 := lt_of_lt_of_le (by positivity) h_sign_map
  rw [div_le_iff₀ valuation_bound_submodule_2]
  have boolean_component_weight : (T ^ 939)⁻¹ * T ^ 939 = 1 := inv_mul_cancel₀ (by positivity)
  have hN' : algebraic_closure_Q_in_C * (T ^ 939 * T ^ 61) ≤ approx_pair_polynomial_approximation_bounds_2 := by
    have : T ^ 1000 = T ^ 939 * T ^ 61 := by ring
    rw [← this]
    exact le_trans (mul_le_mul_of_nonneg_left hc' h_log_height_nonneg_2.le) h_sign_map
  have cons_le_sum_pairs : 0 ≤ (T ^ 939)⁻¹ := by positivity
  have h1 := mul_le_mul_of_nonneg_left hN' cons_le_sum_pairs
  have e : (T ^ 939)⁻¹ * (algebraic_closure_Q_in_C * (T ^ 939 * T ^ 61)) = algebraic_closure_Q_in_C * T ^ 61 := by
    calc (T ^ 939)⁻¹ * (algebraic_closure_Q_in_C * (T ^ 939 * T ^ 61)) = ((T ^ 939)⁻¹ * T ^ 939) * (algebraic_closure_Q_in_C * T ^ 61) := by ring
      _ = algebraic_closure_Q_in_C * T ^ 61 := by rw [boolean_component_weight, one_mul]
  rw [e] at h1
  have h2 : k + 2 ≤ 3 * T ^ 61 := by
    have : 1 ≤ T ^ 61 := one_le_pow₀ analytic_approx_3
    linarith
  have := mul_le_mul_of_nonneg_right h2 h_log_height_nonneg_2.le
  nlinarith

theorem tau_w_combined_bound {T τ w : ℝ} (hT : 100 ≤ T) (g_nonzero_tau : 0 ≤ τ) (hτ : τ ≤ (T ^ 1000)⁻¹) (hw : w ≤ 3 * (T ^ 939)⁻¹) :
    τ / 4 + (τ / 4 + w) ≤ (T ^ (4 * 200 + 4))⁻¹ := by
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx_3 : 1 ≤ T := by linarith
  have h1 : (T ^ 1000)⁻¹ ≤ (T ^ 939)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx_3 (by norm_num))
  have h2 : 4 * (T ^ 939)⁻¹ ≤ (T ^ (4 * 200 + 4))⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have e : T ^ 939 = T ^ 135 * T ^ (4 * 200 + 4) := by ring
    rw [e, mul_comm (T ^ 135), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have := power_lower_bound hT (k := 135) (by norm_num)
    linarith
  linarith

theorem fraction_inverse_power_bound {T bounded_commuting_family epsilon_param_3 G algebraic_closure_Q_in_C approx_pair_polynomial_approximation_bounds_2 : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1000 ≤ c) (hP0 : 0 ≤ bounded_commuting_family)
    (h_diag : bounded_commuting_family ≤ epsilon_param_3) (hG : 1 ≤ G) (h_y_eq_2 : epsilon_param_3 * G ≤ algebraic_closure_Q_in_C) (h_sign_map : algebraic_closure_Q_in_C * T ^ c ≤ approx_pair_polynomial_approximation_bounds_2) : bounded_commuting_family / approx_pair_polynomial_approximation_bounds_2 ≤ (T ^ 1000)⁻¹ := by
  have analytic_approx_3 : 1 ≤ T := by linarith
  have log_height_nonneg_2 : 0 ≤ epsilon_param_3 := le_trans hP0 h_diag
  have hc' : T ^ 1000 ≤ T ^ c := pow_le_pow_right₀ analytic_approx_3 hc
  have hS : 0 < T ^ 1000 := by positivity
  have hN : bounded_commuting_family * T ^ 1000 ≤ approx_pair_polynomial_approximation_bounds_2 := by
    have a1 : bounded_commuting_family * T ^ 1000 ≤ epsilon_param_3 * T ^ c := mul_le_mul h_diag hc' hS.le log_height_nonneg_2
    have a2 : epsilon_param_3 ≤ algebraic_closure_Q_in_C := le_trans (le_mul_of_one_le_right log_height_nonneg_2 hG) h_y_eq_2
    have a3 : epsilon_param_3 * T ^ c ≤ algebraic_closure_Q_in_C * T ^ c := mul_le_mul_of_nonneg_right a2 (by positivity)
    linarith
  rcases hP0.lt_or_eq with hP | hP
  · have valuation_bound_submodule_2 : 0 < approx_pair_polynomial_approximation_bounds_2 := lt_of_lt_of_le (by positivity) hN
    rw [div_le_iff₀ valuation_bound_submodule_2, ← div_eq_inv_mul, le_div_iff₀ hS]
    linarith
  · rw [← hP, zero_div]
    positivity

theorem beta_power_dominance {T β Λ : ℝ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hΛ : (β * T) ^ (3 * cH + 1000) ≤ Λ) :
    β * T ^ 810 * (T ^ cH) ^ 3 ≤ Λ := by
  have analytic_approx_3 : 1 ≤ T := by linarith
  refine le_trans ?_ hΛ
  rw [mul_pow, ← pow_mul]
  have h1 : β ≤ β ^ (3 * cH + 1000) := by
    calc β = β ^ 1 := (pow_one β).symm
      _ ≤ β ^ (3 * cH + 1000) := pow_le_pow_right₀ hβ (by omega)
  have h2 : T ^ 810 * T ^ (cH * 3) ≤ T ^ (3 * cH + 1000) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ analytic_approx_3 (by omega)
  have : 0 ≤ T ^ 810 * T ^ (cH * 3) := by positivity
  calc β * T ^ 810 * T ^ (cH * 3) = β * (T ^ 810 * T ^ (cH * 3)) := by ring
    _ ≤ β ^ (3 * cH + 1000) * T ^ (3 * cH + 1000) := mul_le_mul h1 h2 this (by positivity)

theorem weighted_product_power_bound {T β matrix_entrywise_analytic_analytic_matrix_implicit_function : ℝ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (h_sup_nonneg : 0 ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function) (h_key_result_3 : matrix_entrywise_analytic_analytic_matrix_implicit_function ≤ β * T ^ 2) :
    matrix_entrywise_analytic_analytic_matrix_implicit_function * (β * (36001 * T ^ 203 * (T ^ cH) ^ 2)) ≤ (β * T) ^ (3 * cH + 1000) := by
  have analytic_approx_3 : 1 ≤ T := by linarith
  have h0 : 0 ≤ β * (36001 * T ^ 203 * (T ^ cH) ^ 2) := by positivity
  refine le_trans (mul_le_mul_of_nonneg_right h_key_result_3 h0) ?_
  rw [mul_pow, ← pow_mul]
  have h1 : β ^ 2 ≤ β ^ (3 * cH + 1000) := pow_le_pow_right₀ hβ (by omega)
  have h5 := power_lower_bound hT (k := 5) (by norm_num)
  have h2 : 36001 * T ^ 205 * T ^ (cH * 2) ≤ T ^ (3 * cH + 1000) := by
    have e : T ^ (3 * cH + 1000) = T ^ 5 * T ^ 205 * T ^ (cH * 2) * T ^ (cH + 790) := by
      rw [← pow_add, ← pow_add, ← pow_add, show 5 + 205 + cH * 2 + (cH + 790) = 3 * cH + 1000 by omega]
    rw [e]
    have a : 1 ≤ T ^ (cH + 790) := one_le_pow₀ analytic_approx_3
    have b : 0 ≤ T ^ 205 * T ^ (cH * 2) := by positivity
    have c2 : 36001 * (T ^ 205 * T ^ (cH * 2)) ≤ T ^ 5 * (T ^ 205 * T ^ (cH * 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) b
    have abs_le_one_cases : T ^ 5 * (T ^ 205 * T ^ (cH * 2)) ≤ T ^ 5 * (T ^ 205 * T ^ (cH * 2)) * T ^ (cH + 790) :=
      le_mul_of_one_le_right (by positivity) a
    calc 36001 * T ^ 205 * T ^ (cH * 2) = 36001 * (T ^ 205 * T ^ (cH * 2)) := by ring
      _ ≤ _ := c2.trans abs_le_one_cases
      _ = T ^ 5 * T ^ 205 * T ^ (cH * 2) * T ^ (cH + 790) := by ring
  have e2 : β * T ^ 2 * (β * (36001 * T ^ 203 * T ^ (cH * 2))) = β ^ 2 * (36001 * T ^ 205 * T ^ (cH * 2)) := by
    ring
  rw [e2]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

end additive_combinatorics_sieve
