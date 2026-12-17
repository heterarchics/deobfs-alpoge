module
public import Proofs.lattice_encoding_bounds
public import Proofs.clipping_lemma
public import Proofs.valuation_ordering_property
public import Proofs.predicate_height_bounds
public import Proofs.cardinality_log_bound_3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.lattice_sieve_existence

open spectral_character_approximation.Base additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.Filter spectral_character_approximation.pairing_pattern_structure

namespace sigma_bound_parameter_inequalities

theorem existence_of_sigma_bound {Θ κ m lam_eq algebraic_height_bounds_3 : ℝ} (hΘ : 100 ≤ Θ) (h_kappa_ge_one : 1 ≤ κ) (kappa_le_theta : κ ≤ Θ) (hm1 : 1 ≤ m)
    (h_m_le_theta : m ≤ Θ) (h_lambda_nonneg : 0 ≤ lam_eq) (h_mem_cast : lam_eq ≤ Θ) (term_kwgmbk : 0 ≤ algebraic_height_bounds_3) (h_elem_bound : algebraic_height_bounds_3 + 2 ≤ Θ) :
    ∃ σ : ℝ, 1 ≤ σ ∧ σ ≤ Θ ^ 3 ∧
      κ * (m + 1) * (lam_eq + (algebraic_height_bounds_3 + 2) * m + (algebraic_height_bounds_3 + 2) * Real.log (κ * m)) ≤ σ ^ 2 := by
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_one_le_kappa_m : (1 : ℝ) ≤ κ * m := one_le_mul_of_one_le_of_one_le h_kappa_ge_one hm1
  have h_log_nonneg_33 : 0 ≤ Real.log (κ * m) := Real.log_nonneg h_one_le_kappa_m
  have log_kappa_m_bound : Real.log (κ * m) ≤ Θ ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < κ * m)
    have h2 : κ * m ≤ Θ * Θ := mul_le_mul kappa_le_theta h_m_le_theta (by linarith) (by linarith)
    nlinarith
  have h_analytic_closure : 0 ≤ lam_eq + (algebraic_height_bounds_3 + 2) * m + (algebraic_height_bounds_3 + 2) * Real.log (κ * m) := by positivity
  have opaque_X_property_from_group_data : lam_eq + (algebraic_height_bounds_3 + 2) * m + (algebraic_height_bounds_3 + 2) * Real.log (κ * m) ≤ 3 * Θ ^ 3 := by
    have h1 : (algebraic_height_bounds_3 + 2) * m ≤ Θ * Θ := mul_le_mul h_elem_bound h_m_le_theta (by linarith) (by linarith)
    have h2 : (algebraic_height_bounds_3 + 2) * Real.log (κ * m) ≤ Θ * Θ ^ 2 := mul_le_mul h_elem_bound log_kappa_m_bound h_log_nonneg_33 (by linarith)
    have h3 : Θ ≤ Θ ^ 3 := le_self_pow₀ h_defect_lower_bound (by norm_num)
    have h4 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
    have e1 : Θ * Θ = Θ ^ 2 := by ring
    have e2 : Θ * Θ ^ 2 = Θ ^ 3 := by ring
    linarith
  have hQ : κ * (m + 1) * (lam_eq + (algebraic_height_bounds_3 + 2) * m + (algebraic_height_bounds_3 + 2) * Real.log (κ * m)) + 1 ≤ (Θ ^ 3) ^ 2 := by
    have h1 : κ * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul kappa_le_theta (by linarith) (by linarith) (by linarith)
    have h2 : κ * (m + 1) * (lam_eq + (algebraic_height_bounds_3 + 2) * m + (algebraic_height_bounds_3 + 2) * Real.log (κ * m)) ≤
        Θ * (2 * Θ) * (3 * Θ ^ 3) := mul_le_mul h1 opaque_X_property_from_group_data h_analytic_closure (by positivity)
    have h5 : (1 : ℝ) ≤ Θ ^ 5 := one_le_pow₀ h_defect_lower_bound
    have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_right hΘ (by positivity : (0 : ℝ) ≤ Θ ^ 5)
    have e1 : Θ * (2 * Θ) * (3 * Θ ^ 3) = 6 * Θ ^ 5 := by ring
    have e2 : Θ * Θ ^ 5 = (Θ ^ 3) ^ 2 := by ring
    linarith
  have h_log_height_nonneg_2 : 0 ≤ κ * (m + 1) * (lam_eq + (algebraic_height_bounds_3 + 2) * m + (algebraic_height_bounds_3 + 2) * Real.log (κ * m)) := by positivity
  refine ⟨Real.sqrt (κ * (m + 1) * (lam_eq + (algebraic_height_bounds_3 + 2) * m + (algebraic_height_bounds_3 + 2) * Real.log (κ * m)) + 1), ?_, ?_, ?_⟩
  · simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤
      κ * (m + 1) * (lam_eq + (algebraic_height_bounds_3 + 2) * m + (algebraic_height_bounds_3 + 2) * Real.log (κ * m)) + 1)
  · calc _ ≤ Real.sqrt ((Θ ^ 3) ^ 2) := Real.sqrt_le_sqrt hQ
      _ = Θ ^ 3 := Real.sqrt_sq (by positivity)
  · rw [Real.sq_sqrt (by linarith)]; linarith

theorem simple_fraction_inequalities {m Λ e E : ℝ} (hm1 : 1 ≤ m) (h_norm_nonzero : 0 ≤ Λ) (he : 0 ≤ e) (hE : 0 ≤ E) :
    (5 * m)⁻¹ * (Λ + 2 * (5 * m)) ≤ Λ + 2 ∧ (5 * m)⁻¹ * e ≤ e + E := by
  have hc1 : (5 * m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have preservation : (5 * m)⁻¹ * (5 * m) = 1 := inv_mul_cancel₀ (by positivity)
  have h1 := mul_le_mul_of_nonneg_right hc1 h_norm_nonzero
  have h2 := mul_le_mul_of_nonneg_right hc1 he
  have e1 : (5 * m)⁻¹ * (Λ + 2 * (5 * m)) = (5 * m)⁻¹ * Λ + 2 * ((5 * m)⁻¹ * (5 * m)) := by ring
  refine ⟨?_, ?_⟩
  · rw [e1, preservation]; linarith
  · linarith

set_option maxHeartbeats 800000 in
theorem composite_parameter_bounds {T h Θ m σ R' D o : ℝ} (ω : prime_weight_structure) (hT : 100 ≤ T) (hΘ : 100 ≤ Θ)
    (h_third_3 : Θ ^ 1300 ≤ T) (t_pow_le_h_3 : T ^ 1300 ≤ h) (h_log_bound_51 : Real.log (h * T) ≤ Θ)
    (hw : (h * T) ^ 1300 ≤ ω.Λ) (hm1 : 1 ≤ m) (h_m_le_theta : m ≤ Θ) (hσ1 : 1 ≤ σ) (h_sigma_theta_unit : σ ≤ Θ ^ 3)
    (hR1 : 1 ≤ R') (hRT : R' ≤ T ^ (1 / 2 : ℝ)) (hD0 : 0 ≤ D) (h_derivative_extension : D ≤ h * T) (ho : 0 ≤ o) :
    parameter_constraints_predicate_height_bounds ((h * T) ^ 9) (T ^ 2) T⁻¹ ∧ (5 * m)⁻¹ ≤ T ^ 2 ∧ 5 * m ≤ T ^ 2 ∧ R' ≤ T ^ 2 ∧ σ ≤ T ^ 2 ∧
    D ≤ (h * T) ^ 9 / 10 ^ 9 ∧
    R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 ≤ T ^ 2 ∧
    D + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) ≤ (h * T) ^ 9 / 10 ^ 9 ∧
    R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 + T⁻¹ ≤ T ^ 2 ∧
    D + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) ≤
      (h * T) ^ 9 / 10 ^ 9 ∧
    (5 * m)⁻¹ * (R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 + T⁻¹) + T⁻¹ ≤ R' + Θ ^ 5 ∧
    (5 * m)⁻¹ * (D + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9)) +
      (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) ≤ (5 * m)⁻¹ * D + T ^ 1300 ∧
    (5 * m)⁻¹ * (o + (2 * (5 * m) + 1) * T⁻¹ + 2 * T⁻¹) + T⁻¹ ≤ o + T ^ (-(49 / 50 : ℝ)) := by
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have theta_pow_le_u : ∀ k : ℕ, k ≤ 1300 → Θ ^ k ≤ T := fun k hk => (pow_le_pow_right₀ h_defect_lower_bound hk).trans h_third_3
  have h_t_le_pow_3 : T ≤ T ^ 1300 := le_self_pow₀ analytic_approx (by norm_num)
  have height_product_bound : T ≤ h := h_t_le_pow_3.trans t_pow_le_h_3
  have norm_le_one_2 : (1 : ℝ) ≤ h := by linarith
  have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) < h := by linarith
  have one_le_ht : (1 : ℝ) ≤ h * T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
  have h_witness_24 : T ≤ h * T := le_mul_of_one_le_left valuation_subring_integral.le norm_le_one_2
  have h_u_exists : Real.log T ≤ Θ := (Real.log_le_log valuation_subring_integral h_witness_24).trans h_log_bound_51
  have h_scaled_bound_le_threshold : Θ ≤ T := by simpa using theta_pow_le_u 1 (by norm_num)
  have theta_cubed_bound : Θ ^ 3 ≤ T := theta_pow_le_u 3 (by norm_num)
  have h_theta_ineq : Θ ^ 6 ≤ T := theta_pow_le_u 6 (by norm_num)
  have t_plus_s1_ne : (10 : ℝ) ^ 10 ≤ T := by
    have : (100 : ℝ) ^ 5 ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hΘ 5
    have h5 : Θ ^ 5 ≤ T := theta_pow_le_u 5 (by norm_num)
    norm_num at this ⊢; linarith
  have h_indep_family_2 : 100 * T ≤ T ^ 2 := by
    calc 100 * T ≤ T * T := mul_le_mul_of_nonneg_right hT valuation_subring_integral.le
      _ = T ^ 2 := by ring
  have inv_pos_bound : 0 < T⁻¹ := inv_pos.mpr valuation_subring_integral
  have h_inv_t_le_one_2 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ analytic_approx
  have threshold_x : σ ≤ T := h_sigma_theta_unit.trans theta_cubed_bound
  have h_le_t_2 : R' ≤ T := by
    have := Real.rpow_le_rpow_of_exponent_le analytic_approx (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at this; linarith
  have sieve_card_bound : parameter_constraints_predicate_height_bounds ((h * T) ^ 9) (T ^ 2) T⁻¹ := by
    have h_sub_ne_zero : h * T ≤ (h * T) ^ 9 := le_self_pow₀ one_le_ht (by norm_num)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith
    · have := pow_le_pow_left₀ (by norm_num) t_plus_s1_ne 2
      norm_num at this ⊢; linarith
    · have h1 : T ^ 2 ≤ (h * T) ^ 2 := pow_le_pow_left₀ valuation_subring_integral.le h_witness_24 2
      have h2 : (h * T) ^ 2 ≤ (h * T) ^ 9 := pow_le_pow_right₀ one_le_ht (by norm_num)
      linarith
    · have h1 : (T ^ 2) ^ 8 ≤ (T * T) ^ 9 := by
        have e1 : (T ^ 2) ^ 8 = T ^ 16 := by ring
        have e2 : (T * T) ^ 9 = T ^ 18 := by ring
        rw [e1, e2]; exact pow_le_pow_right₀ analytic_approx (by norm_num)
      have h2 : (T * T) ^ 9 ≤ (h * T) ^ 9 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right height_product_bound valuation_subring_integral.le) 9
      linarith
    · rw [one_div]; exact inv_anti₀ valuation_subring_integral (by linarith only [h_indep_family_2, hT])
    · exact h_inv_t_le_one_2
    · refine ⟨ω, ?_⟩
      rw [← pow_mul]
      exact (pow_le_pow_right₀ one_le_ht (by norm_num)).trans hw
  have log_ratio_nonneg_3 : 0 ≤ Real.log (σ / T⁻¹) := by
    rw [div_inv_eq_mul]; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hσ1 analytic_approx)
  have log_ratio_bound_4 : Real.log (σ / T⁻¹) ≤ 2 * Θ := by
    rw [div_inv_eq_mul]
    have h1 : Real.log (σ * T) ≤ Real.log (T * T) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right threshold_x valuation_subring_integral.le)
    have h2 : Real.log (T * T) = 2 * Real.log T := by
      rw [Real.log_mul (by positivity) (by positivity)]; ring
    linarith only [h1, h2, h_u_exists]
  have hP0 : 0 ≤ σ * (1 + Real.log (σ / T⁻¹)) := by positivity
  have hP : σ * (1 + Real.log (σ / T⁻¹)) ≤ Θ ^ 3 * (3 * Θ) :=
    mul_le_mul h_sigma_theta_unit (by linarith) (by linarith) (by positivity)
  have mul_le_mul_right_3 : 5 * m * (σ * (1 + Real.log (σ / T⁻¹))) ≤ 5 * Θ * (Θ ^ 3 * (3 * Θ)) :=
    mul_le_mul (by linarith) hP hP0 (by positivity)
  have h_power_ineq_9 : 100 * Θ ^ 5 ≤ Θ ^ 6 := by
    have := mul_le_mul_of_nonneg_right hΘ (by positivity : (0 : ℝ) ≤ Θ ^ 5)
    have e : Θ * Θ ^ 5 = Θ ^ 6 := by ring
    linarith
  have h_theta_power_bound_3 : 100 * Θ ^ 4 ≤ Θ ^ 5 := by
    have := mul_le_mul_of_nonneg_right hΘ (by positivity : (0 : ℝ) ≤ Θ ^ 4)
    have e : Θ * Θ ^ 4 = Θ ^ 5 := by ring
    linarith
  have nonvanishing_product_lambda_action_and_filtration : 5 * Θ * (Θ ^ 3 * (3 * Θ)) = 15 * Θ ^ 5 := by ring
  have h_b_eval_eq : Θ ^ 3 * (3 * Θ) = 3 * Θ ^ 4 := by ring
  have inverse_complexity_factor : R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 =
      R' + 20 * (5 * m * (σ * (1 + Real.log (σ / T⁻¹)))) + 1 := by ring
  have norm_inv_two_real_le_one : R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 ≤ 5 * T := by
    rw [inverse_complexity_factor]; linarith only [h_le_t_2, mul_le_mul_right_3, nonvanishing_product_lambda_action_and_filtration, h_power_ineq_9, h_theta_ineq, analytic_approx]
  have h_large_prime : Real.log ((h * T) ^ 9) = 9 * Real.log (h * T) := by
    rw [Real.log_pow]; push_cast; ring
  have log_nonneg_12 : 0 ≤ Real.log (h * T) := Real.log_nonneg one_le_ht
  have s_pow_le_l : 0 ≤ (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) := by rw [h_large_prime]; positivity
  have c6_norm_bound : (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) ≤ T ^ 13 := by
    rw [h_large_prime]
    have e : (T ^ 2) ^ 6 = T ^ 12 := by ring
    rw [e]
    have h_nine_le_sq : 9 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have mf_height_exponent_bound : Θ ^ 2 ≤ T := theta_pow_le_u 2 (by norm_num)
    have bilinear_vanishing_main_implication : Θ * Θ = Θ ^ 2 := by ring
    have h_sub_ne_zero : 9 * Real.log (h * T) ≤ T := by linarith only [h_nine_le_sq, mf_height_exponent_bound, bilinear_vanishing_main_implication, h_log_bound_51]
    calc T ^ 12 * (9 * Real.log (h * T)) ≤ T ^ 12 * T := mul_le_mul_of_nonneg_left h_sub_ne_zero (by positivity)
      _ = T ^ 13 := by ring
  have h_sqrt_bound_25 : h * T ^ 17 ≤ (h * T) ^ 9 := by
    have z_sub_x_ne_zero : T ^ 8 ≤ h ^ 8 := pow_le_pow_left₀ valuation_subring_integral.le height_product_bound 8
    have e1 : (h * T) ^ 9 = h * h ^ 8 * T ^ 9 := by ring
    have e2 : h * T ^ 17 = h * T ^ 8 * T ^ 9 := by ring
    rw [e1, e2]; gcongr
  have ht_pow_bound : 10 * (h * T ^ 16) ≤ (h * T) ^ 9 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    have e : h * T ^ 17 = (h * T ^ 16) * T := by ring
    have h0 : 0 ≤ h * T ^ 16 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left t_plus_s1_ne h0, h_sqrt_bound_25, e]
  have h_cd_positive : ∀ k : ℕ, k ≤ 16 → T ^ k ≤ h * T ^ 16 := fun k hk =>
    (pow_le_pow_right₀ analytic_approx hk).trans (le_mul_of_one_le_left (by positivity) norm_le_one_2)
  have ht_le_ht_pow16 : h * T ≤ h * T ^ 16 := by
    have h2 : T ≤ T ^ 16 := le_self_pow₀ analytic_approx (by norm_num)
    exact mul_le_mul_of_nonneg_left h2 height_bound_with_discriminant_height_and_lattice_definitions.le
  have approx_element_exist : T ^ 13 ≤ h * T ^ 16 := h_cd_positive 13 (by norm_num)
  have h_power_ineq_7 : 3 * T ^ 13 ≤ T ^ 1300 := by
    have h1 : 3 * T ^ 13 ≤ T ^ 14 := by
      have h3 := mul_le_mul_of_nonneg_left (by linarith : (3 : ℝ) ≤ T) (pow_pos valuation_subring_integral 13).le
      have e : T ^ 14 = T ^ 13 * T := by ring
      linarith only [h3, e]
    exact h1.trans (pow_le_pow_right₀ analytic_approx (by norm_num))
  have h_six_pow_bound : (6 : ℝ) ^ 50 ≤ T :=
    (pow_le_pow_left₀ (by norm_num) (by linarith : (6 : ℝ) ≤ Θ) 50).trans (theta_pow_le_u 50 (by norm_num))
  have reduction_coordinate_height_dichotomy : (6 : ℝ) ≤ T ^ (1 / 50 : ℝ) := by
    have nonzero_weight_existence_main_implication_chains_2 : ((6 : ℝ) ^ 50) ^ (1 / 50 : ℝ) = 6 := by
      rw [show (1 / 50 : ℝ) = ((50 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    rw [← nonzero_weight_existence_main_implication_chains_2]
    exact Real.rpow_le_rpow (by positivity) h_six_pow_bound (by norm_num)
  have h_one_le_t_pow_2 : T ^ (-(49 / 50 : ℝ)) = T ^ (1 / 50 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add valuation_subring_integral]; norm_num
  have h_inv_le_pow : 6 * T⁻¹ ≤ T ^ (-(49 / 50 : ℝ)) := by
    rw [h_one_le_t_pow_2]; exact mul_le_mul_of_nonneg_right reduction_coordinate_height_dichotomy inv_pos_bound.le
  have hc0 : (0 : ℝ) ≤ (5 * m)⁻¹ := by positivity
  have hc1 : (5 * m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have preservation : (5 * m)⁻¹ * (5 * m) = 1 := inv_mul_cancel₀ (by positivity)
  have h_nonneg_power : 0 ≤ h * T ^ 16 := by positivity
  have theta_pow_four_pos : (1 : ℝ) ≤ Θ ^ 4 := one_le_pow₀ h_defect_lower_bound
  refine ⟨sieve_card_bound, hc1.trans (one_le_pow₀ analytic_approx), by linarith only [h_m_le_theta, h_scaled_bound_le_threshold, h_indep_family_2, hT],
    by linarith only [h_le_t_2, h_indep_family_2, hT], by linarith only [threshold_x, h_indep_family_2, hT],
    by linarith only [h_derivative_extension, ht_le_ht_pow16, ht_pow_bound, h_nonneg_power], by linarith only [norm_inv_two_real_le_one, h_indep_family_2, hT],
    by linarith only [h_derivative_extension, ht_le_ht_pow16, c6_norm_bound, approx_element_exist, ht_pow_bound, h_nonneg_power], by linarith only [norm_inv_two_real_le_one, h_inv_t_le_one_2, h_indep_family_2, hT],
    by linarith only [h_derivative_extension, ht_le_ht_pow16, c6_norm_bound, approx_element_exist, ht_pow_bound, h_nonneg_power], ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right hc1 (by linarith : (0 : ℝ) ≤ R')
    have h2 := mul_le_mul_of_nonneg_right hc1 (by positivity : (0 : ℝ) ≤ 1 + T⁻¹)
    have h4 : (5 * m)⁻¹ * (R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 + T⁻¹) =
        (5 * m)⁻¹ * R' + 20 * ((5 * m)⁻¹ * (5 * m) * (σ * (1 + Real.log (σ / T⁻¹)))) +
          (5 * m)⁻¹ * (1 + T⁻¹) := by ring
    rw [h4, preservation, one_mul]
    linarith only [h1, h2, hP, h_b_eval_eq, h_inv_t_le_one_2, h_theta_power_bound_3, theta_pow_four_pos]
  · have h1 := mul_le_mul_of_nonneg_right hc1 (add_nonneg s_pow_le_l s_pow_le_l)
    have h4 : (5 * m)⁻¹ * (D + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9)) =
        (5 * m)⁻¹ * D + (5 * m)⁻¹ * ((T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) +
          (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9)) := by ring
    rw [h4]
    linarith only [h1, c6_norm_bound, h_power_ineq_7]
  · have h1 := mul_le_mul_of_nonneg_right hc1 ho
    have h2 := mul_le_mul_of_nonneg_right hc1 inv_pos_bound.le
    have h4 : (5 * m)⁻¹ * (o + (2 * (5 * m) + 1) * T⁻¹ + 2 * T⁻¹) =
        (5 * m)⁻¹ * o + 2 * ((5 * m)⁻¹ * (5 * m)) * T⁻¹ + 3 * ((5 * m)⁻¹ * T⁻¹) := by ring
    rw [h4, preservation]
    linarith only [h1, h2, h_inv_le_pow]

end sigma_bound_parameter_inequalities

theorem main_lattice_reduction (hH : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∀ algebraic_height_bounds_3 cs : ℕ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context)
    (h η ε Θ : ℝ) (m κ kl uniform_zero_bound N R : ℕ) [NeZero N], ∀ hS : lattice_parameter_constraints ce C c B x sc h η ε Θ m κ kl uniform_zero_bound N R,
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), bounded_injective_encoding algebraic_height_bounds_3 𝓔 N →
    ∀ (U δ e₁ S Λ e R' D o : ℝ),
      (N : ℝ) * (algebraic_height_bounds_3 : ℝ) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      S ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log 𝓔.card + Fintype.card (is_norm_on_R2 κ m) * Real.log N ≤ S →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) →
      0 ≤ δ → 0 ≤ e₁ → 0 ≤ e → 0 ≤ o →
      (∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) → (N : ℝ) * (algebraic_height_bounds_3 : ℝ) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 * (h * sc.T) ^ c ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q → Real.log Q ≤ U →
        ∀ J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc Q ((masked_matrix_lattice_encoding_matrix_bounds η m α.2).iterative_join h η),
          Le (shift_encoding_mod_q 𝓔 N Q) (approximation_data_field_sieve_construction.smul (m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (filter_refinement (w := w) 𝓔 N (base_height_threshold h) R)
            (δ * Real.sqrt (Fintype.card (is_norm_on_R2 κ m)))) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (algebraic_height_bounds_3 : ℝ) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 * sc.T ^ cs ≤ N →
          ((algebraic_height_bounds_3 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc N₁ (weighted_sum_indicator_sieve_approximation_main_theorems hS.extract_lattice_config kl kl uniform_zero_bound α), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
          Le (shift_modular (𝓔 := 𝓔) (N₁ := N₁)) (filter_refinement (w := w) 𝓔 N (base_height_threshold h) R) (approximation_data_field_sieve_construction.smul (5 * m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)) e₁) →
      valuation_ordering_property (filter_refinement (w := w) 𝓔 N (base_height_threshold h) R) S Λ e → shift_invariance_bounds (filter_refinement (w := w) 𝓔 N (base_height_threshold h) R) R' D o →
      valuation_ordering_property (scaled_pushforward_modulus (w := w) 𝓔 N (base_height_threshold h) R) S (Λ + 2) (e + zmod_equidistribution_main.sieve_decay_power sc 9) ∧
        shift_invariance_bounds (scaled_pushforward_modulus (w := w) 𝓔 N (base_height_threshold h) R) (R' + Θ ^ C) ((5 * m : ℝ)⁻¹ * D + sc.T ^ c) (o + sc.T ^ (-(49 / 50 : ℝ))) := by
  refine ⟨0, fun ce _ algebraic_height_bounds_3 cs => ⟨algebraic_height_bounds_3 + 20, 1300, ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl uniform_zero_bound N R _ hS 𝓔 h_empty U δ e₁ S Λ e R' D o _ _ _ _ hSc h_norm_nonzero _ hD0 h_derivative_extension hR1 hRT _ _ he ho _ _
    hMod h_intro_var_28
  have hC : ((algebraic_height_bounds_3 + 20 : ℕ) : ℝ) = (algebraic_height_bounds_3 : ℝ) + 20 := by push_cast; ring
  have h_c_le_theta := hS.c_le_theta
  rw [hC] at h_c_le_theta
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith [hS.hundred_le_Theta]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
  have kappa_ge_one : 1 ≤ κ := by
    have hε := hS.ε_pos
    have h_epsilon_eq_inv : 1 ≤ ε⁻¹ := by rw [← one_div, le_div_iff₀ hε]; linarith [hS.epsilon_upper_bound_one_over_hundred]
    have h1 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ h_epsilon_eq_inv
    have h2 : (1 : ℝ) ≤ κ := by rw [hS.kappa_threshold]; exact h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have h_kappa_ge_one : (1 : ℝ) ≤ κ := by exact_mod_cast kappa_ge_one
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have h_lambda_nonneg : 0 ≤ Real.log N := Real.log_nonneg hN1
  obtain ⟨σ, hσ1, h_sigma_theta_unit, h_alg_indep_ext⟩ := sigma_bound_parameter_inequalities.existence_of_sigma_bound hS.hundred_le_Theta h_kappa_ge_one hS.kappa_le_theta_2 hm1 hS.m_le_theta h_lambda_nonneg hS.lattice_norm_exp_bound
    (Nat.cast_nonneg algebraic_height_bounds_3) (by linarith)
  have hcard : Real.log (Fintype.card (lifted_state 𝓔 N)) ≤ σ ^ 2 :=
    (cardinality_log_upper_bound.log_card_fiber_bound algebraic_height_bounds_3 𝓔 N hS.m_pos kappa_ge_one h_empty).trans h_alg_indep_ext
  obtain ⟨sieve_card_bound, hc1, rho_cont_diff, valuation_compat, h_linarith_bound, moller_column_decomposition, norm_inv_two_real_le_one, modular_difference_expression_derivative, h_cubic_identity_2, h_poly_expr, h_matrix_eq, h_d_mul_d_inv, h_final_component⟩ :=
    sigma_bound_parameter_inequalities.composite_parameter_bounds sc.ω sc.sc_T_lower_bound hS.hundred_le_Theta hS.theta_c_le_t hS.transcendental_adjoin_dedekind_finite.t_pow_le_h hS.log_scale_bound hS.transcendental_adjoin_dedekind_finite.scale_bound hm1 hS.m_le_theta hσ1 h_sigma_theta_unit
      hR1 hRT hD0 h_derivative_extension ho
  have pow_le_pow_6 : Θ ^ 5 ≤ Θ ^ (algebraic_height_bounds_3 + 20) := pow_le_pow_right₀ h_defect_lower_bound (by omega)
  have h_card_embeddings : Real.log (Fintype.card ↥𝓔) ≤ S := by
    rw [Fintype.card_coe]
    have : 0 ≤ (Fintype.card (is_norm_on_R2 κ m) : ℝ) * Real.log N := mul_nonneg (Nat.cast_nonneg _) h_lambda_nonneg
    linarith
  haveI : Nonempty ↥𝓔 := h_empty.1.to_subtype
  have h_sum_bound_3 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := by unfold zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_nonneg (by linarith [sc.sc_T_lower_bound]) _
  have infimum_related_value := sigma_bound_parameter_inequalities.simple_fraction_inequalities hm1 h_norm_nonzero he h_sum_bound_3
  refine ⟨?_, ?_⟩
  ·
    unfold scaled_pushforward_modulus
    refine monotone_predicate_height_bounds_3 (smul_preserves_property_predicate_height_bounds ((5 * m : ℝ≥0)⁻¹) (push_preserves_property (pullback_predicate_height_bounds (matrix_word_data.equiv_is_valid _)
      (map_preserves_property_predicate_height_bounds (5 * m : ℝ≥0) Prod.fst h_card_embeddings hMod)))) ?_ ?_
    · simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using infimum_related_value.1
    · simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using infimum_related_value.2
  ·
    unfold scaled_pushforward_modulus
    refine predicate_monotone_upper_predicate_height_bounds (predicate_smul_bound sieve_card_bound ((5 * m : ℝ≥0)⁻¹) ?c1 ?real_inequality_convexity h_poly_expr
      (predicate_push_bound sieve_card_bound ?r2 modular_difference_expression_derivative (predicate_preserved_under_map (matrix_word_data.equiv_is_valid _)
        (predicate_compose_map_bound sieve_card_bound (5 * m : ℝ≥0) ?product_triple_le Prod.fst hσ1 h_linarith_bound ?hH valuation_compat moller_column_decomposition h_intro_var_28)))) ?R ?D ?O
    case hH =>
      intro X hX
      open entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure in
      exact (entropy_deterministic_map hX.1 fun ω ω' h => by simp only [h]).trans ((uniform_random_variable.H hX).le.trans hcard)
    case c1 => simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using hc1
    case product_triple_le => simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using rho_cont_diff
    case r2 => simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using norm_inv_two_real_le_one
    case real_inequality_convexity => simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using h_cubic_identity_2
    case R =>
      simp only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
      exact h_matrix_eq.trans (add_le_add (le_refl R') pow_le_pow_6)
    case D => simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using h_d_mul_d_inv
    case O => simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using h_final_component

end spectral_character_approximation.Base.lattice_sieve_existence
