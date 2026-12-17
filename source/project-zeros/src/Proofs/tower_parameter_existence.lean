module

public import Proofs.feasible_parameter_existence

@[expose] public section

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.multivariate_growth_bound.approx_condition_D

set_option maxHeartbeats 800000 in
theorem std_consequences (C₀ T h Θ Λ r M L R sign_order_encard_bounds o S σ ϖ : ℝ) (K : ℕ) (D ch w_measure C_valuation_submodule_constructions_2 polynomial_approximation_and_separation is_valuation_weight_element valuation_ratio_condition_valuation_dependent_determinant option_elim_extend ν : ℝ) (h_compact_covering : K = ⌈1000 * C₀⌉₊ + 1) (hC₀ : 1 ≤ C₀) (hT : 100 ≤ T) (hΘ : 100 ≤ Θ)
    (h_scaled_bound_le_threshold : Θ ^ (10000 * K) ≤ T) (height_product_bound : T ^ (10000 * K) ≤ h) (hΛ : (h * T) ^ (10000 * K) ≤ Λ)
    (h_mem_t : Real.log (h * T) ≤ Θ) (hr : 1 ≤ r) (hrM : r + 1 ≤ M) (h_card_bound_59 : M ≤ Θ) (complexification_tensor_lift : 1 ≤ L) (h_log_neg_2 : L ≤ Θ)
    (h_remaining_23 : 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T) * (2 / 5 * h) ≤ sign_order_encard_bounds)
    (h_extra_15 : sign_order_encard_bounds ≤ 2 / 5 * h * Θ ^ (1000 * C₀)) (hR : 1 ≤ R) (h_eq_image : o ≤ T ^ (-(6 / 10 : ℝ)))
    (hSd : S = (h * T) ^ 3) (sigma_threshold : σ = Real.sqrt (M * L) + 1) (varpi_def : ϖ = 2 / 5 * h)
    (hD0 : 0 ≤ D) (hD1 : D ≤ h * T) (h_pred_trace : 0 ≤ ch) (h_ch : ch ≤ (r + 1) ^ 2) (h_o_nonneg : 0 ≤ o) (h_nonneg_12 : 0 ≤ w_measure)
    (h_one_le_nu : w_measure ≤ R + o) (val_submodule_eq : C_valuation_submodule_constructions_2 = (r + 1) ^ 2 * (R + T⁻¹))
    (derivation_eq : polynomial_approximation_and_separation = ch * D + (r + 1) ^ 2 * T ^ 6 * Real.log S)
    (h_nonvanishing_frame : is_valuation_weight_element = C_valuation_submodule_constructions_2 + 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) + r + 2)
    (h_closure : valuation_ratio_condition_valuation_dependent_determinant = polynomial_approximation_and_separation + (r + 2) * T ^ 6 * Real.log S)
    (h_option_elim_eq : option_elim_extend = (r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹) (h_fourth_component_11 : ν = Real.sqrt (r ^ 3) * w_measure) :
    ∃ Q u X Y : ℝ, flow_structure.feasibility_conditions_feasible_parameter_existence C₀ T h Θ Λ r M L R sign_order_encard_bounds o S σ ϖ K Q u X Y ∧
      (r + 1 ≤ Q) ∧ (r + 2 ≤ Q) ∧ ((r + 1) ^ 2 ≤ Q ^ 2) ∧ (T ^ 6 * Real.log S ≤ 3 * Q * Y) ∧
      (0 ≤ T ^ 6 * Real.log S) ∧ ((r + 1) ^ 2 * (R + 1) ≤ T) ∧
      ((r + 1) ^ 2 * (D + T ^ 6 * Real.log S) ≤ S / 10 ^ 9) ∧ (0 ≤ C_valuation_submodule_constructions_2) ∧
      (0 ≤ 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹))) ∧
      (20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) ≤ 20 * Q ^ 3) ∧ (C_valuation_submodule_constructions_2 ≤ 2 * Q ^ 3) ∧ (0 ≤ is_valuation_weight_element) ∧
      (is_valuation_weight_element ≤ Q ^ 4) ∧ (0 ≤ valuation_ratio_condition_valuation_dependent_determinant) ∧ (valuation_ratio_condition_valuation_dependent_determinant ≤ Q ^ 4 * Y) ∧ (valuation_ratio_condition_valuation_dependent_determinant ≤ S / 10 ^ 9) ∧ (0 ≤ option_elim_extend) ∧
      (option_elim_extend ≤ 5 * Q ^ 2 * u⁻¹) ∧ (option_elim_extend ≤ 1) ∧ (ϖ * (4 * is_valuation_weight_element + 4 * option_elim_extend + 2) + 4 ≤ sign_order_encard_bounds) ∧
      (sign_order_encard_bounds / ϖ + 4 * is_valuation_weight_element + 4 * option_elim_extend + 10 ≤ T) ∧ (0 ≤ ν) ∧ (w_measure ≤ 2 * Q) ∧ (ν ≤ 2 * Q ^ 3) ∧
      (ν + option_elim_extend + 1 ≤ 3 * Q ^ 3) ∧ (0 ≤ ν + option_elim_extend + 1) ∧ (ϖ * (ν + option_elim_extend + 1) ^ 2 ≤ 9 * Q ^ 6 * Y) ∧
      (10 * valuation_ratio_condition_valuation_dependent_determinant + ϖ * (ν + option_elim_extend + 1) ^ 2 + sign_order_encard_bounds * Real.log (6 * sign_order_encard_bounds) / ϖ + T ^ 6 * Real.log S ≤ Q ^ 7 * Y) ∧
      (0 ≤ 10 * valuation_ratio_condition_valuation_dependent_determinant + ϖ * (ν + option_elim_extend + 1) ^ 2 + sign_order_encard_bounds * Real.log (6 * sign_order_encard_bounds) / ϖ + T ^ 6 * Real.log S) ∧
      (C₀ * (10 * valuation_ratio_condition_valuation_dependent_determinant + ϖ * (ν + option_elim_extend + 1) ^ 2 + sign_order_encard_bounds * Real.log (6 * sign_order_encard_bounds) / ϖ + T ^ 6 * Real.log S) ≤ S / 10 ^ 9) := by
  obtain ⟨Q, u, X, Y, hA⟩ := flow_structure.std_consequences C₀ T h Θ Λ r M L R sign_order_encard_bounds o S σ ϖ K h_compact_covering hC₀ hT hΘ h_scaled_bound_le_threshold height_product_bound hΛ h_mem_t hr hrM h_card_bound_59 complexification_tensor_lift h_log_neg_2 h_remaining_23 h_extra_15 hR h_eq_image hSd sigma_threshold varpi_def
  refine ⟨Q, u, X, Y, hA, ?_⟩
  unfold flow_structure.feasibility_conditions_feasible_parameter_existence at hA
  obtain ⟨hq_exists, hud, h_deriv_continuous, h_diff_at_4, hK, h_defect_lower_bound, valuation_subring_integral, analytic_approx, hr0, valuation_compat_3, mf_height_exponent_bound, h_entropy_bound_6, h_log_height_nonneg_2, h_q_plus_one_bound, h_theta_le_q_2, hQp,
      prime_le_pb, hQs, h_q_le_t, h_pow_le_h, height_bound_with_discriminant_height_and_lattice_definitions, norm_le_one_2, height_of_finite_family_nonneg, height_eq_one_when_in_ring, h_varpi_ne_zero, varpi_le_h, h_sc_bound_2, deficiency_eq_one, h_obtained_6, h_submodule_pow_le, h_inv_mul_2,
      hu0, q_rewrite, hu1, hu_basis, h_inv_pos_3, h_u_le_pow13, inv_u_le_one, htu, height_bounded_of_strict, h_pow_eq_4, q_pow_n_inv_le_one, log_t_ge_one, one_le_ht, h_u_exists, h_large_prime,
      h_log_s_nonneg, h_log_bound_19, ml_nonneg, mul_le_sq, hs0, pfaffian_as_determinant_of_submatrix, hs1, h_support_subset_7, hσ1, h_alg_indep_ext, threshold_x, is_homogeneous, h_log_nonneg_13, log_sigma_le, h_lam_nonneg,
      log_bound_44, norm_inv_two_real_le_one, entropy_subadditive_bound, h_sqrt_log_nonneg, h_x_times_varpi, rational_submodule_ext, c0_le_q, h_height_nonneg_3, sign_order_bound, h_div_le_q, h_sign_nonneg, h_tower, h_log_bound_75, log_bound_inequality,
      h_sign_order_bound, h_sum_pos, sqrt_ge_one, sqrt_le_self_3, h_cubic_identity_2, h_sqrt_bound_13, h_sqrt_bound_7, h_sqrt_r_sq, valuation_power_ratio_2, one_le_pow_t, log_height_nonneg, h_ht_le_y, t_pow_le_y, h_denom_bound_2,
      h_r_bound_le_qy, hS, h_growth_conditions, hTS, h_t8_le_s, h_t_sq_ge_9, s_pow_le_lambda⟩ := hA
  have h_xy_bound : r + 1 ≤ Q := by linarith
  have h_factor_2 : r + 2 ≤ Q := by linarith
  have hq_extra : (r + 1) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by linarith) h_xy_bound 2
  have h_last_component_24 : T ^ 6 * Real.log S ≤ 3 * Q * Y := by
    linarith [mul_le_mul_of_nonneg_left h_log_bound_19 valuation_power_ratio_2.le,
      mul_le_mul_of_nonneg_left t_pow_le_y (by linarith : (0 : ℝ) ≤ 3 * Q)]
  have eval_identity : 0 ≤ T ^ 6 * Real.log S := mul_nonneg valuation_power_ratio_2.le h_log_s_nonneg
  have mv_polynomial_evaluation_identity : (r + 1) ^ 2 * (R + 1) ≤ T := by
    calc (r + 1) ^ 2 * (R + 1) ≤ Q ^ 2 * (2 * Q) :=
          mul_le_mul hq_extra (by linarith) (by linarith) (sq_nonneg Q)
      _ = 2 * Q ^ 3 := by ring
      _ ≤ Q ^ 4 := hQs 3 2 (by norm_num)
      _ ≤ T := hQp 4 (by norm_num)
  have mv_polynomial_condition : (r + 1) ^ 2 * (D + T ^ 6 * Real.log S) ≤ S / 10 ^ 9 := by
    have e1 : D + T ^ 6 * Real.log S ≤ 4 * Q * Y := by
      linarith [mul_le_mul_of_nonneg_right h_q_plus_one_bound log_height_nonneg]
    calc (r + 1) ^ 2 * (D + T ^ 6 * Real.log S) ≤ Q ^ 2 * (4 * Q * Y) :=
          mul_le_mul hq_extra e1 (add_nonneg hD0 eval_identity) (sq_nonneg Q)
      _ = 4 * Q ^ 3 * Y := by ring
      _ ≤ Q ^ 11 * Y :=
          mul_le_mul_of_nonneg_right ((hQs 3 4 (by norm_num)).trans (prime_le_pb 4 11 (by norm_num))) log_height_nonneg
      _ ≤ S / 10 ^ 9 := h_growth_conditions
  have h_nonneg_product_14 : 0 ≤ C_valuation_submodule_constructions_2 := by rw [val_submodule_eq]; exact mul_nonneg (sq_nonneg _) (by linarith)
  have h_remaining_31 : 0 ≤ 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h_last_cond_4 : 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) ≤ 20 * Q ^ 3 := by
    have a1 : (r + 1) * σ ≤ Q * Q := mul_le_mul h_xy_bound h_alg_indep_ext (by linarith) h_log_height_nonneg_2.le
    have a2 : (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) ≤ Q * Q * Q :=
      mul_le_mul a1 log_bound_44 (by linarith) (mul_pos h_log_height_nonneg_2 h_log_height_nonneg_2).le
    linarith
  have h_extra_bound_7 : C_valuation_submodule_constructions_2 ≤ 2 * Q ^ 3 := by
    rw [val_submodule_eq]
    calc (r + 1) ^ 2 * (R + T⁻¹) ≤ Q ^ 2 * (2 * Q) :=
          mul_le_mul hq_extra (by linarith) (by linarith) (sq_nonneg Q)
      _ = 2 * Q ^ 3 := by ring
  have valuation_compat_2 : 0 ≤ is_valuation_weight_element := by rw [h_nonvanishing_frame]; linarith
  have eval_identity_2 : is_valuation_weight_element ≤ Q ^ 4 := by
    rw [h_nonvanishing_frame]
    have choice_2_aI1_n1_le_k0_2T : 23 * Q ^ 3 ≤ Q ^ 4 := hQs 3 23 (by norm_num)
    have choice_a_n1_bound : Q ≤ Q ^ 3 := le_self_pow₀ h_q_plus_one_bound (by norm_num)
    linarith
  have elliptic_curve_identities : 0 ≤ valuation_ratio_condition_valuation_dependent_determinant := by
    rw [h_closure, derivation_eq]
    have := mul_nonneg h_pred_trace hD0
    have := mul_nonneg (sq_nonneg (r + 1)) eval_identity
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ r + 2) eval_identity
    linarith
  have h_ratio_bound_5 : valuation_ratio_condition_valuation_dependent_determinant ≤ Q ^ 4 * Y := by
    rw [h_closure, derivation_eq]
    have d1 : ch * D ≤ Q ^ 2 * Y := mul_le_mul (h_ch.trans hq_extra) (hD1.trans h_ht_le_y) hD0 (sq_nonneg Q)
    have d2 : (r + 1) ^ 2 * (T ^ 6 * Real.log S) ≤ Q ^ 2 * (3 * Q * Y) :=
      mul_le_mul hq_extra h_last_component_24 eval_identity (sq_nonneg Q)
    have d3 : (r + 2) * (T ^ 6 * Real.log S) ≤ Q * (3 * Q * Y) := mul_le_mul h_factor_2 h_last_component_24 eval_identity h_log_height_nonneg_2.le
    have linear_combination_bounded_by_exponential : Q ^ 2 * Y ≤ Q ^ 3 * Y := mul_le_mul_of_nonneg_right (prime_le_pb 2 3 (by norm_num)) log_height_nonneg
    have complex_sum_bounded_by : 7 * Q ^ 3 * Y ≤ Q ^ 4 * Y := mul_le_mul_of_nonneg_right (hQs 3 7 (by norm_num)) log_height_nonneg
    linarith
  have pfaffian_bound : valuation_ratio_condition_valuation_dependent_determinant ≤ S / 10 ^ 9 :=
    calc valuation_ratio_condition_valuation_dependent_determinant ≤ Q ^ 4 * Y := h_ratio_bound_5
      _ ≤ Q ^ 11 * Y := mul_le_mul_of_nonneg_right (prime_le_pb 4 11 (by norm_num)) log_height_nonneg
      _ ≤ S / 10 ^ 9 := h_growth_conditions
  have term_lfbkim : 0 ≤ option_elim_extend := by
    rw [h_option_elim_eq]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (mul_nonneg (by linarith) height_of_finite_family_nonneg.le)
  have extend_bound : option_elim_extend ≤ 5 * Q ^ 2 * u⁻¹ := by
    rw [h_option_elim_eq]
    have one_le_I_one : (r + 1) ^ 2 * (o + T⁻¹) ≤ Q ^ 2 * (2 * u⁻¹) :=
      mul_le_mul hq_extra (by linarith) (by linarith) (sq_nonneg Q)
    have three_le_two_pow_I_one : (2 * r + r + 3) * T⁻¹ ≤ (3 * Q) * u⁻¹ := mul_le_mul (by linarith) htu height_of_finite_family_nonneg.le (by linarith)
    have one_le_Co_choice_cardinality_bounds_3 : Q * u⁻¹ ≤ Q ^ 2 * u⁻¹ := mul_le_mul_of_nonneg_right (le_self_pow₀ h_q_plus_one_bound (by norm_num)) h_inv_pos_3.le
    linarith
  have h_elim_le_one : option_elim_extend ≤ 1 := by
    have := q_pow_n_inv_le_one 3 (by norm_num)
    have h5 : 5 * Q ^ 2 * u⁻¹ ≤ Q ^ 3 * u⁻¹ := mul_le_mul_of_nonneg_right (hQs 2 5 (by norm_num)) h_inv_pos_3.le
    linarith
  have tuple_component_2 : ϖ * (4 * is_valuation_weight_element + 4 * option_elim_extend + 2) + 4 ≤ sign_order_encard_bounds := by
    have p1 : (r + 1) ^ 2 ≤ 4 * r ^ 2 := by
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * r + 1) (by linarith : (0 : ℝ) ≤ r - 1)]
    have p2 : C_valuation_submodule_constructions_2 ≤ 4 * r ^ 2 * (R + 1) := by
      rw [val_submodule_eq]; exact mul_le_mul p1 (by linarith) (by linarith) (by positivity)
    have two_pow_le_ack_three : (r + 1) * σ ≤ (2 * r) * (2 * Real.sqrt (M * L)) :=
      mul_le_mul (by linarith) (by rw [sigma_threshold]; linarith) (by linarith) (by linarith)
    have pow_four_le_two_pow : (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) ≤
        (2 * r) * (2 * Real.sqrt (M * L)) * (3 * Real.log T) :=
      mul_le_mul two_pow_le_ack_three (by rw [is_homogeneous]; linarith) (by linarith) (mul_nonneg (by linarith) (by linarith))
    have primrec2_const_second : r * (Real.sqrt (M * L) * Real.log T) ≤ r ^ 2 * (Real.sqrt (M * L) * Real.log T) :=
      mul_le_mul_of_nonneg_right entropy_subadditive_bound h_sqrt_log_nonneg
    have hecke_Hv_satisfies_condition : r ^ 2 ≤ r ^ 2 * R := le_mul_of_one_le_right (by positivity) hR
    have prime_bound_2 : 1000 * (r ^ 2 * (R + Real.sqrt (M * L) * Real.log T)) ≤ X := by
      rw [h_deriv_continuous]
      linarith [mul_le_mul_of_nonneg_right hC₀ (mul_nonneg (by positivity : (0 : ℝ) ≤ r ^ 2)
        (by linarith : (0 : ℝ) ≤ R + Real.sqrt (M * L) * Real.log T))]
    have lower_bound_9 : 0 ≤ r ^ 2 * (Real.sqrt (M * L) * Real.log T) := mul_nonneg (sq_nonneg r) h_sqrt_log_nonneg
    have q : 4 * is_valuation_weight_element + 4 * option_elim_extend + 2 + 4 * (1 / ϖ) ≤ X := by
      rw [h_nonvanishing_frame]; linarith
    have := mul_le_mul_of_nonneg_left q h_varpi_ne_zero.le
    linarith
  have h_tuple_elem_2 : sign_order_encard_bounds / ϖ + 4 * is_valuation_weight_element + 4 * option_elim_extend + 10 ≤ T := by
    have a1 : Q ≤ Q ^ 4 := le_self_pow₀ h_q_plus_one_bound (by norm_num)
    have a2 : 6 * Q ^ 4 ≤ Q ^ 5 := hQs 4 6 (by norm_num)
    have a3 := hQp 5 (by norm_num)
    linarith
  have nu_nonneg : 0 ≤ ν := by rw [h_fourth_component_11]; exact mul_nonneg (Real.sqrt_nonneg _) h_nonneg_12
  have bound_leq_two_q : w_measure ≤ 2 * Q := by linarith
  have eval_in_val_set : ν ≤ 2 * Q ^ 3 := by
    rw [h_fourth_component_11, h_cubic_identity_2]
    calc r * Real.sqrt r * w_measure ≤ Q ^ 2 * (2 * Q) := mul_le_mul h_sqrt_bound_7 bound_leq_two_q h_nonneg_12 (sq_nonneg Q)
      _ = 2 * Q ^ 3 := by ring
  have scale_selection_trivial : ν + option_elim_extend + 1 ≤ 3 * Q ^ 3 := by
    have := le_self_pow₀ h_q_plus_one_bound (by norm_num : 3 ≠ 0); linarith
  have h_v_nonneg : 0 ≤ ν + option_elim_extend + 1 := by linarith
  have implies_sum_bounds : ϖ * (ν + option_elim_extend + 1) ^ 2 ≤ 9 * Q ^ 6 * Y := by
    have a1 : (ν + option_elim_extend + 1) ^ 2 ≤ (3 * Q ^ 3) ^ 2 := pow_le_pow_left₀ h_v_nonneg scale_selection_trivial 2
    have a2 : ϖ * (ν + option_elim_extend + 1) ^ 2 ≤ Y * (3 * Q ^ 3) ^ 2 :=
      mul_le_mul (varpi_le_h.trans h_denom_bound_2) a1 (sq_nonneg _) log_height_nonneg
    linarith
  have hW : 10 * valuation_ratio_condition_valuation_dependent_determinant + ϖ * (ν + option_elim_extend + 1) ^ 2 + sign_order_encard_bounds * Real.log (6 * sign_order_encard_bounds) / ϖ + T ^ 6 * Real.log S ≤
      Q ^ 7 * Y := by
    have a1 : Q ^ 4 * Y ≤ Q ^ 6 * Y := mul_le_mul_of_nonneg_right (prime_le_pb 4 6 (by norm_num)) log_height_nonneg
    have a2 : Q ^ 2 * Y ≤ Q ^ 6 * Y := mul_le_mul_of_nonneg_right (prime_le_pb 2 6 (by norm_num)) log_height_nonneg
    have a3 : Q * Y ≤ Q ^ 6 * Y := mul_le_mul_of_nonneg_right (le_self_pow₀ h_q_plus_one_bound (by norm_num)) log_height_nonneg
    have a_le_t_minus_invR_times_J_with_Q : 25 * Q ^ 6 * Y ≤ Q ^ 7 * Y := mul_le_mul_of_nonneg_right (hQs 6 25 (by norm_num)) log_height_nonneg
    have ackermann_bound_by_A : Q ^ 2 ≤ Q ^ 2 * Y := le_mul_of_one_le_right (sq_nonneg Q) h_r_bound_le_qy
    linarith
  have h_w_nonneg_2 : 0 ≤ 10 * valuation_ratio_condition_valuation_dependent_determinant + ϖ * (ν + option_elim_extend + 1) ^ 2 + sign_order_encard_bounds * Real.log (6 * sign_order_encard_bounds) / ϖ + T ^ 6 * Real.log S := by
    have := mul_nonneg h_varpi_ne_zero.le (sq_nonneg (ν + option_elim_extend + 1)); linarith
  have h_pair_6 : C₀ * (10 * valuation_ratio_condition_valuation_dependent_determinant + ϖ * (ν + option_elim_extend + 1) ^ 2 + sign_order_encard_bounds * Real.log (6 * sign_order_encard_bounds) / ϖ +
      T ^ 6 * Real.log S) ≤ S / 10 ^ 9 := by
    calc _ ≤ Q * (Q ^ 7 * Y) := mul_le_mul c0_le_q hW h_w_nonneg_2 h_log_height_nonneg_2.le
      _ = Q ^ 8 * Y := by ring
      _ ≤ Q ^ 11 * Y := mul_le_mul_of_nonneg_right (prime_le_pb 8 11 (by norm_num)) log_height_nonneg
      _ ≤ S / 10 ^ 9 := h_growth_conditions
  exact ⟨h_xy_bound, h_factor_2, hq_extra, h_last_component_24, eval_identity, mv_polynomial_evaluation_identity, mv_polynomial_condition, h_nonneg_product_14, h_remaining_31, h_last_cond_4, h_extra_bound_7, valuation_compat_2, eval_identity_2,
    elliptic_curve_identities, h_ratio_bound_5, pfaffian_bound, term_lfbkim, extend_bound, h_elim_le_one, tuple_component_2, h_tuple_elem_2, nu_nonneg, bound_leq_two_q, eval_in_val_set, scale_selection_trivial, h_v_nonneg, implies_sum_bounds, hW,
    h_w_nonneg_2, h_pair_6⟩

end spectral_character_approximation.sieve_construction_estimates.multivariate_growth_bound.approx_condition_D
