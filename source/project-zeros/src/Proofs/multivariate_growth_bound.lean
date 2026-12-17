module

public import Proofs.shear_matrix_equidistribution
public import Proofs.tower_parameter_existence

@[expose] public section

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.multivariate_growth_bound

set_option maxHeartbeats 800000 in
theorem round_gamma_bounds (C₀ T h Θ Λ r M L R D o sign_order_encard_bounds w_measure ch : ℝ) (hC₀ : 1 ≤ C₀) (hT : 100 ≤ T) (hΘ : 100 ≤ Θ)
    (h_scaled_bound_le_threshold : Θ ^ (10000 * (⌈1000 * C₀⌉₊ + 1)) ≤ T) (height_product_bound : T ^ (10000 * (⌈1000 * C₀⌉₊ + 1)) ≤ h)
    (hΛ : (h * T) ^ (10000 * (⌈1000 * C₀⌉₊ + 1)) ≤ Λ) (h_mem_t : Real.log (h * T) ≤ Θ) (hr : 1 ≤ r)
    (hrM : r + 1 ≤ M) (h_card_bound_59 : M ≤ Θ) (complexification_tensor_lift : 1 ≤ L) (h_log_neg_2 : L ≤ Θ)
    (h_remaining_23 : 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T) * (2 / 5 * h) ≤ sign_order_encard_bounds)
    (h_extra_15 : sign_order_encard_bounds ≤ 2 / 5 * h * Θ ^ (1000 * C₀)) (hD0 : 0 ≤ D) (hD1 : D ≤ h * T) (hR : 1 ≤ R) (h_o_nonneg : 0 ≤ o)
    (h_eq_image : o ≤ T ^ (-(6 / 10 : ℝ))) (h_nonneg_12 : 0 ≤ w_measure) (h_one_le_nu : w_measure ≤ R + o) (h_pred_trace : 0 ≤ ch) (h_ch : ch ≤ (r + 1) ^ 2) :
    let S := (h * T) ^ 3
    let σ := Real.sqrt (M * L) + 1
    let C_valuation_submodule_constructions_2 := (r + 1) ^ 2 * (R + T⁻¹)
    let polynomial_approximation_and_separation := ch * D + (r + 1) ^ 2 * T ^ 6 * Real.log S
    let is_valuation_weight_element := C_valuation_submodule_constructions_2 + 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) + r + 2
    let valuation_ratio_condition_valuation_dependent_determinant := polynomial_approximation_and_separation + (r + 2) * T ^ 6 * Real.log S
    let option_elim_extend := (r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹
    let ν := Real.sqrt (r ^ 3) * w_measure
    let ϖ := 2 / 5 * h
    let c_threshold := 3 * (sign_order_encard_bounds / ϖ) + C₀ * (option_elim_extend + T⁻¹ + 1 / ϖ)
    let total_expr := 10 * valuation_ratio_condition_valuation_dependent_determinant + C₀ * (ϖ * (ν + option_elim_extend + 1) ^ 2 + sign_order_encard_bounds * Real.log (6 * sign_order_encard_bounds) / ϖ + T ^ 6 * Real.log S)
    (0 < h ∧ 100 ≤ S ∧ 10 ^ 9 ≤ T ∧ T ≤ S ∧ T ^ 8 ≤ S ∧ 1 / T ≤ T⁻¹ ∧ T⁻¹ ≤ 1 ∧ S ^ 140 ≤ Λ) ∧
    ((r + 1) ^ 2 * (R + 1) ≤ T ∧ (r + 1) ^ 2 * (D + T ^ 6 * Real.log S) ≤ S / 10 ^ 9) ∧
    (r ≤ T ∧ 1 ≤ σ ∧ σ ≤ T ∧ M * L ≤ σ ^ 2 ∧ is_valuation_weight_element ≤ T ∧ valuation_ratio_condition_valuation_dependent_determinant ≤ S / 10 ^ 9) ∧
    (1 ≤ ϖ ∧ 0 ≤ is_valuation_weight_element ∧ 0 ≤ option_elim_extend ∧ 0 ≤ valuation_ratio_condition_valuation_dependent_determinant ∧ ϖ * (4 * is_valuation_weight_element + 4 * option_elim_extend + 2) + 4 ≤ sign_order_encard_bounds ∧
      sign_order_encard_bounds / ϖ + 4 * is_valuation_weight_element + 4 * option_elim_extend + 10 ≤ T ∧
      C₀ * (10 * valuation_ratio_condition_valuation_dependent_determinant + ϖ * (ν + option_elim_extend + 1) ^ 2 + sign_order_encard_bounds * Real.log (6 * sign_order_encard_bounds) / ϖ + T ^ 6 * Real.log S) ≤ S / 10 ^ 9) ∧
    ((10 * r)⁻¹ ≤ T ∧ c_threshold ≤ T ∧ total_expr ≤ S / 10 ^ 9) ∧
    ((10 * r)⁻¹ * c_threshold + T⁻¹ ≤ sign_order_encard_bounds / ϖ + 2 ∧
      (10 * r)⁻¹ * total_expr + T ^ 6 * Real.log S ≤
        (10 * r)⁻¹ * (10 * ch * D + 1000 * C₀ * ϖ * r ^ 3 * (w_measure + 1) ^ 2) + T ^ (10000 * (⌈1000 * C₀⌉₊ + 1)) ∧
      (10 * r)⁻¹ * (C₀ * (option_elim_extend + T⁻¹ + 1 / ϖ)) + T⁻¹ ≤ 1000 * C₀ * r ^ 2 * o + T ^ (-(9 / 10 : ℝ))) ∧
    ((10 * r)⁻¹ * (C₀ * (ν + option_elim_extend + 1)) ≤ 1000 * C₀ * Real.sqrt r * (w_measure + 1) ∧
      M * L ≤ T ^ (1 / 1000 : ℝ) ∧ (10 * r)⁻¹ * (3 * (8 * r)) ≤ 100 ∧
      (10 * r)⁻¹ * (3 * (0 + 2 / ϖ)) ≤ 1000 * C₀ / T) := by
  obtain ⟨K, h_compact_covering⟩ : ∃ K : ℕ, K = ⌈1000 * C₀⌉₊ + 1 := ⟨_, rfl⟩
  rw [← h_compact_covering] at h_scaled_bound_le_threshold height_product_bound hΛ ⊢
  intro S σ C_valuation_submodule_constructions_2 polynomial_approximation_and_separation is_valuation_weight_element valuation_ratio_condition_valuation_dependent_determinant option_elim_extend ν ϖ c_threshold total_expr
  have hSd : S = (h * T) ^ 3 := rfl
  have sigma_threshold : σ = Real.sqrt (M * L) + 1 := rfl
  have val_submodule_eq : C_valuation_submodule_constructions_2 = (r + 1) ^ 2 * (R + T⁻¹) := rfl
  have derivation_eq : polynomial_approximation_and_separation = ch * D + (r + 1) ^ 2 * T ^ 6 * Real.log S := rfl
  have h_nonvanishing_frame : is_valuation_weight_element = C_valuation_submodule_constructions_2 + 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) + r + 2 := rfl
  have h_closure : valuation_ratio_condition_valuation_dependent_determinant = polynomial_approximation_and_separation + (r + 2) * T ^ 6 * Real.log S := rfl
  have h_option_elim_eq : option_elim_extend = (r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹ := rfl
  have h_fourth_component_11 : ν = Real.sqrt (r ^ 3) * w_measure := rfl
  have varpi_def : ϖ = 2 / 5 * h := rfl
  have h_coeff_identity : c_threshold = 3 * (sign_order_encard_bounds / ϖ) + C₀ * (option_elim_extend + T⁻¹ + 1 / ϖ) := rfl
  have h_coeff_identity_2 : total_expr = 10 * valuation_ratio_condition_valuation_dependent_determinant + C₀ * (ϖ * (ν + option_elim_extend + 1) ^ 2 + sign_order_encard_bounds * Real.log (6 * sign_order_encard_bounds) / ϖ +
      T ^ 6 * Real.log S) := rfl
  clear_value S σ C_valuation_submodule_constructions_2 polynomial_approximation_and_separation is_valuation_weight_element valuation_ratio_condition_valuation_dependent_determinant option_elim_extend ν ϖ c_threshold total_expr
  obtain ⟨Q, u, X, Y, hA, h_xy_bound, h_factor_2, hq_extra, h_last_component_24, eval_identity, mv_polynomial_evaluation_identity, mv_polynomial_condition, h_nonneg_product_14, h_remaining_31, h_last_cond_4, h_extra_bound_7, valuation_compat_2, eval_identity_2,
      elliptic_curve_identities, h_ratio_bound_5, pfaffian_bound, term_lfbkim, extend_bound, h_elim_le_one, tuple_component_2, h_tuple_elem_2, nu_nonneg, bound_leq_two_q, eval_in_val_set, scale_selection_trivial, h_v_nonneg, implies_sum_bounds, hW,
      h_w_nonneg_2, h_pair_6⟩ :=
    approx_condition_D.std_consequences C₀ T h Θ Λ r M L R sign_order_encard_bounds o S σ ϖ K D ch w_measure C_valuation_submodule_constructions_2 polynomial_approximation_and_separation is_valuation_weight_element valuation_ratio_condition_valuation_dependent_determinant option_elim_extend ν h_compact_covering hC₀ hT hΘ h_scaled_bound_le_threshold height_product_bound hΛ h_mem_t hr hrM h_card_bound_59 complexification_tensor_lift h_log_neg_2 h_remaining_23 h_extra_15 hR h_eq_image hSd sigma_threshold varpi_def hD0 hD1 h_pred_trace h_ch h_o_nonneg h_nonneg_12 h_one_le_nu val_submodule_eq derivation_eq
      h_nonvanishing_frame h_closure h_option_elim_eq h_fourth_component_11
  unfold flow_structure.feasibility_conditions_feasible_parameter_existence at hA
  obtain ⟨hq_exists, hud, h_deriv_continuous, h_diff_at_4, hK, h_defect_lower_bound, valuation_subring_integral, analytic_approx, hr0, valuation_compat_3, mf_height_exponent_bound, h_entropy_bound_6, h_log_height_nonneg_2, h_q_plus_one_bound, h_theta_le_q_2, hQp,
      prime_le_pb, hQs, h_q_le_t, h_pow_le_h, height_bound_with_discriminant_height_and_lattice_definitions, norm_le_one_2, height_of_finite_family_nonneg, height_eq_one_when_in_ring, h_varpi_ne_zero, varpi_le_h, h_sc_bound_2, deficiency_eq_one, h_obtained_6, h_submodule_pow_le, h_inv_mul_2,
      hu0, q_rewrite, hu1, hu_basis, h_inv_pos_3, h_u_le_pow13, inv_u_le_one, htu, height_bounded_of_strict, h_pow_eq_4, q_pow_n_inv_le_one, log_t_ge_one, one_le_ht, h_u_exists, h_large_prime,
      h_log_s_nonneg, h_log_bound_19, ml_nonneg, mul_le_sq, hs0, pfaffian_as_determinant_of_submatrix, hs1, h_support_subset_7, hσ1, h_alg_indep_ext, threshold_x, is_homogeneous, h_log_nonneg_13, log_sigma_le, h_lam_nonneg,
      log_bound_44, norm_inv_two_real_le_one, entropy_subadditive_bound, h_sqrt_log_nonneg, h_x_times_varpi, rational_submodule_ext, c0_le_q, h_height_nonneg_3, sign_order_bound, h_div_le_q, h_sign_nonneg, h_tower, h_log_bound_75, log_bound_inequality,
      h_sign_order_bound, h_sum_pos, sqrt_ge_one, sqrt_le_self_3, h_cubic_identity_2, h_sqrt_bound_13, h_sqrt_bound_7, h_sqrt_r_sq, valuation_power_ratio_2, one_le_pow_t, log_height_nonneg, h_ht_le_y, t_pow_le_y, h_denom_bound_2,
      h_r_bound_le_qy, hS, h_growth_conditions, hTS, h_t8_le_s, h_t_sq_ge_9, s_pow_le_lambda⟩ := hA
  have dual_alg_hom : 0 < (10 * r)⁻¹ := inv_pos.2 (by linarith)
  have h_retraction : (10 * r)⁻¹ * r = 1 / 10 := by rw [mul_inv, inv_mul_cancel_right₀ hr0.ne']; norm_num
  have h_analyticity_param : (10 * r)⁻¹ ≤ 1 / 10 := by
    linarith [mul_le_mul_of_nonneg_left hr dual_alg_hom.le]
  have h_le_t : c_threshold ≤ T := by
    rw [h_coeff_identity]
    have a1 : C₀ * (option_elim_extend + T⁻¹ + 1 / ϖ) ≤ Q * 3 := mul_le_mul c0_le_q (by linarith) (by linarith) h_log_height_nonneg_2.le
    have a2 : 6 * Q ≤ Q ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) h_log_height_nonneg_2.le
    have a3 := hQp 2 (by norm_num)
    linarith
  have h_bound_le_threshold : total_expr ≤ S / 10 ^ 9 := by
    rw [h_coeff_identity_2]
    have a1 : 10 * valuation_ratio_condition_valuation_dependent_determinant ≤ C₀ * (10 * valuation_ratio_condition_valuation_dependent_determinant) := le_mul_of_one_le_left (by linarith) hC₀
    linarith
  have c_le_one : C₀ * (option_elim_extend + T⁻¹ + 1 / ϖ) ≤ 1 := by
    have a1 : option_elim_extend + T⁻¹ + 1 / ϖ ≤ 7 * Q ^ 2 * u⁻¹ := by
      have := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) h_q_plus_one_bound) h_inv_pos_3.le
      linarith
    have a2 : C₀ * (option_elim_extend + T⁻¹ + 1 / ϖ) ≤ Q * (7 * Q ^ 2 * u⁻¹) :=
      mul_le_mul c0_le_q a1 (by linarith) h_log_height_nonneg_2.le
    have a3 : 7 * Q ^ 3 * u⁻¹ ≤ Q ^ 4 * u⁻¹ :=
      mul_le_mul_of_nonneg_right (hQs 3 7 (by norm_num)) h_inv_pos_3.le
    have a_le_t_minus_invR_times_J_with_Q := q_pow_n_inv_le_one 4 (by norm_num)
    linarith
  have h_scaled_bound_9 : (10 * r)⁻¹ * c_threshold + T⁻¹ ≤ sign_order_encard_bounds / ϖ + 2 := by
    rw [h_coeff_identity]
    have a1 : (10 * r)⁻¹ * (3 * (sign_order_encard_bounds / ϖ)) ≤ 1 * (sign_order_encard_bounds / ϖ) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) h_sign_nonneg
    have a2 : (10 * r)⁻¹ * (C₀ * (option_elim_extend + T⁻¹ + 1 / ϖ)) ≤ (10 * r)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left c_le_one dual_alg_hom.le
    linarith
  have h_log_upper_bound_6 : (10 * r)⁻¹ * total_expr + T ^ 6 * Real.log S ≤
      (10 * r)⁻¹ * (10 * ch * D + 1000 * C₀ * ϖ * r ^ 3 * (w_measure + 1) ^ 2) + T ^ (10000 * K) := by
    have ceiling_quotient_formula : (ν + option_elim_extend + 1) ^ 2 ≤ 1000 * r ^ 3 * (w_measure + 1) ^ 2 := by
      have a1 : ν + option_elim_extend + 1 ≤ 2 * (r * Real.sqrt r) * (w_measure + 1) := by
        rw [h_fourth_component_11, h_cubic_identity_2]
        linarith [mul_le_mul_of_nonneg_right h_sqrt_bound_13 (by linarith : (0 : ℝ) ≤ w_measure + 1)]
      have a2 : (ν + option_elim_extend + 1) ^ 2 ≤ (2 * (r * Real.sqrt r) * (w_measure + 1)) ^ 2 :=
        pow_le_pow_left₀ h_v_nonneg a1 2
      have a3 : (2 * (r * Real.sqrt r) * (w_measure + 1)) ^ 2 = 4 * r ^ 3 * (w_measure + 1) ^ 2 := by
        rw [show (2 * (r * Real.sqrt r) * (w_measure + 1)) ^ 2 = 4 * (r * Real.sqrt r) ^ 2 * (w_measure + 1) ^ 2 by ring,
          h_sqrt_r_sq]
      have a_le_t_minus_invR_times_J_with_Q : 0 ≤ r ^ 3 * (w_measure + 1) ^ 2 := mul_nonneg (pow_pos hr0 3).le (sq_nonneg _)
      linarith
    have k1' : C₀ * (ϖ * (ν + option_elim_extend + 1) ^ 2) ≤ 1000 * C₀ * ϖ * r ^ 3 * (w_measure + 1) ^ 2 := by
      have := mul_le_mul_of_nonneg_left ceiling_quotient_formula (mul_nonneg valuation_compat_3 h_varpi_ne_zero.le)
      linarith
    obtain ⟨V, deriv_norm_bound⟩ : ∃ V : ℝ, V = 10 * (((r + 1) ^ 2 + (r + 2)) * (T ^ 6 * Real.log S)) +
        C₀ * (sign_order_encard_bounds * Real.log (6 * sign_order_encard_bounds) / ϖ + T ^ 6 * Real.log S) := ⟨_, rfl⟩
    have degree_formula_local_embedding_approximation : 0 ≤ V := by
      rw [deriv_norm_bound]
      have := mul_nonneg (add_nonneg (sq_nonneg (r + 1)) (by linarith : (0 : ℝ) ≤ r + 2)) eval_identity
      have := mul_nonneg valuation_compat_3 (add_nonneg h_sign_order_bound eval_identity)
      linarith
    have unit_shift_lemma : V + T ^ 6 * Real.log S ≤ T ^ (10000 * K) := by
      rw [deriv_norm_bound]
      have choice_2_aI1_n1_le_k0_2T : T ^ 6 * Real.log S ≤ 3 * Q * T ^ 6 := by
        linarith [mul_le_mul_of_nonneg_left h_log_bound_19 valuation_power_ratio_2.le]
      have index_three : (r + 1) ^ 2 + (r + 2) ≤ 2 * Q ^ 2 := by
        linarith [le_self_pow₀ h_q_plus_one_bound (by norm_num : 2 ≠ 0)]
      have choice_a_n1_bound : ((r + 1) ^ 2 + (r + 2)) * (T ^ 6 * Real.log S) ≤ (2 * Q ^ 2) * (3 * Q * T ^ 6) :=
        mul_le_mul index_three choice_2_aI1_n1_le_k0_2T eval_identity (by positivity)
      have choice_complex_product_le : C₀ * (sign_order_encard_bounds * Real.log (6 * sign_order_encard_bounds) / ϖ + T ^ 6 * Real.log S) ≤
          Q * (3 * Q ^ 2 + 3 * Q * T ^ 6) :=
        mul_le_mul c0_le_q (by linarith) (add_nonneg h_sign_order_bound eval_identity) h_log_height_nonneg_2.le
      have le_two_pow_T : Q ^ 3 ≤ Q ^ 3 * T ^ 6 := le_mul_of_one_le_right (pow_pos h_log_height_nonneg_2 3).le one_le_pow_t
      have poly_struct_invariance : Q * T ^ 6 ≤ Q ^ 3 * T ^ 6 :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ h_q_plus_one_bound (by norm_num)) valuation_power_ratio_2.le
      have p_adic_quotient_comp : Q ^ 2 * T ^ 6 ≤ Q ^ 3 * T ^ 6 :=
        mul_le_mul_of_nonneg_right (prime_le_pb 2 3 (by norm_num)) valuation_power_ratio_2.le
      have h_bound_le_threshold_2 : 70 * Q ^ 3 * T ^ 6 ≤ Q ^ 4 * T ^ 6 :=
        mul_le_mul_of_nonneg_right (hQs 3 70 (by norm_num)) valuation_power_ratio_2.le
      have implies_nine_le : Q ^ 4 * T ^ 6 ≤ T * T ^ 6 := mul_le_mul_of_nonneg_right (hQp 4 (by norm_num)) valuation_power_ratio_2.le
      have c_coeff : 0 ≤ Q ^ 3 * T ^ 6 := (mul_pos (pow_pos h_log_height_nonneg_2 3) valuation_power_ratio_2).le
      have nine_le_witness : T * T ^ 6 ≤ T ^ (10000 * K) := by
        rw [← pow_succ']; exact pow_le_pow_right₀ analytic_approx (by omega)
      linarith
    have split : total_expr = 10 * (ch * D) + V + C₀ * (ϖ * (ν + option_elim_extend + 1) ^ 2) := by
      rw [h_coeff_identity_2, h_closure, derivation_eq, deriv_norm_bound]; ring
    rw [split]
    have m1 := mul_le_mul_of_nonneg_left k1' dual_alg_hom.le
    have double_poly_map : (10 * r)⁻¹ * V ≤ V := mul_le_of_le_one_left degree_formula_local_embedding_approximation (by linarith)
    linarith
  have h_scaled_bound_6 : (10 * r)⁻¹ * (C₀ * (option_elim_extend + T⁻¹ + 1 / ϖ)) + T⁻¹ ≤
      1000 * C₀ * r ^ 2 * o + T ^ (-(9 / 10 : ℝ)) := by
    rw [h_pow_eq_4, h_option_elim_eq]
    have p1 : (r + 1) ^ 2 ≤ 4 * r ^ 2 := by
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * r + 1) (by linarith : (0 : ℝ) ≤ r - 1)]
    have h_sq_identity : (10 * r)⁻¹ * r ^ 2 = r / 10 := by rw [sq, ← mul_assoc, h_retraction]; ring
    have c1 : (10 * r)⁻¹ * (r + 1) ^ 2 ≤ 1000 * r ^ 2 := by
      have := mul_le_mul_of_nonneg_left p1 dual_alg_hom.le
      linarith
    have c2 := mul_le_mul_of_nonneg_right c1 (mul_nonneg valuation_compat_3 h_o_nonneg)
    obtain ⟨G, h_log_height_bound_8⟩ : ∃ G : ℝ, G = (r + 1) ^ 2 * T⁻¹ + (2 * r + r + 3) * T⁻¹ + T⁻¹ + 1 / ϖ :=
      ⟨_, rfl⟩
    have g_nonneg_2 : 0 ≤ G := by
      rw [h_log_height_bound_8]
      have := mul_nonneg (sq_nonneg (r + 1)) height_of_finite_family_nonneg.le
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * r + r + 3) height_of_finite_family_nonneg.le
      linarith
    have matrix_divisibility_implies_subspace_preservation : C₀ * G ≤ Q * (2 * Q ^ 2 * T⁻¹) := by
      refine mul_le_mul c0_le_q ?_ g_nonneg_2 h_log_height_nonneg_2.le
      rw [h_log_height_bound_8]
      have d1 := mul_le_mul_of_nonneg_right hq_extra height_of_finite_family_nonneg.le
      have d2 := mul_le_mul_of_nonneg_right (by linarith : 2 * r + r + 3 ≤ 3 * Q) height_of_finite_family_nonneg.le
      have d3 : 3 * Q + 2 ≤ Q ^ 2 := by
        rw [sq]; linarith [mul_le_mul_of_nonneg_right (by linarith : (5 : ℝ) ≤ Q) h_log_height_nonneg_2.le]
      have linear_combination_bounded_by_exponential := mul_le_mul_of_nonneg_right d3 height_of_finite_family_nonneg.le
      linarith
    have four_element_fin_vector : (10 * r)⁻¹ * (C₀ * G) ≤ C₀ * G :=
      mul_le_of_le_one_left (mul_nonneg valuation_compat_3 g_nonneg_2) (by linarith)
    have linear_bound_coefficient : (2 * Q ^ 3 + 1) * T⁻¹ ≤ u * T⁻¹ := by
      refine mul_le_mul_of_nonneg_right ?_ height_of_finite_family_nonneg.le
      have e1 : 3 * Q ^ 3 ≤ Q ^ 4 := hQs 3 3 (by norm_num)
      have e2 : Q ^ 4 ≤ Q ^ 1000 := prime_le_pb 4 1000 (by norm_num)
      have eval_rename_sum_inr_eq_aeval_map : 1 ≤ Q ^ 3 := one_le_pow₀ h_q_plus_one_bound
      linarith
    have split : C₀ * ((r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹ + T⁻¹ + 1 / ϖ) =
        C₀ * (r + 1) ^ 2 * o + C₀ * G := by
      rw [h_log_height_bound_8]; ring
    rw [split]
    linarith
  have h_sqrt_bound_21 : (10 * r)⁻¹ * (C₀ * (ν + option_elim_extend + 1)) ≤ 1000 * C₀ * Real.sqrt r * (w_measure + 1) := by
    have h_alg_map_ne_zero_2 : (10 * r)⁻¹ * ν = Real.sqrt r * w_measure / 10 := by
      rw [h_fourth_component_11, h_cubic_identity_2]
      calc (10 * r)⁻¹ * (r * Real.sqrt r * w_measure) = ((10 * r)⁻¹ * r) * Real.sqrt r * w_measure := by ring
        _ = Real.sqrt r * w_measure / 10 := by rw [h_retraction]; ring
    have a1 : (10 * r)⁻¹ * (option_elim_extend + 1) ≤ (10 * r)⁻¹ * 2 := mul_le_mul_of_nonneg_left (by linarith) dual_alg_hom.le
    have a2 : 0 ≤ Real.sqrt r * w_measure := mul_nonneg h_sum_pos h_nonneg_12
    have a3 : (10 * r)⁻¹ * (ν + option_elim_extend + 1) ≤ 1000 * Real.sqrt r * (w_measure + 1) := by linarith
    have := mul_le_mul_of_nonneg_left a3 valuation_compat_3
    linarith
  have h_ml_bound : M * L ≤ T ^ (1 / 1000 : ℝ) := by
    have hw0 : 0 < T ^ (1 / 1000 : ℝ) := Real.rpow_pos_of_pos valuation_subring_integral _
    have hw : (T ^ (1 / 1000 : ℝ)) ^ 1000 = T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
    have h_lies_over_3 : Q ^ 10 ≤ T ^ (1 / 1000 : ℝ) := by
      refine le_of_pow_le_pow_left₀ (n := 1000) (by norm_num) hw0.le ?_
      rw [hw, ← pow_mul]; exact hQp _ (by norm_num)
    have := le_self_pow₀ h_q_plus_one_bound (by norm_num : 10 ≠ 0)
    linarith
  have h_inv_mul_le : (10 * r)⁻¹ * (3 * (8 * r)) ≤ 100 := by linarith
  have h_bound_ratio_2 : (10 * r)⁻¹ * (3 * (0 + 2 / ϖ)) ≤ 1000 * C₀ / T := by
    have a1 : 1000 * C₀ / T = 1000 * C₀ * T⁻¹ := div_eq_mul_inv _ _
    have a2 : (2 : ℝ) / ϖ = 2 * (1 / ϖ) := by ring
    have a3 : (10 * r)⁻¹ * (1 / ϖ) ≤ 1 / 10 * T⁻¹ := mul_le_mul h_analyticity_param h_submodule_pow_le h_obtained_6.le (by norm_num)
    have a_le_t_minus_invR_times_J_with_Q : T⁻¹ ≤ C₀ * T⁻¹ := le_mul_of_one_le_left height_of_finite_family_nonneg.le hC₀
    rw [a1, a2]
    linarith
  refine ⟨⟨height_bound_with_discriminant_height_and_lattice_definitions, by linarith, h_t_sq_ge_9, hTS, h_t8_le_s, (one_div T).le, height_eq_one_when_in_ring, s_pow_le_lambda⟩, ⟨mv_polynomial_evaluation_identity, mv_polynomial_condition⟩,
    ⟨by linarith, hσ1, threshold_x, by rw [sigma_threshold]; linarith [pfaffian_as_determinant_of_submatrix, hs0], eval_identity_2.trans (hQp 4 (by norm_num)), pfaffian_bound⟩,
    ⟨deficiency_eq_one, valuation_compat_2, term_lfbkim, elliptic_curve_identities, tuple_component_2, h_tuple_elem_2, h_pair_6⟩, ⟨by linarith, h_le_t, h_bound_le_threshold⟩, ⟨h_scaled_bound_9, h_log_upper_bound_6, h_scaled_bound_6⟩,
    ⟨h_sqrt_bound_21, h_ml_bound, h_inv_mul_le, h_bound_ratio_2⟩⟩

end spectral_character_approximation.sieve_construction_estimates.multivariate_growth_bound
