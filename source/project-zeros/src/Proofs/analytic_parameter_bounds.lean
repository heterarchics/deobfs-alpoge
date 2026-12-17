module

public import Proofs.quadratic_error_bounds

@[expose] public section

namespace spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results.analytic_error_bounds

theorem log_a_bound {k : ℕ} (hk : 1 ≤ k) {c cN : ℕ} {t h η ϖ ε one_le_I_one Θ M m S S' η' main_quantity A w_real_var a : ℝ}
    (ht : 0 < t) (height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h) (hhk : 16 * h ≤ k * t) (h_varpi_ne_zero : 0 ≤ ϖ) (deficiency_eq_one : ϖ ≤ 1) (hε0 : 0 ≤ ε)
    (epsilon_minus_one_mem : ε ≤ 1) (log_bound_hypothesis : 0 ≤ one_le_I_one) (h_log_a_bound : one_le_I_one ≤ 1) (h_eta_pos : 0 < η) (eta_le_one : η ≤ 1) (h_defect_lower_bound : 1 ≤ Θ)
    (h_det_norm_lower_bound : 10 ^ 8 * Θ ^ (cN + 1) ≤ Θ ^ c) (hM1 : 1 ≤ M) (h_m_le_theta : m ≤ Θ) (hA1 : 1 / 2 ≤ A) (algebra_map_delta_ne_zero : 0 ≤ w_real_var)
    (imaginary_part_inequality : 1 ≤ a) (main_implication_one_holds_number_theoretic_transfer : a ≤ 2) (eta_bound : 0 ≤ η')
    (ideal_restriction_norm_bound : k * t * (Real.sqrt S' - (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt one_le_I_one)) *
      Real.sqrt M) ≤ η')
    (log_height_bound_7 : main_quantity ≤ (k * (t * (Real.sqrt S + (ε + 2 * ϖ + one_le_I_one) * Real.sqrt M)) - η') * η' +
      (k * (t * (Real.sqrt S + (ε + 2 * ϖ + one_le_I_one) * Real.sqrt M)) - η') ^ 2 / (2 * k))
    (im_lower_bound_relaxation : 3 / 4 * Real.sqrt S ≤ Real.sqrt S') (hle : Real.sqrt S' ≤ Real.sqrt S) (local_smoothness : S ≤ m * M)
    (gram_det_result : k * t * (S - S') / 2 ≤ A * h * w_real_var + 2 * h * η * M) :
    Real.log a * main_quantity ≤ k * t * (A * h * w_real_var * Real.log a) +
      k * t * (M * Θ ^ c * (k * t * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt one_le_I_one))) / 2 := by
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_kt_pos : (0 : ℝ) < k * t := mul_pos (by linarith) ht
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith
  have h_le_sqrt : ϖ ≤ Real.sqrt ϖ := sqrt_ge_x_on_unit_interval h_varpi_ne_zero deficiency_eq_one
  have maximal_ideal_to_height_one_spectrum : one_le_I_one ≤ Real.sqrt one_le_I_one := sqrt_ge_x_on_unit_interval log_bound_hypothesis h_log_a_bound
  have v_eta_pow : η ≤ η ^ (1 / 4 : ℝ) := by
    have e := Real.rpow_le_rpow_of_exponent_ge h_eta_pos eta_le_one (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at e
  have h_extra_43 : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg h_eta_pos.le _
  have h_sqrt_nonneg_12 := Real.sqrt_nonneg ϖ
  have hso := Real.sqrt_nonneg one_le_I_one
  set E := ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt one_le_I_one with h_etale_chart_2
  have h_e_eq_zero : 0 ≤ E := by rw [h_etale_chart_2]; linarith
  have omega1_relation : (0 : ℝ) ≤ M := by linarith
  have h_sqrt_nonneg_10 := Real.sqrt_nonneg M
  have m_le_m_sq : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt omega1_relation
  have h_sqrt_nonneg_6 : 0 ≤ (ε + 2 * ϖ + one_le_I_one) * Real.sqrt M := mul_nonneg (by linarith) h_sqrt_nonneg_10
  have one_le_theta_pow : (1 : ℝ) ≤ Θ ^ cN := one_le_pow₀ h_defect_lower_bound
  have h_nonneg_product_36 : 0 ≤ (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt one_le_I_one)) * Real.sqrt M := by
    apply mul_nonneg _ h_sqrt_nonneg_10
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ Θ ^ cN)
      (by linarith : 0 ≤ Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt one_le_I_one)
    linarith
  have h_log_height_nonneg_2 : 0 ≤ A * h * w_real_var + 2 * h * η * M := by
    have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ A) height_bound_with_discriminant_height_and_lattice_definitions) algebra_map_delta_ne_zero
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) height_bound_with_discriminant_height_and_lattice_definitions) h_eta_pos.le) omega1_relation
    linarith
  have h_sqrt_error_bound := sqrt_error_bound_with_Q hk ht.le h_sqrt_nonneg_6 h_nonneg_product_36 eta_bound ideal_restriction_norm_bound log_height_bound_7 im_lower_bound_relaxation hle gram_det_result h_log_height_nonneg_2
  have h_s_le_bound : Real.sqrt S ≤ Θ * Real.sqrt M := by
    have e1 : Real.sqrt S ≤ Real.sqrt (Θ * M) :=
      Real.sqrt_le_sqrt (le_trans local_smoothness (mul_le_mul_of_nonneg_right h_m_le_theta omega1_relation))
    rw [Real.sqrt_mul h_cast_nonneg_4.le] at e1
    exact le_trans e1 (mul_le_mul_of_nonneg_right (sqrt_le_x_for_large_x h_defect_lower_bound) h_sqrt_nonneg_10)
  have h_decomposition_8 : (ε + 2 * ϖ + one_le_I_one) * Real.sqrt M +
      (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt one_le_I_one)) * Real.sqrt M ≤
      3 * Θ ^ cN * Real.sqrt M * E := by
    have i_two_ge_one : Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt one_le_I_one) ≤ Θ ^ cN * E :=
      mul_le_mul_of_nonneg_left (by rw [h_etale_chart_2]; linarith) (by linarith)
    have alpha_plus_three_le_two_pow_i_two := mul_le_mul_of_nonneg_right one_le_theta_pow h_e_eq_zero
    have index_type_d_lower_bound_one : ε + 2 * ϖ + one_le_I_one + ε ≤ 2 * E := by rw [h_etale_chart_2]; linarith
    have k_times_index_type_d_bounded_by : ε + 2 * ϖ + one_le_I_one + (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt one_le_I_one)) ≤
        3 * Θ ^ cN * E := by linarith
    have choice_cubic_bound := mul_le_mul_of_nonneg_right k_times_index_type_d_bounded_by h_sqrt_nonneg_10
    linarith
  have h_sqrt_bound_5 : ((ε + 2 * ϖ + one_le_I_one) * Real.sqrt M) ^ 2 ≤ 8 * (E * M) := by
    have e : ((ε + 2 * ϖ + one_le_I_one) * Real.sqrt M) ^ 2 = (ε + 2 * ϖ + one_le_I_one) ^ 2 * M := by
      rw [mul_pow, Real.sq_sqrt omega1_relation]
    rw [e]
    have i0 : 0 ≤ ε + 2 * ϖ + one_le_I_one := by linarith
    have i_two_ge_one : ε + 2 * ϖ + one_le_I_one ≤ 4 := by linarith
    have alpha_plus_three_le_two_pow_i_two : ε + 2 * ϖ + one_le_I_one ≤ 2 * E := by rw [h_etale_chart_2]; linarith
    have index_type_d_lower_bound_one := mul_le_mul_of_nonneg_left i_two_ge_one i0
    have k_times_index_type_d_bounded_by : (ε + 2 * ϖ + one_le_I_one) ^ 2 ≤ 8 * E := by linarith
    have choice_cubic_bound := mul_le_mul_of_nonneg_right k_times_index_type_d_bounded_by omega1_relation
    linarith
  have hG : Real.sqrt S * ((ε + 2 * ϖ + one_le_I_one) * Real.sqrt M +
      (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt one_le_I_one)) * Real.sqrt M) +
      ((ε + 2 * ϖ + one_le_I_one) * Real.sqrt M) ^ 2 / 2 ≤ 7 * Θ ^ (cN + 1) * (M * E) := by
    have i_two_ge_one := mul_le_mul h_s_le_bound h_decomposition_8 (add_nonneg h_sqrt_nonneg_6 h_nonneg_product_36) (mul_nonneg h_cast_nonneg_4.le h_sqrt_nonneg_10)
    have e1 : Θ * Real.sqrt M * (3 * Θ ^ cN * Real.sqrt M * E) = 3 * Θ ^ (cN + 1) * (M * E) := by
      calc _ = 3 * (Θ ^ cN * Θ) * (Real.sqrt M * Real.sqrt M) * E := by ring
        _ = _ := by rw [m_le_m_sq, ← pow_succ]; ring
    have alpha_plus_three_le_two_pow_i_two := mul_le_mul_of_nonneg_right (one_le_pow₀ h_defect_lower_bound : (1 : ℝ) ≤ Θ ^ (cN + 1)) (mul_nonneg omega1_relation h_e_eq_zero)
    linarith
  have ha0 : (0 : ℝ) < a := by linarith
  have h_la_ne_zero : 0 ≤ Real.log a := Real.log_nonneg imaginary_part_inequality
  have h_last_component_29 : Real.log a ≤ 1 := by
    have e1 := Real.log_le_sub_one_of_pos ha0
    linarith
  generalize h_log_height_bound_8 : Real.sqrt S * ((ε + 2 * ϖ + one_le_I_one) * Real.sqrt M +
      (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt one_le_I_one)) * Real.sqrt M) +
      ((ε + 2 * ϖ + one_le_I_one) * Real.sqrt M) ^ 2 / 2 = G at h_sqrt_error_bound hG
  have h_min_spec : 0 ≤ G := by
    rw [← h_log_height_bound_8]
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg S) (add_nonneg h_sqrt_nonneg_6 h_nonneg_product_36)) (div_nonneg (sq_nonneg _) (by norm_num))
  have h_sq_nonneg_2 : 0 ≤ ((k : ℝ) * t) ^ 2 := sq_nonneg _
  have s1 := mul_le_mul_of_nonneg_left h_sqrt_error_bound h_la_ne_zero
  have nonneg_product_12 : 0 ≤ 2 * h * η * M := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) height_bound_with_discriminant_height_and_lattice_definitions) h_eta_pos.le) omega1_relation
  have s2 : Real.log a * (k * t * (2 * h * η * M) + (k * t) ^ 2 * G) ≤
      k * t * (2 * h * η * M) + (k * t) ^ 2 * G :=
    mul_le_of_le_one_left (add_nonneg (mul_nonneg h_kt_pos.le nonneg_product_12) (mul_nonneg h_sq_nonneg_2 h_min_spec)) h_last_component_29
  have e1 : Real.log a * (k * t * (A * h * w_real_var + 2 * h * η * M) + (k * t) ^ 2 * G) =
      k * t * (A * h * w_real_var * Real.log a) + Real.log a * (k * t * (2 * h * η * M) + (k * t) ^ 2 * G) := by
    ring
  have h_omega_vanishes : h * η ≤ h * E := mul_le_mul_of_nonneg_left (le_trans v_eta_pow (by rw [h_etale_chart_2]; linarith)) height_bound_with_discriminant_height_and_lattice_definitions
  have main_theorem_chain_2_main_implication_chains : 16 * (2 * h * η * M) ≤ 2 * (k * t) * (E * M) := by
    have f1 := mul_le_mul_of_nonneg_right h_omega_vanishes omega1_relation
    have f2 := mul_le_mul_of_nonneg_right hhk (mul_nonneg h_e_eq_zero omega1_relation)
    linarith
  have main_theorem_chain_3_main_implication_chains := mul_le_mul_of_nonneg_left hG h_sq_nonneg_2
  have hypotheses_implication_chain : 7 * Θ ^ (cN + 1) + 1 / 8 ≤ Θ ^ c / 2 := by
    have eval_rename_sum_inr_eq_aeval_map : (1 : ℝ) ≤ Θ ^ (cN + 1) := one_le_pow₀ h_defect_lower_bound
    linarith
  have e6_weight_finset := mul_le_mul_of_nonneg_left hypotheses_implication_chain (mul_nonneg h_sq_nonneg_2 (mul_nonneg omega1_relation h_e_eq_zero))
  have e7_weight_finset := mul_le_mul_of_nonneg_left main_theorem_chain_2_main_implication_chains h_kt_pos.le
  linarith

theorem sqrt_M_bound {k : ℕ} (hk : 1 ≤ k) {mod_Mprime_lift : ℕ} {t h M Θ w o radius_val ε ϖ T V E : ℝ} (ht : 0 < t)
    (height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h) (hM1 : 1 ≤ M) (h_defect_lower_bound : 1 ≤ Θ) (theorem_implies : (k : ℝ) ≤ t) (hw0 : 0 ≤ w) (hV0 : 0 ≤ V) (h_o_nonneg : 0 ≤ o) (h_delta_nonneg_3 : 0 ≤ radius_val)
    (prime_spec_base_iff : o + 3 * radius_val ≤ 4 * V) (h_moller_condition : 20 / T ≤ 20 * V) (h_lt : ε + 9 * ϖ ≤ 9 * E) (h_e_eq_zero : 0 ≤ E)
    (inv_decomp_hypotheses : k * Real.sqrt M * w ≤
      Real.sqrt (Θ ^ mod_Mprime_lift) * M * (Real.sqrt (k * (k * t) * h * ϖ) + 2 * ((k * t + h) * V))) :
    k * Real.sqrt M * (t * (o + 3 * radius_val) + 4 + t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M + w + 1) ≤
      Θ ^ mod_Mprime_lift * (M * (9 * (k * t * E) + 5 * t + Real.sqrt (k * (k * t) * h * ϖ) + 26 * ((k * t + h) * V))) := by
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have omega1_relation : (0 : ℝ) ≤ M := by linarith
  have h_sqrt_nonneg_10 := Real.sqrt_nonneg M
  have m_le_m_sq : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt omega1_relation
  have sqrt_le_m : Real.sqrt M ≤ M := sqrt_le_x_for_large_x hM1
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ Θ ^ mod_Mprime_lift := one_le_pow₀ h_defect_lower_bound
  have h_kt_pos : (0 : ℝ) ≤ k * t := by positivity
  have ktv_le_kthv : (k : ℝ) * t * V ≤ (k * t + h) * V := by
    have := mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions hV0
    have e : ((k : ℝ) * t + h) * V = k * t * V + h * V := by ring
    linarith
  have h_mul_le_mul_4 := mul_le_mul sqrt_le_m prime_spec_base_iff (by linarith) omega1_relation
  have i_two_ge_one := mul_le_mul_of_nonneg_left h_mul_le_mul_4 h_kt_pos
  have alpha_plus_three_le_two_pow_i_two := mul_le_mul theorem_implies sqrt_le_m h_sqrt_nonneg_10 ht.le
  have index_type_d_lower_bound_one : (k : ℝ) * Real.sqrt M * (t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M) =
      k * t * M * (ε + 9 * ϖ + 20 / T) := by
    calc _ = k * t * (Real.sqrt M * Real.sqrt M) * (ε + 9 * ϖ + 20 / T) := by ring
      _ = _ := by rw [m_le_m_sq]
  have k_times_index_type_d_bounded_by : ε + 9 * ϖ + 20 / T ≤ 9 * E + 20 * V := by linarith
  have choice_cubic_bound := mul_le_mul_of_nonneg_left k_times_index_type_d_bounded_by (mul_nonneg h_kt_pos omega1_relation)
  have divides_power_of_two := mul_le_mul_of_nonneg_left ktv_le_kthv omega1_relation
  have e : (k : ℝ) * Real.sqrt M * (t * (o + 3 * radius_val) + 4 + t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M + w + 1) =
      k * t * (Real.sqrt M * (o + 3 * radius_val)) + 4 * (k * Real.sqrt M) +
        k * Real.sqrt M * (t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M) + k * Real.sqrt M * w + k * Real.sqrt M := by
    ring
  have hsq : Real.sqrt (Θ ^ mod_Mprime_lift) ≤ Θ ^ mod_Mprime_lift := sqrt_le_x_for_large_x integral_valued_implies_bounded_denominator
  have sqrt_nonneg_2 := Real.sqrt_nonneg ((k : ℝ) * (k * t) * h * ϖ)
  have nonneg_product_10 : 0 ≤ ((k : ℝ) * t + h) * V := mul_nonneg (by positivity) hV0
  have hnn : 0 ≤ M * (Real.sqrt (k * (k * t) * h * ϖ) + 2 * ((k * t + h) * V)) :=
    mul_nonneg omega1_relation (by linarith)
  have aeval_ring_hom_transcendence_composite_result := mul_le_mul_of_nonneg_right hsq hnn
  have h_weighted_sum_ne_zero : 0 ≤ M * (9 * (k * t * E) + 5 * t + 24 * ((k * t + h) * V)) :=
    mul_nonneg omega1_relation (by have := mul_nonneg h_kt_pos h_e_eq_zero; linarith)
  have j_cusp_form_discriminant_decay := mul_le_mul_of_nonneg_right integral_valued_implies_bounded_denominator h_weighted_sum_ne_zero
  linarith

theorem r0_k2L_bound {k : ℕ} (hk : 1 ≤ k) {c mod_Mprime_lift : ℕ} {t Θ M R₀ L Y err derivation_value_valuation_bound b w E normalized_projection_continuity zeta_theta_valuation_subring : ℝ} (ht : 0 < t)
    (h_cast_nonneg_4 : 0 < Θ) (omega1_relation : 0 ≤ M) (hR₀ : 0 ≤ R₀) (l_pos : 0 ≤ L) (log_height_nonneg : 0 ≤ Y) (hw0 : 0 ≤ w)
    (he₁ : Real.sqrt err / derivation_value_valuation_bound ≤ w) (he₂ : err / (derivation_value_valuation_bound * b) ≤ w) (h_ceil_bound_13 : b ≤ w + 1)
    (hτ : R₀ * k ^ 2 * L ≤ 414 * Θ ^ 3 * Real.sqrt M * k ^ 2 * t)
    (h_q_plus_one_bound : k * Real.sqrt M * (Y + w + 1) ≤ Θ ^ mod_Mprime_lift * (M * (9 * (k * t * E) + 5 * t + normalized_projection_continuity + 26 * zeta_theta_valuation_subring)))
    (h_e_eq_zero : 0 ≤ E) (sqrt_nonneg_2 : 0 ≤ normalized_projection_continuity) (nonneg_product_10 : 0 ≤ zeta_theta_valuation_subring) (h_det_norm_lower_bound : 10 ^ 8 * Θ ^ (mod_Mprime_lift + 3) ≤ Θ ^ c) :
    12 * R₀ * k ^ 2 * L * (2 * (Y + Real.sqrt err / derivation_value_valuation_bound) + b) + 4 * R₀ * k ^ 2 * L * err / (derivation_value_valuation_bound * b) ≤
      k * t * (Θ ^ c * (M * (k * t * E / 2 + t / 2 + normalized_projection_continuity + zeta_theta_valuation_subring))) := by
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_kt_pos : (0 : ℝ) < k * t := mul_pos (by linarith) ht
  have axiom_equivariance := eq_map_sum hR₀ l_pos log_height_nonneg hw0 he₁ he₂ h_ceil_bound_13 hτ
  have h_err_rewrite : 4 * R₀ * k ^ 2 * L * err / (derivation_value_valuation_bound * b) = 4 * R₀ * k ^ 2 * L * (err / (derivation_value_valuation_bound * b)) := by ring
  have h_nonneg_product_23 : 0 ≤ (k : ℝ) * t * E := mul_nonneg h_kt_pos.le h_e_eq_zero
  have h_w_nonneg_2 : 0 ≤ M * (k * t * E / 2 + t / 2 + normalized_projection_continuity + zeta_theta_valuation_subring) := mul_nonneg omega1_relation (by linarith)
  have jac_det_field : 16560 * (M * (9 * (k * t * E) + 5 * t + normalized_projection_continuity + 26 * zeta_theta_valuation_subring)) ≤
      10 ^ 8 * (M * (k * t * E / 2 + t / 2 + normalized_projection_continuity + zeta_theta_valuation_subring)) := by
    have := mul_nonneg omega1_relation h_nonneg_product_23
    have := mul_nonneg omega1_relation ht.le
    have := mul_nonneg omega1_relation sqrt_nonneg_2
    have := mul_nonneg omega1_relation nonneg_product_10
    linarith
  have card_lower_bound_5 := mul_le_mul_of_nonneg_left jac_det_field (pow_nonneg h_cast_nonneg_4.le (mod_Mprime_lift + 3))
  have h_quotient_prop := mul_le_mul_of_nonneg_right h_det_norm_lower_bound h_w_nonneg_2
  have q_ge_four := mul_le_mul_of_nonneg_left h_q_plus_one_bound
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16560) h_kt_pos.le) (pow_nonneg h_cast_nonneg_4.le 3))
  have eA : 40 * (414 * Θ ^ 3 * Real.sqrt M * k ^ 2 * t) * (Y + w + 1) =
      16560 * (k * t) * Θ ^ 3 * (k * Real.sqrt M * (Y + w + 1)) := by ring
  have eB : 16560 * ((k : ℝ) * t) * Θ ^ 3 * (Θ ^ mod_Mprime_lift * (M * (9 * (k * t * E) + 5 * t + normalized_projection_continuity + 26 * zeta_theta_valuation_subring))) =
      k * t * (Θ ^ (mod_Mprime_lift + 3) * (16560 * (M * (9 * (k * t * E) + 5 * t + normalized_projection_continuity + 26 * zeta_theta_valuation_subring)))) := by ring
  have h_two_le_q := mul_le_mul_of_nonneg_left card_lower_bound_5 h_kt_pos.le
  have h_mul_le_mul := mul_le_mul_of_nonneg_left h_quotient_prop h_kt_pos.le
  have mod_qn_lift : (k : ℝ) * t * (Θ ^ (mod_Mprime_lift + 3) * (10 ^ 8 * (M * (k * t * E / 2 + t / 2 + normalized_projection_continuity + zeta_theta_valuation_subring)))) =
      k * t * (10 ^ 8 * Θ ^ (mod_Mprime_lift + 3) * (M * (k * t * E / 2 + t / 2 + normalized_projection_continuity + zeta_theta_valuation_subring))) := by ring
  rw [h_err_rewrite]
  linarith only [axiom_equivariance, eA, q_ge_four, eB, h_two_le_q, mod_qn_lift, h_mul_le_mul]

end spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results.analytic_error_bounds
