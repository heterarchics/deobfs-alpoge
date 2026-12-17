module

public import Mathlib

@[expose] public section

noncomputable section
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.parameter_inequality_bound_2

theorem parameter_inequality_bound {d supported_by_K_only C_valuation_submodule_constructions_2 q_expansion_image_ball e₁ e G Λ M S₀ entropy_height_bounds S : ℝ} (moller_column_decomposition : 1 ≤ d) (hdc : d ≤ supported_by_K_only) (hcM : supported_by_K_only ≤ M)
    (hR1 : 1 ≤ C_valuation_submodule_constructions_2) (h_intro_14 : C_valuation_submodule_constructions_2 ≤ M) (hB0 : 0 ≤ q_expansion_image_ball) (b_mul_m_eq_one : q_expansion_image_ball ≤ M) (he₁ : 0 < e₁) (h_e1_le_one : e₁ ≤ 1)
    (h_e1_m3_bound : 1 ≤ e₁ * M ^ 3) (he : 0 < e) (he1 : e ≤ 1) (h_orth_nilp : 1 ≤ e * M) (h_min_spec : 0 ≤ G) (h_comap_aeval : G ≤ M) (hM : 100 ≤ M)
    (hΛ : M ^ 20 ≤ Λ) (h_regulator_bound : S₀ = d * (C_valuation_submodule_constructions_2 + 2))
    (h_def_eq_2 : entropy_height_bounds = d * q_expansion_image_ball + supported_by_K_only * d * S₀ * Real.log (2 * S₀ / e₁)) (hS : S = 2 * S₀ + G + 2 * e) :
    d * (8 * S₀ * d ^ 3 * entropy_height_bounds) / e ^ 3 ≤ Λ ∧
      d * (entropy_height_bounds + G + supported_by_K_only * S * (2 * S / e)) / (e ^ 2 / (8 * S) * Λ) ≤ 1 / 2 := by
  have hM1 : 1 ≤ M := by linarith
  have omega1_relation : 0 < M := by linarith
  have moller_character_formula : 0 ≤ d := by linarith
  have level_dvd_m : d ≤ M := hdc.trans hcM
  have hc0 : 0 ≤ supported_by_K_only := by linarith
  have h_nonneg_3 : 0 < S₀ := by rw [h_regulator_bound]; positivity
  have h_s0_bound : S₀ ≤ 3 * M ^ 2 := by rw [h_regulator_bound]; nlinarith
  have h_inv_e1_bound : e₁⁻¹ ≤ M ^ 3 := by
    rw [inv_eq_one_div, div_le_iff₀ he₁]; linarith [mul_comm e₁ (M ^ 3)]
  have h_level_bound_2 : e⁻¹ ≤ M := by
    rw [inv_eq_one_div, div_le_iff₀ he]; linarith [mul_comm e M]
  have h_inv_nonneg_4 : 0 ≤ e⁻¹ := inv_nonneg.2 he.le
  have zero_character_bounded_denominator : 0 < 2 * S₀ / e₁ := by positivity
  have h_log_nonneg_59 : 0 ≤ Real.log (2 * S₀ / e₁) := Real.log_nonneg (by rw [le_div_iff₀ he₁]; nlinarith)
  have hq : 2 * S₀ / e₁ ≤ 6 * M ^ 5 := by
    rw [div_eq_mul_inv]
    calc 2 * S₀ * e₁⁻¹ ≤ (2 * (3 * M ^ 2)) * M ^ 3 :=
          mul_le_mul (by linarith) h_inv_e1_bound (inv_nonneg.2 he₁.le) (by positivity)
      _ = 6 * M ^ 5 := by ring
  have nonvanishing_log_representation : Real.log (2 * S₀ / e₁) ≤ 6 * M ^ 5 := by
    have := Real.log_le_sub_one_of_pos zero_character_bounded_denominator; linarith
  have height_nonneg : 0 ≤ entropy_height_bounds := by rw [h_def_eq_2]; positivity
  have height_bound_2 : entropy_height_bounds ≤ 19 * M ^ 9 := by
    rw [h_def_eq_2]
    have h1 : d * q_expansion_image_ball ≤ M * M := mul_le_mul level_dvd_m b_mul_m_eq_one hB0 omega1_relation.le
    have h2 : supported_by_K_only * d * S₀ * Real.log (2 * S₀ / e₁) ≤ M * M * (3 * M ^ 2) * (6 * M ^ 5) :=
      mul_le_mul (mul_le_mul (mul_le_mul hcM level_dvd_m moller_character_formula omega1_relation.le) h_s0_bound h_nonneg_3.le (by positivity)) nonvanishing_log_representation h_log_nonneg_59
        (by positivity)
    have h3 : M * M ≤ M ^ 9 := by
      rw [← pow_two]; exact pow_le_pow_right₀ hM1 (by norm_num)
    have h4 : M * M * (3 * M ^ 2) * (6 * M ^ 5) = 18 * M ^ 9 := by ring
    linarith
  constructor
  · have hnum : d * (8 * S₀ * d ^ 3 * entropy_height_bounds) ≤ M * (8 * (3 * M ^ 2) * M ^ 3 * (19 * M ^ 9)) :=
      mul_le_mul level_dvd_m (mul_le_mul (mul_le_mul (by linarith) (pow_le_pow_left₀ moller_character_formula level_dvd_m 3) (by positivity)
        (by positivity)) height_bound_2 height_nonneg (by positivity)) (by positivity) omega1_relation.le
    have bound_m_squared : (456 : ℝ) ≤ M ^ 2 := by nlinarith
    calc d * (8 * S₀ * d ^ 3 * entropy_height_bounds) / e ^ 3 = d * (8 * S₀ * d ^ 3 * entropy_height_bounds) * e⁻¹ ^ 3 := by
          rw [div_eq_mul_inv, inv_pow]
      _ ≤ (M * (8 * (3 * M ^ 2) * M ^ 3 * (19 * M ^ 9))) * M ^ 3 :=
          mul_le_mul hnum (pow_le_pow_left₀ h_inv_nonneg_4 h_level_bound_2 3) (by positivity) (by positivity)
      _ = 456 * M ^ 18 := by ring
      _ ≤ M ^ 2 * M ^ 18 := mul_le_mul_of_nonneg_right bound_m_squared (by positivity)
      _ = M ^ 20 := by ring
      _ ≤ Λ := hΛ
  · have m_le_m_sq : M ≤ M ^ 2 := by nlinarith
    have hSM : S ≤ 8 * M ^ 2 :=     by rw [hS]; linarith
    have hS0 : 0 < S := by rw [hS]; positivity
    have h_norm_nonzero : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
    have h_iter_le : 2 * S / e ≤ 16 * M ^ 3 := by
      rw [div_eq_mul_inv]
      calc 2 * S * e⁻¹ ≤ (2 * (8    * M ^ 2)) * M := mul_le_mul (by linarith) h_level_bound_2 h_inv_nonneg_4 (by positivity)
        _ = 16 * M ^ 3 := by ring
    have h_nonneg_ratio_7 : 0 ≤ 2 * S / e := by positivity
    have imag_lower_bound : supported_by_K_only * S * (2 * S / e) ≤ M * (8 * M ^ 2) * (16 * M ^ 3) :=
      mul_le_mul (mul_le_mul hcM    hSM hS0.le omega1_relation.le) h_iter_le h_nonneg_ratio_7 (by positivity)
    have filtered_filtration : G ≤ M ^ 9 := h_comap_aeval.trans (le_self_pow₀ hM1 (by norm_num))
    have h_log_p_gt : M ^ 6 ≤ M ^ 9 := pow_le_pow_right₀ hM1 (by norm_num)
    have opaque_X_property_from_group_data : entropy_height_bounds + G + supported_by_K_only * S * (2 * S / e) ≤ 148 * M ^ 9 := by nlinarith
    have h_analytic_closure : 0 ≤ entropy_height_bounds + G + supported_by_K_only * S * (2 * S / e) := by positivity
    have hA : d * (entropy_height_bounds + G + supported_by_K_only * S * (2 * S / e)) ≤ M * (148 * M ^ 9) := mul_le_mul level_dvd_m opaque_X_property_from_group_data h_analytic_closure omega1_relation.le
    have h_growth_lower : (2 * 9472 : ℝ) ≤ M ^ 6 := by
      have : (100 : ℝ) ^ 6 ≤ M ^    6 := pow_le_pow_left₀ (by norm_num) hM 6
      linarith
    have key : d * (entropy_height_bounds + G + supported_by_K_only * S * (2 * S / e)) * (8 * S) * e⁻¹ ^ 2 ≤ Λ / 2 := by
      calc d * (entropy_height_bounds + G + supported_by_K_only * S * (2 * S / e)) * (8 * S) * e⁻¹ ^ 2
          ≤ (M * (148 * M ^ 9))     * (8 * (8 * M ^ 2)) * M ^ 2 :=
            mul_le_mul (mul_le_mul  hA (by linarith) (by positivity) (by positivity))
              (pow_le_pow_left₀     h_inv_nonneg_4 h_level_bound_2 2) (by positivity) (by positivity)
        _ = 9472 * M ^ 14 := by     ring
        _ ≤ M ^ 6 * M ^ 14 / 2 :=   by
          have := mul_le_mul_of_nonneg_right h_growth_lower (pow_pos omega1_relation 14).le
          linarith
        _ = M ^ 20 / 2 := by ring
        _ ≤ Λ / 2 := by linarith
    have h_ne_symm : e ≠ 0 := he.ne'
    have nonempty_set : S ≠ 0 := hS0.ne'
    rw [div_le_iff₀ (by positivity)]
    have hk : 0 ≤ e ^ 2 / (8 * S)   := by positivity
    generalize d * (entropy_height_bounds + G + supported_by_K_only * S * (2 * S / e)) = A at key ⊢
    have fiber_product_construction : A = A * (8 * S) * e⁻¹ ^ 2 * (e ^ 2 / (8 * S)) := by
      field_simp
    calc A = A * (8 * S) * e⁻¹ ^    2 * (e ^ 2 / (8 * S)) := fiber_product_construction
      _ ≤ (Λ / 2) * (e ^ 2 / (8     * S)) := mul_le_mul_of_nonneg_right key hk
      _ = 1 / 2 * (e ^ 2 / (8 *     S) * Λ) := by ring

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.parameter_inequality_bound_2
