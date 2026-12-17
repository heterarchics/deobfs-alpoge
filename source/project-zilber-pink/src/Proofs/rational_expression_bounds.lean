module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.concentration_distance_and_product_bounds

namespace good_parameters_structure_diophantine_approximation_parameters

theorem log_x_nonneg_and_bounded {N T G' e' c x : ℝ} (hN : 1 ≤ N) (hT : 100 ≤ T) (one_le_pow_bound : 1 ≤ G') (he'0 : 0 < e')
    (const_fn_bound : Real.log (G' / e') ≤ T) (h_meet_step : N ≤ Real.exp T) (hc0 : 0 ≤ c) (hc : c ≤ 16) (hx1 : 1 ≤ x)
    (hx : x ≤ c * N ^ 2 * (G' / e')) : 0 ≤ Real.log x ∧ Real.log x ≤ 4 * T := by
  refine ⟨Real.log_nonneg hx1, ?_⟩
  rw [Real.log_le_iff_le_exp (by linarith)]
  have hE : T + 1 ≤ Real.exp T := Real.add_one_le_exp T
  have zero_character_bounded_denominator : 0 ≤ G' / e' := div_nonneg (by linarith) he'0.le
  have hq : G' / e' ≤ Real.exp T := (Real.log_le_iff_le_exp (div_pos (by linarith) he'0)).1 const_fn_bound
  have hN2 : N ^ 2 ≤ Real.exp T ^ 2 := pow_le_pow_left₀ (by linarith) h_meet_step 2
  have h4 : Real.exp (4 * T) = Real.exp T * Real.exp T ^ 2 * Real.exp T := by
    rw [show 4 * T = T + T + T + T by ring, Real.exp_add, Real.exp_add, Real.exp_add]; ring
  rw [h4]
  calc x ≤ c * N ^ 2 * (G' / e') := hx
    _ ≤ Real.exp T * Real.exp T ^ 2 * Real.exp T :=
      mul_le_mul (mul_le_mul (by linarith) hN2 (by positivity) (by positivity)) hq zero_character_bounded_denominator (by positivity)

theorem scaling {supported_by_K_only N T G G' : ℝ} (supported_by_k_3 : 1 ≤ supported_by_K_only) (hN : 1 ≤ N) (analytic_approx_3 : 1 ≤ T) (one_le_pow_bound : 1 ≤ G')
    (hG : (50 * supported_by_K_only * N ^ 2 * T) ^ 2 * G' ≤ G) :
    2500 * (N * (supported_by_K_only * N ^ 2 * T * G')) ≤ G ∧ 2500 * (supported_by_K_only * N ^ 2 * T * G') ≤ G ∧ N ≤ G ∧
      200000 * (supported_by_K_only * N ^ 7 * G' * (supported_by_K_only * N ^ 2 * T * G')) ≤ G ^ 3 := by
  have valuation_bound_submodule_2 : 0 ≤ N := by linarith
  have h_pow_nonneg_3 : 0 ≤ G' := by linarith
  have h_case : 1 ≤ supported_by_K_only * T := one_le_mul_of_one_le_of_one_le supported_by_k_3 analytic_approx_3
  have hNN : N ≤ N ^ 2 := by nlinarith
  have one_le_n_sq : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN
  have hP1 : 1 ≤ supported_by_K_only * N ^ 2 * T := by
    linarith [mul_nonneg (sub_nonneg.2 h_case) (sub_nonneg.2 one_le_n_sq)]
  have hPN : N ≤ supported_by_K_only * N ^ 2 * T := by linarith [mul_nonneg (sq_nonneg N) (sub_nonneg.2 h_case)]
  have hK1 : 1 ≤ supported_by_K_only * N ^ 2 * T * G' := by
    linarith [mul_nonneg (sub_nonneg.2 hP1) (sub_nonneg.2 one_le_pow_bound)]
  have hK0 : 0 ≤ supported_by_K_only * N ^ 2 * T * G' := by linarith
  have hGK : 2500 * (supported_by_K_only * N ^ 2 * T) * (supported_by_K_only * N ^ 2 * T * G') ≤ G := by linarith
  have h_big_mul_le : 2500 * (N * (supported_by_K_only * N ^ 2 * T * G')) ≤ G := by
    linarith [mul_le_mul_of_nonneg_right hPN hK0]
  have g_le_n : N ≤ G := by linarith [mul_le_mul_of_nonneg_left hK1 valuation_bound_submodule_2, mul_nonneg valuation_bound_submodule_2 hK0]
  have h_min_spec : 0 ≤ G := by linarith
  have h_nonneg_product_11 : 0 ≤ 2500 * (supported_by_K_only * N ^ 2 * T) * (supported_by_K_only * N ^ 2 * T * G') := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ supported_by_K_only * N ^ 2 * T) hK0]
  have h_log_height_nonneg_3 : 0 ≤ N ^ 7 * G' * (supported_by_K_only * N ^ 2 * T * G') := mul_nonneg (mul_nonneg (pow_nonneg valuation_bound_submodule_2 7) h_pow_nonneg_3) hK0
  have h1 := mul_le_mul (mul_le_mul hGK hGK h_nonneg_product_11 h_min_spec) g_le_n valuation_bound_submodule_2 (mul_nonneg h_min_spec h_min_spec)
  have h2 : supported_by_K_only ≤ supported_by_K_only ^ 3 * T ^ 3 := by
    have : 1 ≤ supported_by_K_only ^ 2 * T ^ 3 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ supported_by_k_3) (one_le_pow₀ analytic_approx_3)
    linarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ supported_by_K_only)]
  have h3 := mul_le_mul_of_nonneg_right h2 h_log_height_nonneg_3
  have h4 : 0 ≤ supported_by_K_only ^ 3 * T ^ 3 * (N ^ 7 * G' * (supported_by_K_only * N ^ 2 * T * G')) := mul_nonneg (by positivity) h_log_height_nonneg_3
  refine ⟨h_big_mul_le, by linarith [mul_le_mul_of_nonneg_right hP1 hK0], g_le_n, ?_⟩
  linarith [h1, h3, h4]

theorem rational_expression_bounds_by_Lambda {d supported_by_K_only N T G e Λ G' A H₁ M₂ H₂ : ℝ} (moller_column_decomposition : 1 ≤ d) (hdc : d ≤ supported_by_K_only) (hN : 1 ≤ N)
    (hT : 100 ≤ T) (h_ideal_gen_prop : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T) (hΛ : (G / e) ^ 20 ≤ Λ) (one_le_pow_bound : 1 ≤ G')
    (hG : (50 * supported_by_K_only * N ^ 2 * T) ^ 2 * G' ≤ G) (h_poly_coeff_nonneg : 0 ≤ A) (hA : A ≤ 3 * N * G') (h_h1_nonneg : 0 ≤ H₁)
    (hH₁ : H₁ ≤ 13 * (supported_by_K_only * N ^ 2 * T * G')) (m_nonneg : 0 ≤ M₂) (hM₂ : M₂ ≤ 8 * N ^ 2 * G') (h2_nonneg : 0 ≤ H₂)
    (hH₂ : H₂ ≤ 45 * N * (supported_by_K_only * N ^ 2 * T * G')) :
    d * (8 * A * N ^ 3 * H₁) / (e / (4 * N)) ^ 3 ≤ Λ ∧ d * (8 * M₂ * N ^ 3 * H₂) / (e / 4) ^ 3 ≤ Λ ∧
      2 * M₂ ≤ G ∧ H₂ ≤ G := by
  have supported_by_k_3 : 1 ≤ supported_by_K_only := moller_column_decomposition.trans hdc
  have analytic_approx_3 : 1 ≤ T := by linarith
  have valuation_bound_submodule_2 : 0 ≤ N := by linarith
  have h_pow_nonneg_3 : 0 ≤ G' := by linarith
  obtain ⟨h_big_mul_le, hGK, g_le_n, h_poly_ineq_2⟩ := scaling supported_by_k_3 hN analytic_approx_3 one_le_pow_bound hG
  have h_case : 1 ≤ supported_by_K_only * T := one_le_mul_of_one_le_of_one_le supported_by_k_3 analytic_approx_3
  have hK0 : 0 ≤ supported_by_K_only * N ^ 2 * T * G' := by
    linarith [mul_le_mul_of_nonneg_left h_case (mul_nonneg (sq_nonneg N) h_pow_nonneg_3), mul_nonneg (sq_nonneg N) h_pow_nonneg_3]
  have h_min_spec : 0 ≤ G := by linarith
  have log_height_nonneg_2 : 0 ≤ supported_by_K_only * N ^ 7 * G' * (supported_by_K_only * N ^ 2 * T * G') :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg valuation_bound_submodule_2 7)) h_pow_nonneg_3) hK0
  have hT' : 1 / T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h_one_le_ratio_2 : 1 ≤ G / e := by rw [le_div_iff₀ he]; linarith
  have hfin : ∀ X : ℝ, X ≤ G ^ 3 → X / e ^ 3 ≤ Λ := fun X hX =>
    calc X / e ^ 3 ≤ G ^ 3 / e ^ 3 := div_le_div_of_nonneg_right hX (pow_pos he 3).le
      _ = (G / e) ^ 3 := (div_pow G e 3).symm
      _ ≤ (G / e) ^ 20 := pow_le_pow_right₀ h_one_le_ratio_2 (by norm_num)
      _ ≤ Λ := hΛ
  have nonneg_product_7 : 0 ≤ 3 * N * G' := by have := mul_nonneg valuation_bound_submodule_2 h_pow_nonneg_3; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_pow, div_div_eq_mul_div]
    apply hfin
    have s1 := mul_le_mul hA hH₁ h_h1_nonneg nonneg_product_7
    have s2 : 8 * A * N ^ 3 * H₁ ≤ 8 * (3 * N * G') * N ^ 3 * (13 * (supported_by_K_only * N ^ 2 * T * G')) := by
      linarith [mul_le_mul_of_nonneg_left s1 (pow_nonneg valuation_bound_submodule_2 3)]
    have s0 : 0 ≤ 8 * A * N ^ 3 * H₁ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h_poly_coeff_nonneg) (pow_nonneg valuation_bound_submodule_2 3)) h_h1_nonneg
    have cancellation_mod_three := mul_le_mul hdc s2 s0 (by linarith)
    have existence_bound_nat_param := mul_le_mul_of_nonneg_right cancellation_mod_three (pow_nonneg (by linarith : (0 : ℝ) ≤ 4 * N) 3)
    linarith [existence_bound_nat_param, h_poly_ineq_2, log_height_nonneg_2]
  · rw [div_pow, div_div_eq_mul_div]
    apply hfin
    have omega1_relation : 0 ≤ 8 * N ^ 2 * G' := by have := mul_nonneg (sq_nonneg N) h_pow_nonneg_3; linarith
    have s1 := mul_le_mul hM₂ hH₂ h2_nonneg omega1_relation
    have s2 : 8 * M₂ * N ^ 3 * H₂ ≤
        8 * (8 * N ^ 2 * G') * N ^ 3 * (45 * N * (supported_by_K_only * N ^ 2 * T * G')) := by
      linarith [mul_le_mul_of_nonneg_left s1 (pow_nonneg valuation_bound_submodule_2 3)]
    have s0 : 0 ≤ 8 * M₂ * N ^ 3 * H₂ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) m_nonneg) (pow_nonneg valuation_bound_submodule_2 3)) h2_nonneg
    have cancellation_mod_three := mul_le_mul hdc s2 s0 (by linarith)
    have existence_bound_nat_param := mul_le_mul_of_nonneg_right cancellation_mod_three (by norm_num : (0 : ℝ) ≤ 4 ^ 3)
    have h_iterate_growth : 0 ≤ supported_by_K_only * N ^ 6 * G' * (supported_by_K_only * N ^ 2 * T * G') := by
      have := mul_nonneg (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ supported_by_K_only) (pow_nonneg valuation_bound_submodule_2 6)) h_pow_nonneg_3) hK0
      linarith
    have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left hN h_iterate_growth
    linarith [existence_bound_nat_param, h_poly_ineq_2, log_height_nonneg_2, reduction_coordinate_height_dichotomy]
  · linarith [mul_le_mul_of_nonneg_left h_case (mul_nonneg (sq_nonneg N) h_pow_nonneg_3)]
  · linarith [mul_nonneg valuation_bound_submodule_2 hK0]

theorem theta_bound_existence {d supported_by_K_only N T G' L₁ L₂ : ℝ} (moller_column_decomposition : 1 ≤ d) (hdc : d ≤ supported_by_K_only) (hN : 1 ≤ N) (hT : 100 ≤ T)
    (one_le_pow_bound : 1 ≤ G') (witness_exists_4 : 0 ≤ L₁) (h1b : L₁ ≤ 4 * T) (h_abs_bound_3 : 0 ≤ L₂) (h2b : L₂ ≤ 4 * T) :
    0 ≤ N * (G' + 2) ∧ N * (G' + 2) ≤ 3 * N * G' ∧
    0 ≤ N * G' + supported_by_K_only * N * (N * (G' + 2)) * L₁ ∧
    N * G' + supported_by_K_only * N * (N * (G' + 2)) * L₁ ≤ 13 * (supported_by_K_only * N ^ 2 * T * G') ∧
    0 ≤ N * (2 * (N * (G' + 2)) + 2) ∧ N * (2 * (N * (G' + 2)) + 2) ≤ 8 * N ^ 2 * G' ∧
    0 ≤ N * (N * G' + supported_by_K_only * N * (N * (G' + 2)) * L₁) + supported_by_K_only * N * (N * (2 * (N * (G' + 2)) + 2)) * L₂ ∧
    N * (N * G' + supported_by_K_only * N * (N * (G' + 2)) * L₁) + supported_by_K_only * N * (N * (2 * (N * (G' + 2)) + 2)) * L₂ ≤
      45 * N * (supported_by_K_only * N ^ 2 * T * G') := by
  have valuation_bound_submodule_2 : 0 ≤ N := by linarith
  have h_pow_nonneg_3 : 0 ≤ G' := by linarith
  have supported_by_k_3 : 0 ≤ supported_by_K_only := by linarith
  have pow_le_house_pow : 0 ≤ supported_by_K_only * N := mul_nonneg supported_by_k_3 valuation_bound_submodule_2
  have nonneg_product_7 : 0 ≤ N * G' := mul_nonneg valuation_bound_submodule_2 h_pow_nonneg_3
  have hNN : N ≤ N ^ 2 := by linarith [mul_le_mul_of_nonneg_left hN valuation_bound_submodule_2]
  have h_n_sq_le : N ^ 2 ≤ N ^ 2 * G' := by linarith [mul_le_mul_of_nonneg_left one_le_pow_bound (sq_nonneg N)]
  have h_nonneg_product_34 : 0 ≤ N ^ 2 * G' := mul_nonneg (sq_nonneg N) h_pow_nonneg_3
  have h_case : 1 ≤ supported_by_K_only * T := one_le_mul_of_one_le_of_one_le (moller_column_decomposition.trans hdc) (by linarith)
  have hK : N ^ 2 * G' ≤ supported_by_K_only * N ^ 2 * T * G' := by
    linarith [mul_le_mul_of_nonneg_left h_case h_nonneg_product_34]
  have h_poly_coeff_nonneg : 0 ≤ N * (G' + 2) := by linarith
  have hA : N * (G' + 2) ≤ 3 * N * G' := by linarith [mul_le_mul_of_nonneg_left one_le_pow_bound valuation_bound_submodule_2]
  have hI0 : 0 ≤ supported_by_K_only * N * (N * (G' + 2)) * L₁ := mul_nonneg (mul_nonneg pow_le_house_pow h_poly_coeff_nonneg) witness_exists_4
  have h_h1_nonneg : 0 ≤ N * G' + supported_by_K_only * N * (N * (G' + 2)) * L₁ := by linarith
  have hH₁ : N * G' + supported_by_K_only * N * (N * (G' + 2)) * L₁ ≤ 13 * (supported_by_K_only * N ^ 2 * T * G') := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hA pow_le_house_pow) h1b witness_exists_4
      (by linarith [mul_nonneg pow_le_house_pow nonneg_product_7])
    linarith [mul_le_mul_of_nonneg_right hNN h_pow_nonneg_3]
  have m_nonneg : 0 ≤ N * (2 * (N * (G' + 2)) + 2) := by linarith [sq_nonneg N]
  have hM₂ : N * (2 * (N * (G' + 2)) + 2) ≤ 8 * N ^ 2 * G' := by linarith
  have zero_in_ideal_2 : 0 ≤ supported_by_K_only * N * (N * (2 * (N * (G' + 2)) + 2)) * L₂ := mul_nonneg (mul_nonneg pow_le_house_pow m_nonneg) h_abs_bound_3
  refine ⟨h_poly_coeff_nonneg, hA, h_h1_nonneg, hH₁, m_nonneg, hM₂, by linarith [mul_nonneg valuation_bound_submodule_2 h_h1_nonneg], ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hH₁ valuation_bound_submodule_2
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hM₂ pow_le_house_pow) h2b h_abs_bound_3 (by linarith [mul_nonneg pow_le_house_pow h_nonneg_product_34])
  linarith

end good_parameters_structure_diophantine_approximation_parameters

theorem log_substituted_bounds_by_Lambda {d supported_by_K_only N T G e Λ G' e' : ℝ} (moller_column_decomposition : 1 ≤ d) (hdc : d ≤ supported_by_K_only) (hN : 1 ≤ N) (hT : 100 ≤ T)
    (h_ideal_gen_prop : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T) (hΛ : (G / e) ^ 20 ≤ Λ) (one_le_pow_bound : 1 ≤ G') (he'0 : 0 < e')
    (h_e_prime : e' ≤ 1) (const_fn_bound : Real.log (G' / e') ≤ T) (h_meet_step : N ≤ Real.exp T)
    (hG : (50 * supported_by_K_only * N ^ 2 * T) ^ 2 * G' ≤ G) :
    0 ≤ N * G' + supported_by_K_only * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)) ∧
    d * (8 * (N * (G' + 2)) * N ^ 3 *
        (N * G' + supported_by_K_only * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)))) /
      (e / (4 * N)) ^ 3 ≤ Λ ∧
    d * (8 * (N * (2 * (N * (G' + 2)) + 2)) * N ^ 3 *
        (N * (N * G' + supported_by_K_only * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N))) +
          supported_by_K_only * N * (N * (2 * (N * (G' + 2)) + 2)) * Real.log (2 * (N * (2 * (N * (G' + 2)) + 2)) / e'))) /
      (e / 4) ^ 3 ≤ Λ ∧
    2 * (N * (2 * (N * (G' + 2)) + 2)) ≤ G ∧
    N * (N * G' + supported_by_K_only * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N))) +
        supported_by_K_only * N * (N * (2 * (N * (G' + 2)) + 2)) * Real.log (2 * (N * (2 * (N * (G' + 2)) + 2)) / e') ≤ G := by
  have valuation_bound_submodule_2 : 0 ≤ N := by linarith
  have h_pow_nonneg_3 : 0 ≤ G' := by linarith
  have hNN : N ≤ N ^ 2 := by linarith [mul_le_mul_of_nonneg_left hN valuation_bound_submodule_2]
  have one_le_n_sq : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN
  have h_n_sq_le : N ^ 2 ≤ N ^ 2 * G' := by linarith [mul_le_mul_of_nonneg_left one_le_pow_bound (sq_nonneg N)]
  have h_nonneg_product_34 : 0 ≤ N ^ 2 * G' := mul_nonneg (sq_nonneg N) h_pow_nonneg_3
  have h_w_lt_a : 1 ≤ 2 * (N * (G' + 2)) / (e' / N) := by
    rw [div_div_eq_mul_div, le_div_iff₀ he'0]; linarith
  have h_ct_witness : 2 * (N * (G' + 2)) / (e' / N) ≤ 6 * N ^ 2 * (G' / e') := by
    rw [div_div_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) he'0.le
  have bound_inequality : 1 ≤ 2 * (N * (2 * (N * (G' + 2)) + 2)) / e' := by
    rw [le_div_iff₀ he'0]; linarith
  have nested_product_bound : 2 * (N * (2 * (N * (G' + 2)) + 2)) / e' ≤ 16 * N ^ 2 * (G' / e') := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) he'0.le
  obtain ⟨witness_exists_4, h1b⟩ := good_parameters_structure_diophantine_approximation_parameters.log_x_nonneg_and_bounded hN hT one_le_pow_bound he'0 const_fn_bound h_meet_step (by norm_num : (0 : ℝ) ≤ 6)
    (by norm_num) h_w_lt_a h_ct_witness
  obtain ⟨h_abs_bound_3, h2b⟩ := good_parameters_structure_diophantine_approximation_parameters.log_x_nonneg_and_bounded hN hT one_le_pow_bound he'0 const_fn_bound h_meet_step (by norm_num : (0 : ℝ) ≤ 16)
    (by norm_num) bound_inequality nested_product_bound
  generalize Real.log (2 * (N * (G' + 2)) / (e' / N)) = L₁ at witness_exists_4 h1b ⊢
  generalize Real.log (2 * (N * (2 * (N * (G' + 2)) + 2)) / e') = L₂ at h_abs_bound_3 h2b ⊢
  obtain ⟨h_poly_coeff_nonneg, hA, h_h1_nonneg, hH₁, m_nonneg, hM₂, h2_nonneg, hH₂⟩ := good_parameters_structure_diophantine_approximation_parameters.theta_bound_existence moller_column_decomposition hdc hN hT one_le_pow_bound witness_exists_4 h1b h_abs_bound_3 h2b
  exact ⟨h_h1_nonneg, good_parameters_structure_diophantine_approximation_parameters.rational_expression_bounds_by_Lambda moller_column_decomposition hdc hN hT h_ideal_gen_prop he he1 hΛ one_le_pow_bound hG h_poly_coeff_nonneg hA h_h1_nonneg hH₁ m_nonneg hM₂ h2_nonneg hH₂⟩

end additive_combinatorics_sieve.Field.field_galois_approximation.concentration_distance_and_product_bounds
