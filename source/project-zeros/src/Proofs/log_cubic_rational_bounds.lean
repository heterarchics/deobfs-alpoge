module
public import Proofs.radius_log_inequalities

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.log_cubic_rational_bounds

theorem log_product_le_pow {G e N c : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (three_n_le_gn : 10 * N ≤ G) (hc0 : 0 ≤ c) (hc : c ≤ G) :
    e * (N * G + c * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / e)) ≤ G ^ 7 := by
  set M := N * (G + 2) with hM
  have wronskian_valuation_bounds_2 : 1 ≤ G := by linarith
  have h_min_spec : 0 ≤ G := by linarith
  have h_bound_ng : N ≤ G := by linarith
  have valuation_bound_submodule_2 : 0 ≤ N := by linarith
  have hM1 : 1 ≤ M := by nlinarith
  have place_log_norm_bound : M ≤ 2 * G ^ 2 := by nlinarith
  have hq : 1 ≤ 2 * M / e := by rw [le_div_iff₀ he]; linarith
  have nonvanishing_log_representation : Real.log (2 * M / e) ≤ 2 * M / e :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) he)).trans (by linarith)
  have h1 : e * (N * G) ≤ G ^ 2 := by nlinarith
  have hk : 0 ≤ c * N * M := by positivity
  have h2 : e * (c * N * M * Real.log (2 * M / e)) ≤ 2 * c * N * M ^ 2 := by
    have : e * (c * N * M * Real.log (2 * M / e)) ≤ e * (c * N * M * (2 * M / e)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left nonvanishing_log_representation hk) he.le
    have heq : e * (c * N * M * (2 * M / e)) = 2 * c * N * M ^ 2 := by field_simp
    linarith
  have hM2 : M ^ 2 ≤ 4 * G ^ 4 := by nlinarith
  have pow_le_house_pow : c * N ≤ G * G := mul_le_mul hc h_bound_ng valuation_bound_submodule_2 h_min_spec
  have h3 : 2 * c * N * M ^ 2 ≤ 8 * G ^ 6 := by
    have := mul_le_mul pow_le_house_pow hM2 (sq_nonneg M) (by positivity)
    nlinarith
  have gram_det_to_integrality : 9 * G ^ 6 ≤ G ^ 7 := by
    have : 9 * G ^ 6 ≤ G * G ^ 6 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [show G * G ^ 6 = G ^ 7 by ring]
  have pow_le_pow_9 : G ^ 2 ≤ G ^ 6 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
  have hsplit : e * (N * G + c * N * M * Real.log (2 * M / e)) =
      e * (N * G) + e * (c * N * M * Real.log (2 * M / e)) := by ring
  rw [hsplit]
  linarith

theorem cubic_bound_by {G e N Λ d I : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (three_n_le_gn : 10 * N ≤ G) (hΛ : (G / e) ^ 20 ≤ Λ) (moller_character_formula : 0 ≤ d) (hd : d ≤ G) (hI0 : 0 ≤ I)
    (hI : e * I ≤ G ^ 7) :
    d * (8 * (N * (G + 2)) * N ^ 3 * I) / (e / 4) ^ 3 ≤ Λ := by
  set M := N * (G + 2) with hM
  have wronskian_valuation_bounds_2 : 1 ≤ G := by linarith
  have h_min_spec : 0 ≤ G := by linarith
  have h_bound_ng : N ≤ G := by linarith
  have valuation_bound_submodule_2 : 0 ≤ N := by linarith
  have place_log_norm_bound : M ≤ 2 * G ^ 2 := by nlinarith
  have omega1_relation : 0 ≤ M := by positivity
  have h_scaled_bound_8 : N ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ valuation_bound_submodule_2 h_bound_ng 3
  have level_dvd_m : d * M ≤ G * (2 * G ^ 2) := mul_le_mul hd place_log_norm_bound omega1_relation h_min_spec
  have h_dmn_le_bound : d * M * N ^ 3 ≤ 2 * G ^ 6 := by
    have := mul_le_mul level_dvd_m h_scaled_bound_8 (by positivity) (by positivity)
    nlinarith
  have hL : e ^ 4 * (d * (8 * M * N ^ 3 * I) / (e / 4) ^ 3) = 512 * (d * M * N ^ 3) * (e * I) := by
    field_simp; ring
  have hR : 512 * (d * M * N ^ 3) * (e * I) ≤ 512 * (2 * G ^ 6) * G ^ 7 := by
    have h0 : 0 ≤ e * I := mul_nonneg he.le hI0
    have := mul_le_mul h_dmn_le_bound hI h0 (by positivity)
    nlinarith
  have h_lift_2 : 1024 * G ^ 13 ≤ G ^ 20 := by
    have h7 : (1024 : ℝ) ≤ G ^ 7 :=
      calc (1024 : ℝ) ≤ 100 ^ 7 := by norm_num
        _ ≤ G ^ 7 := pow_le_pow_left₀ (by norm_num) hG 7
    have := mul_le_mul_of_nonneg_right h7 (pow_nonneg h_min_spec 13)
    nlinarith [show G ^ 7 * G ^ 13 = G ^ 20 by ring]
  have h_frac_tail_sum : e ^ 16 ≤ 1 := pow_le_one₀ he.le (by linarith)
  have const_fn_bound : e ^ 4 * (G / e) ^ 20 = G ^ 20 / e ^ 16 := by field_simp
  have group_power_bound : G ^ 20 ≤ G ^ 20 / e ^ 16 := by
    rw [le_div_iff₀ (pow_pos he 16)]
    exact mul_le_of_le_one_right (pow_nonneg h_min_spec 20) h_frac_tail_sum
  have h_component_weight_3 : 0 < e ^ 4 := pow_pos he 4
  have key : e ^ 4 * (d * (8 * M * N ^ 3 * I) / (e / 4) ^ 3) ≤ e ^ 4 * Λ := by
    rw [hL]
    calc 512 * (d * M * N ^ 3) * (e * I) ≤ 512 * (2 * G ^ 6) * G ^ 7 := hR
      _ = 1024 * G ^ 13 := by ring
      _ ≤ G ^ 20 := h_lift_2
      _ ≤ G ^ 20 / e ^ 16 := group_power_bound
      _ = e ^ 4 * (G / e) ^ 20 := const_fn_bound.symm
      _ ≤ e ^ 4 * Λ := mul_le_mul_of_nonneg_left hΛ h_component_weight_3.le
  exact le_of_mul_le_mul_left key h_component_weight_3

theorem rational_expression_bound_log_cubic_rational_bounds {G e N Λ B d c I : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (three_n_le_gn : 10 * N ≤ G) (hΛ : (G / e) ^ 20 ≤ Λ) (hB : B ^ 2 ≤ Λ) (moller_character_formula : 0 ≤ d) (hd : d ≤ G)
    (hc0 : 0 ≤ c) (hc : c ≤ G) (hI0 : 0 ≤ I) (hI : e * I ≤ G ^ 7) :
    d * (B + I + c * (2 * (N * (G + 2)) + 1) * (2 * (2 * (N * (G + 2)) + 1) / (e / 64))) /
      (e ^ 2 / (512 * (2 * (N * (G + 2)) + 1)) * Λ) ≤ 1 / 10 := by
  set M := N * (G + 2) with hM
  set T := 2 * M + 1 with hT
  set W := c * T * (2 * T / (e / 64)) with hW
  have wronskian_valuation_bounds_2 : 1 ≤ G := by linarith
  have h_min_spec : 0 ≤ G := by linarith
  have h_bound_ng : N ≤ G := by linarith
  have valuation_bound_submodule_2 : 0 ≤ N := by linarith
  have place_log_norm_bound : M ≤ 2 * G ^ 2 := by nlinarith
  have omega1_relation : 0 ≤ M := by positivity
  have valuation_subring_integral : 0 < T := by linarith
  have h_t_upper_bound : T ≤ 5 * G ^ 2 := by nlinarith
  have euler_eval_in_span : e * W = 128 * c * T ^ 2 := by rw [hW]; field_simp; ring
  have iterated_tower_bounds_2 : T ^ 2 ≤ 25 * G ^ 4 := by nlinarith
  have h_case : c * T ^ 2 ≤ G * (25 * G ^ 4) := mul_le_mul hc iterated_tower_bounds_2 (sq_nonneg T) h_min_spec
  have power_bound_8 : 3200 * G ^ 5 ≤ G ^ 7 := by
    have term_pfijol : (3200 : ℝ) ≤ G ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right term_pfijol (pow_nonneg h_min_spec 5)
    nlinarith [show G ^ 2 * G ^ 5 = G ^ 7 by ring]
  have inv_comp_away : e * W ≤ G ^ 7 := by nlinarith
  have h_w_nonneg_2 : 0 ≤ e * W := by rw [euler_eval_in_span]; positivity
  have h_lambda_pos : 0 < Λ := lt_of_lt_of_le (pow_pos (div_pos (by linarith) he) 20) hΛ
  set s := Real.sqrt Λ with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = Λ := Real.sq_sqrt h_lambda_pos.le
  have hBs : |B| ≤ s := Real.abs_le_sqrt hB
  have hQ : (G / e) ^ 10 ≤ s := by
    have h1 := Real.sqrt_le_sqrt hΛ
    rwa [show (G / e) ^ 20 = ((G / e) ^ 10) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h1
  have hY : G ^ 10 ≤ e ^ 2 * s := by
    have const_fn_bound : G ^ 10 = e ^ 10 * (G / e) ^ 10 := by field_simp
    have h_e_le_e_pow_10 : e ^ 10 ≤ e ^ 2 := pow_le_pow_of_le_one he.le (by linarith) (by norm_num)
    calc G ^ 10 = e ^ 10 * (G / e) ^ 10 := const_fn_bound
      _ ≤ e ^ 2 * (G / e) ^ 10 := mul_le_mul_of_nonneg_right h_e_le_e_pow_10 (by positivity)
      _ ≤ e ^ 2 * s := mul_le_mul_of_nonneg_left hQ (by positivity)
  have hXY : e ^ 2 * s ≤ e * s := by
    have : e ^ 2 ≤ e := by nlinarith
    exact mul_le_mul_of_nonneg_right this hs0
  have sub_ne_zero_2 : G ^ 10 ≤ e * s := hY.trans hXY
  have h_log_height_nonneg_4 : 0 ≤ e * s := mul_nonneg he.le hs0
  have h_degree_bound_10 : e * B ≤ e * s := mul_le_mul_of_nonneg_left ((le_abs_self B).trans hBs) he.le
  have hBg : -(e * s) ≤ e * B := by
    have h : -s ≤ B := by linarith [neg_abs_le B]
    calc -(e * s) = e * (-s) := by ring
      _ ≤ e * B := mul_le_mul_of_nonneg_left h he.le
  have h_other_coords_zero : 0 ≤ e * I := mul_nonneg he.le hI0
  have hP : e * B + e * I + e * W ≤ e * s + 2 * G ^ 7 := by linarith only [h_degree_bound_10, hI, inv_comp_away]
  have h_moller : d * (5120 * T) ≤ 25600 * G ^ 3 := by
    have h := mul_le_mul hd (show 5120 * T ≤ 5120 * (5 * G ^ 2) by linarith) (by linarith) h_min_spec
    exact h.trans (le_of_eq (by ring))
  have h_nonneg_product_16 : 0 ≤ d * (5120 * T) := by positivity
  have h_derivation_bounds : (102400 : ℝ) ≤ G ^ 7 :=
    calc (102400 : ℝ) ≤ 100 ^ 7 := by norm_num
      _ ≤ G ^ 7 := pow_le_pow_left₀ (by norm_num) hG 7
  have field_descent_to_valuation : 1 ≤ G ^ 3 := one_le_pow₀ wronskian_valuation_bounds_2
  have h_g_le_iterate : 102400 * G ^ 3 ≤ G ^ 10 := by
    have := mul_le_mul_of_nonneg_right h_derivation_bounds (pow_nonneg h_min_spec 3)
    linarith only [this, show G ^ 7 * G ^ 3 = G ^ 10 by ring]
  have transcendence_linear_dependence_from_unique_derivation : (102400 : ℝ) ≤ e * s := by linarith only [h_g_le_iterate, field_descent_to_valuation, sub_ne_zero_2]
  have hfin : (25600 * G ^ 3) * (e * s + 2 * G ^ 7) ≤ (e * s) * G ^ 10 := by
    have a1 : (e * s) * (51200 * G ^ 3) ≤ (e * s) * (G ^ 10 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [h_g_le_iterate]) h_log_height_nonneg_4
    have a2 : 51200 * G ^ 10 ≤ (e * s) / 2 * G ^ 10 :=
      mul_le_mul_of_nonneg_right (by linarith only [transcendence_linear_dependence_from_unique_derivation]) (by positivity)
    have a3 : (e * s) * (25600 * G ^ 3) ≤ (e * s) * (51200 * G ^ 3) :=
      mul_le_mul_of_nonneg_left (by linarith only [field_descent_to_valuation]) h_log_height_nonneg_4
    have e1 : (25600 * G ^ 3) * (e * s + 2 * G ^ 7) = (e * s) * (25600 * G ^ 3) + 51200 * G ^ 10 := by ring
    have e2 : (e * s) * (G ^ 10 / 2) + (e * s) / 2 * G ^ 10 = (e * s) * G ^ 10 := by ring
    rw [e1]
    linarith only [a1, a2, a3, e2]
  have key : e * (d * (B + I + W) * (5120 * T)) ≤ e * (e ^ 2 * Λ) := by
    calc e * (d * (B + I + W) * (5120 * T)) = (d * (5120 * T)) * (e * B + e * I + e * W) := by ring
      _ ≤ (d * (5120 * T)) * (e * s + 2 * G ^ 7) := mul_le_mul_of_nonneg_left hP h_nonneg_product_16
      _ ≤ (25600 * G ^ 3) * (e * s + 2 * G ^ 7) :=
          mul_le_mul_of_nonneg_right h_moller (by positivity)
      _ ≤ (e * s) * G ^ 10 := hfin
      _ ≤ (e * s) * (e ^ 2 * s) := mul_le_mul_of_nonneg_left hY h_log_height_nonneg_4
      _ = e * (e ^ 2 * Λ) := by rw [← hss]; ring
  have log_bound_8 : d * (B + I + W) * (5120 * T) ≤ e ^ 2 * Λ := le_of_mul_le_mul_left key he
  have hD : 0 < e ^ 2 / (512 * T) * Λ := mul_pos (div_pos (pow_pos he 2) (by linarith)) h_lambda_pos
  rw [div_le_iff₀ hD]
  have hasFDeriv_re_of_hasDerivAt : 1 / 10 * (e ^ 2 / (512 * T) * Λ) = e ^ 2 * Λ / (5120 * T) := by field_simp; ring
  rw [hasFDeriv_re_of_hasDerivAt, le_div_iff₀ (by linarith)]
  linarith [log_bound_8]

end additive_combinatorics_sieve.Field.field_galois_approximation.log_cubic_rational_bounds
