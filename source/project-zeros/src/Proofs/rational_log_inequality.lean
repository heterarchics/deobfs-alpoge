module
public import Proofs.analytic_bound_rational
public import Proofs.rational_expression_bound
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
namespace complex_rational_inequalities

theorem complex_rational_inequality {S G L l B Q Λ k R d supported_by_K_only : ℝ} (hS : 100 ≤ S) (h_s_upper_bound : S ^ 50 ≤ G) (hΛ : G ^ 1000 ≤ Λ)
    (h_finrank_le_s : L ^ 40 ≤ S) (hL : 2 ≤ L) (from_membership : 1 ≤ k) (algebra_map_mem_2 : k ≤ L ^ 2) (hR1 : 1 ≤ R)
    (hR : R ≤ 100 * l * L ^ 2 + 4) (l_ne_one : 1 ≤ l) (rat_smul_apply : l ^ 2 ≤ G) (hB : B ≤ l * S) (hQ : 1 ≤ Q)
    (h_log_eq : Real.log Q ≤ S ^ (1 / 4 : ℝ)) (moller_character_formula : 0 ≤ d) (hdc : d ≤ supported_by_K_only) (h_support_bound_3 : supported_by_K_only ^ 10 ≤ S) :
    (k + 1) * (d * (4 * (k * R + 1) * (supported_by_K_only / 1000 * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) / Λ) ≤ (S ^ 9)⁻¹ := by
  have hS1 : 1 ≤ S := by linarith
  have h_zero_locus_nonzero : S ≤ G := (le_self_pow₀ hS1 (by norm_num)).trans h_s_upper_bound
  have h_scale_lower : 100 ≤ G := by linarith
  have wronskian_valuation_bounds_2 : 1 ≤ G := by linarith
  have h_min_spec : 0 ≤ G := by linarith
  have complexification_tensor_lift : 1 ≤ L := by linarith
  have gamma_reduced_eq : L ≤ G := ((le_self_pow₀ complexification_tensor_lift (by norm_num)).trans h_finrank_le_s).trans h_zero_locus_nonzero
  have l_le_g : l ≤ G := (le_self_pow₀ l_ne_one (by norm_num)).trans rat_smul_apply
  have transition_matrix_existence : 0 ≤ k := by linarith
  have r_nonneg : 0 ≤ R := by linarith
  have h_last_bound_3 : 0 ≤ l := by linarith
  have term_pfijol : G ^ 2 = G * G := by ring
  have h_alg_map_mem : k ≤ G ^ 2 := algebra_map_mem_2.trans (pow_le_pow_left₀ (by linarith) gamma_reduced_eq 2)
  have h_lift_mem_span : l * L ^ 2 ≤ G ^ 3 := by
    have h1 : L ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (by linarith) gamma_reduced_eq 2
    calc l * L ^ 2 ≤ G * G ^ 2 := mul_le_mul l_le_g h1 (by positivity) h_min_spec
      _ = G ^ 3 := by ring
  have field_descent_to_valuation : 1 ≤ G ^ 3 := one_le_pow₀ wronskian_valuation_bounds_2
  have h_sq_lower_bound : 10000 ≤ G ^ 2 := by
    have h := mul_le_mul h_scale_lower h_scale_lower (by norm_num) h_min_spec
    linarith
  have h_smul_collinear : R ≤ G ^ 5 := by
    have h := mul_le_mul_of_nonneg_right h_sq_lower_bound (by positivity : (0 : ℝ) ≤ G ^ 3)
    have h5 : G ^ 5 = G ^ 2 * G ^ 3 := by ring
    rw [h5]; linarith
  have hK1 : 1 ≤ k * R + 1 := by have := mul_nonneg transition_matrix_existence r_nonneg; linarith
  have hK0 : 0 ≤ k * R + 1 := by linarith
  have hKG : k * R + 1 ≤ G ^ 8 := by
    have h7 : k * R ≤ G ^ 7 := by
      calc k * R ≤ G ^ 2 * G ^ 5 := mul_le_mul h_alg_map_mem h_smul_collinear r_nonneg (by positivity)
        _ = G ^ 7 := by ring
    have z_sub_x_ne_zero : G ^ 8 = G * G ^ 7 := by ring
    have h_pow_le_one_3 : 1 ≤ G ^ 7 := one_le_pow₀ wronskian_valuation_bounds_2
    have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 7)
    rw [z_sub_x_ne_zero]; linarith
  have k_succ_le_cube : k + 1 ≤ G ^ 3 := by
    have h3 : G ^ 3 = G * G ^ 2 := by ring
    have h21 : 1 ≤ G ^ 2 := one_le_pow₀ wronskian_valuation_bounds_2
    have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 2)
    rw [h3]; linarith
  have valuation_bound_10 : l * B ≤ G ^ 2 := by
    calc l * B ≤ l * (l * S) := mul_le_mul_of_nonneg_left hB h_last_bound_3
      _ = l ^ 2 * S := by ring
      _ ≤ G * G := mul_le_mul rat_smul_apply h_zero_locus_nonzero (by linarith) h_min_spec
      _ = G ^ 2 := by ring
  have hX : k * (l * B) ≤ G ^ 4 := by
    calc k * (l * B) ≤ k * G ^ 2 := mul_le_mul_of_nonneg_left valuation_bound_10 transition_matrix_existence
      _ ≤ G ^ 2 * G ^ 2 := mul_le_mul_of_nonneg_right h_alg_map_mem (by positivity)
      _ = G ^ 4 := by ring
  have h_log_nonneg_26 : Real.log (2 * k * (k * R + 1)) ≤ G ^ 11 := by
    have hpos : 0 ≤ 2 * k * (k * R + 1) := by positivity
    have hb : 2 * k * (k * R + 1) ≤ G ^ 11 := by
      have eval_sum_result : k * (k * R + 1) ≤ G ^ 10 := by
        calc k * (k * R + 1) ≤ G ^ 2 * G ^ 8 := mul_le_mul h_alg_map_mem hKG hK0 (by positivity)
          _ = G ^ 10 := by ring
      calc 2 * k * (k * R + 1) = 2 * (k * (k * R + 1)) := by ring
        _ ≤ G * G ^ 10 := mul_le_mul (by linarith) eval_sum_result (by positivity) h_min_spec
        _ = G ^ 11 := by ring
    exact (Real.log_le_self hpos).trans hb
  have log_q_le_g : Real.log Q ≤ G := by
    have h : S ^ (1 / 4 : ℝ) ≤ S ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
    rw [Real.rpow_one] at h
    linarith
  have log_nonneg_24 : Real.log k ≤ G ^ 2 := (Real.log_le_self transition_matrix_existence).trans h_alg_map_mem
  have hY : Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k ≤ G ^ 12 := by
    have h_iso : G ≤ G ^ 11 := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)
    have g2_bound : G ^ 2 ≤ G ^ 11 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
    have h12 : G ^ 12 = G * G ^ 11 := by ring
    have h := mul_le_mul_of_nonneg_right (by linarith : (3 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 11)
    rw [h12]; linarith
  have hK2 : (k * R + 1) ^ 2 ≤ G ^ 16 := by
    calc (k * R + 1) ^ 2 ≤ (G ^ 8) ^ 2 := pow_le_pow_left₀ hK0 hKG 2
      _ = G ^ 16 := by ring
  have one_point_weighted_sum_probabilistic_independence_bounds : k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k) ≤ G ^ 29 := by
    have h1 : (k * R + 1) ^ 2 *
        (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k) ≤ G ^ 28 := by
      calc _ ≤ (k * R + 1) ^ 2 * G ^ 12 := mul_le_mul_of_nonneg_left hY (by positivity)
        _ ≤ G ^ 16 * G ^ 12 := mul_le_mul_of_nonneg_right hK2 (by positivity)
        _ = G ^ 28 := by ring
    have h4 : G ^ 4 ≤ G ^ 28 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
    have hundred_q_pow_le : G ^ 29 = G * G ^ 28 := by ring
    have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 28)
    rw [hundred_q_pow_le]; linarith
  have hN : (k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) +
      (k * R + 1) ^ 2 * (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))
      ≤ 8000 * G ^ 56 := by
    have hA : 2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
        (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k)) ≤ 2000 * G ^ 45 := by
      calc _ ≤ 2000 * (k * R + 1) ^ 2 * G ^ 29 := mul_le_mul_of_nonneg_left one_point_weighted_sum_probabilistic_independence_bounds (by positivity)
        _ ≤ 2000 * G ^ 16 * G ^ 29 := by gcongr
        _ = 2000 * G ^ 45 := by ring
    have hA' : 4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
        (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))) ≤ 8000 * G ^ 53 := by
      calc _ ≤ 4 * (k * R + 1) * (2000 * G ^ 45) := mul_le_mul_of_nonneg_left hA (by positivity)
        _ ≤ 4 * G ^ 8 * (2000 * G ^ 45) := by gcongr
        _ = 8000 * G ^ 53 := by ring
    calc _ ≤ (k + 1) * (8000 * G ^ 53) := mul_le_mul_of_nonneg_left hA' (by positivity)
      _ ≤ G ^ 3 * (8000 * G ^ 53) := by gcongr
      _ = 8000 * G ^ 56 := by ring
  have h_norm_nonzero : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_inv_bound : 0 < S ^ 9 := by positivity
  have imag_lower_bound : supported_by_K_only ≤ S := by
    rcases le_or_gt supported_by_K_only 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num)).trans h_support_bound_3
  have hc0 : 0 ≤ supported_by_K_only := moller_character_formula.trans hdc
  have power_series_homogenized_eval : d * supported_by_K_only / 1000 ≤ G ^ 2 := by
    have h1 : d * supported_by_K_only ≤ S * S := mul_le_mul (hdc.trans imag_lower_bound) imag_lower_bound hc0 (by linarith)
    have h2 : S * S ≤ G ^ 2 := by
      rw [sq]; exact mul_le_mul h_zero_locus_nonzero h_zero_locus_nonzero (by linarith) h_min_spec
    have h3 : 0 ≤ d * supported_by_K_only := mul_nonneg moller_character_formula hc0
    linarith
  have hfin : G ^ 2 * (8000 * G ^ 56) * S ^ 9 ≤ Λ := by
    have h_sub_ne_zero : S ^ 9 ≤ G ^ 9 := pow_le_pow_left₀ (by linarith) h_zero_locus_nonzero 9
    have g_sq_lower_bound : 8000 ≤ G ^ 2 := by linarith
    calc G ^ 2 * (8000 * G ^ 56) * S ^ 9 ≤ G ^ 2 * (G ^ 2 * G ^ 56) * G ^ 9 := by gcongr
      _ = G ^ 69 := by ring
      _ ≤ G ^ 1000 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
      _ ≤ Λ := hΛ
  have c0_nonneg : 0 ≤ d * supported_by_K_only / 1000 := by have := mul_nonneg moller_character_formula hc0; linarith
  have key : d * supported_by_K_only / 1000 * ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) ≤ G ^ 2 * (8000 * G ^ 56) := by
    rcases le_total 0 ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) with h | h
    · exact mul_le_mul power_series_homogenized_eval hN h (by positivity)
    · have h1 : d * supported_by_K_only / 1000 * ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos c0_nonneg h
      have h2 : 0 ≤ G ^ 2 * (8000 * G ^ 56) := by positivity
      linarith
  have hrw : (k + 1) * (d * (4 * (k * R + 1) * (supported_by_K_only / 1000 * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) / Λ) =
      d * supported_by_K_only / 1000 * ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) / Λ := by ring
  rw [hrw, div_le_iff₀ h_norm_nonzero, inv_mul_eq_div, le_div_iff₀ h_inv_bound]
  calc _ ≤ G ^ 2 * (8000 * G ^ 56) * S ^ 9 := mul_le_mul_of_nonneg_right key h_inv_bound.le
    _ ≤ Λ := hfin

theorem second_parameter_inequality {S L l a lq k R d supported_by_K_only : ℝ} (hS : 100 ≤ S) (hL : 2 ≤ L) (h_finrank_le_s : L ^ 42 ≤ S) (hl : S ^ 60 ≤ l)
    (h_log_le_self : Real.log l ≤ L) (ha0 : 0 ≤ a) (ha : a ≤ 4 * S ^ (-(1 / 2) : ℝ)) (zero_character_bounded_denominator : 0 ≤ lq)
    (hq : lq ≤ S ^ (1 / 4 : ℝ)) (k_at_least_three : 3 ≤ k) (algebra_map_mem_2 : k ≤ L ^ 2) (hR1 : 1 ≤ R) (hR : R ≤ 100 * l * L ^ 2 + 4)
    (moller_column_decomposition : 1 ≤ d) (hdc : d ≤ supported_by_K_only) (supported_by_k_3 : supported_by_K_only ≤ L) :
    (lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) + supported_by_K_only * k ^ 3 * R ^ 2 * Real.log (4 * d * k ^ 2 * R)) /
      (k * l) ≤ l * L ^ 42 := by
  have half_t_lower : L ^ 40 ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) h_finrank_le_s
  have h0 := additive_combinatorics_sieve.rational_expression_upper_bound hS hL half_t_lower hl h_log_le_self ha0 ha zero_character_bounded_denominator hq k_at_least_three algebra_map_mem_2 hR1 hR
  have l_ne_one : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) hl
  have exists_compatible_beta : 0 < k * l := by positivity
  rw [div_le_iff₀ exists_compatible_beta] at h0 ⊢
  have hT : 0 ≤ 20 * k ^ 2 * (l * a + 4) * (l + l * a + 4) := by positivity
  have h_radical_pos : 36 ≤ 4 * k ^ 2 * R := by nlinarith
  have h_log_nonneg_26 : 1 ≤ Real.log (4 * k ^ 2 * R) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have log_le_id : Real.log (4 * d * k ^ 2 * R) = Real.log (4 * k ^ 2 * R) + Real.log d := by
    rw [show 4 * d * k ^ 2 * R = (4 * k ^ 2 * R) * d by ring, Real.log_mul (by positivity) (by positivity)]
  have log_d_plus_two_nonneg : 0 ≤ Real.log d := Real.log_nonneg moller_column_decomposition
  have h_log_nonneg_49 : Real.log d ≤ L := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hc0 : 0 ≤ supported_by_K_only := by linarith
  have hA : supported_by_K_only * (Real.log (4 * k ^ 2 * R) + Real.log d) ≤ 2000 * L ^ 2 * Real.log (4 * k ^ 2 * R) := by
    have h1 : supported_by_K_only * (Real.log (4 * k ^ 2 * R) + Real.log d) ≤ L * (Real.log (4 * k ^ 2 * R) + L) :=
      mul_le_mul supported_by_k_3 (by linarith) (by positivity) (by linarith)
    have h2 : L * Real.log (4 * k ^ 2 * R) ≤ L ^ 2 * Real.log (4 * k ^ 2 * R) := by
      have : L ≤ L ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by linarith)
    have h3 : L ^ 2 ≤ L ^ 2 * Real.log (4 * k ^ 2 * R) := le_mul_of_one_le_right (by positivity) h_log_nonneg_26
    have h4 : 0 ≤ L ^ 2 * Real.log (4 * k ^ 2 * R) := by positivity
    nlinarith
  have transition_matrix_existence : 0 ≤ k ^ 3 * R ^ 2 := by positivity
  have hB' : supported_by_K_only * k ^ 3 * R ^ 2 * Real.log (4 * d * k ^ 2 * R) ≤
      L ^ 2 * (2000 * k ^ 3 * R ^ 2 * Real.log (4 * k ^ 2 * R)) := by
    rw [log_le_id]
    calc supported_by_K_only * k ^ 3 * R ^ 2 * (Real.log (4 * k ^ 2 * R) + Real.log d)
        = k ^ 3 * R ^ 2 * (supported_by_K_only * (Real.log (4 * k ^ 2 * R) + Real.log d)) := by ring
      _ ≤ k ^ 3 * R ^ 2 * (2000 * L ^ 2 * Real.log (4 * k ^ 2 * R)) := mul_le_mul_of_nonneg_left hA transition_matrix_existence
      _ = _ := by ring
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hC : lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) ≤
      L ^ 2 * (lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4))) :=
    le_mul_of_one_le_left (mul_nonneg zero_character_bounded_denominator hT) hL2
  calc _ ≤ L ^ 2 * (lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) +
        2000 * k ^ 3 * R ^ 2 * Real.log (4 * k ^ 2 * R)) := by linarith
    _ ≤ L ^ 2 * (l * L ^ 40 * (k * l)) := mul_le_mul_of_nonneg_left h0 (by positivity)
    _ = l * L ^ 42 * (k * l) := by ring

end complex_rational_inequalities
end additive_combinatorics_sieve.Field.field_galois_approximation
