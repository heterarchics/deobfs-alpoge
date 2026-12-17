module

public import Proofs.parameter_construction_bounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.independent_set_frobenius_density

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_large_smooth_number (a : ℝ) (ha : 0 ≤ a) (cH d K₀ : ℕ) (hd : 1 ≤ d) (uniform_exponent B : ℝ) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ (lo Y supported_by_K_only q : ℝ) (q₀ : ℕ), 1 ≤ lo → lo ≤ Y → Real.log Y ≤ B * Real.log x → supported_by_K_only ^ 10 ≤ Real.log x →
      x ^ 2 ≤ Real.log q → 0 < q → x ^ cost_expression_a_cH a cH ≤ q₀ → (q₀ : ℝ) ≤ 2 * x ^ cost_expression_a_cH a cH →
      power_product_q0_x_a_d d q₀ x a ≤ x ^ (40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31))) ∧ 100 ≤ power_product_q0_x_a_d d q₀ x a ∧
      x ≤ power_product_q0_x_a_d d q₀ x a ∧ supported_by_K_only ^ 10 ≤ power_product_q0_x_a_d d q₀ x a ∧ Real.log lo ≤ Real.sqrt (power_product_q0_x_a_d d q₀ x a) ∧
      Real.log Y ≤ Real.sqrt (power_product_q0_x_a_d d q₀ x a) ∧ 10 * |uniform_exponent| * max supported_by_K_only 1 ≤ power_product_q0_x_a_d d q₀ x a ∧ (K₀ : ℝ) < q₀ ∧
      x ≤ q₀ ∧ (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) ≤ power_product_q0_x_a_d d q₀ x a ∧ ((q₀ : ℝ) ^ 2) ^ d ≤ power_product_q0_x_a_d d q₀ x a ∧
      (d : ℝ) * (q₀ : ℝ) ^ 2 ≤ power_product_q0_x_a_d d q₀ x a ∧ Real.log ((q₀ : ℝ) ^ 2) ≤ power_product_q0_x_a_d d q₀ x a ∧
      (q₀ : ℝ) ^ ⌈x⌉₊ * lo ^ 3 ≤ q := by
  set C := cost_expression_a_cH a cH with h_c_def_3
  have h_c_lower_bound_4 : 80 ≤ C := by
    have h0 : (0 : ℝ) ≤ (a + 12) * cH := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    simp only [h_c_def_3, cost_expression_a_cH]
    linarith
  have hK0 : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
  have hB0 := abs_nonneg B
  have hc0 := abs_nonneg uniform_exponent
  set T : ℝ := 4 * |B| + 50 * |uniform_exponent| + 4 * C + K₀ + 10 with hT
  refine ⟨T ^ 4, fun x hx lo Y supported_by_K_only q q₀ hlo h_lo_bounded hY supported_by_k_3 norm_inv_two_rat_le_one hq h_extra_30 t_fourth_bound => ?_⟩
  have t_plus_s1_ne : 10 ≤ T := by linarith
  have h_indep_family_2 : T ≤ T ^ 4 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have eval_nonzero : T ≤ x := le_trans h_indep_family_2 hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have lam_ge_hundred : (100 : ℝ) ≤ x := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) t_plus_s1_ne 4
    norm_num at h
    linarith
  set t : ℝ := x ^ ((1 : ℝ) / 4) with ht
  have height_of_finite_family_nonneg : 0 ≤ t := Real.rpow_nonneg hx0.le _
  have galois_descent_main_group_action_analytic_chart_data : t ^ 4 = x := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have h_tendsto_2 : T ≤ t := by
    have h4 : T ^ 4 ≤ t ^ 4 := by rw [galois_descent_main_group_action_analytic_chart_data]; exact hx
    exact le_of_pow_le_pow_left₀ (by norm_num) height_of_finite_family_nonneg h4
  have ten_le_t : 10 ≤ t := le_trans t_plus_s1_ne h_tendsto_2
  have h_height_bound_23 : Real.log x ≤ 4 * t := by
    rw [← galois_descent_main_group_action_analytic_chart_data, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < t)
    push_cast
    linarith
  have log_nonneg_21 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have log_le_sub_one : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
  have h_sqrt_eq_3 : Real.sqrt x = t ^ 2 := by
    rw [← galois_descent_main_group_action_analytic_chart_data, show t ^ 4 = (t ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hxC : x ≤ x ^ C := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ C := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hxq : x ≤ (q₀ : ℝ) := le_trans hxC h_extra_30
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q₀ := by linarith
  have h_valuation_le : (2 : ℝ) ≤ q₀ := by linarith
  have h_q0_norm_pos : (0 : ℝ) < q₀ := by linarith
  have h_mem_inf : 0 ≤ x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
  have hxa : 1 ≤ x ^ (4 * (a + 30)) := Real.one_le_rpow hx1 (by linarith)
  have h_x_eq_const : x ≤ x ^ (4 * (a + 30)) := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_one_le_pow_21 : (1 : ℝ) ≤ (q₀ : ℝ) ^ (10 * d) := one_le_pow₀ integral_valued_implies_bounded_denominator
  have one_point_weighted_sum_probabilistic_independence_bounds : power_product_q0_x_a_d d q₀ x a = (q₀ : ℝ) ^ (10 * d) * x ^ (4 * (a + 30)) := rfl
  have h_is_integral_14 : x ≤ power_product_q0_x_a_d d q₀ x a :=
    le_trans h_x_eq_const (by rw [one_point_weighted_sum_probabilistic_independence_bounds]; exact le_mul_of_one_le_left h_mem_inf h_one_le_pow_21)
  have q_le_exp_z : (q₀ : ℝ) ^ (10 * d) ≤ power_product_q0_x_a_d d q₀ x a := by
    rw [one_point_weighted_sum_probabilistic_independence_bounds]; exact le_mul_of_one_le_right (by positivity) hxa
  have evaluation_property : t ^ 2 ≤ Real.sqrt (power_product_q0_x_a_d d q₀ x a) := by
    rw [← h_sqrt_eq_3]; exact Real.sqrt_le_sqrt h_is_integral_14
  have hBt : 4 * |B| ≤ t := by linarith
  have h_le_log : B * Real.log x ≤ t ^ 2 := by
    have h1 : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) log_nonneg_21
    have h2 : |B| * Real.log x ≤ |B| * (4 * t) := mul_le_mul_of_nonneg_left h_height_bound_23 hB0
    have h3 : 4 * |B| * t ≤ t * t := mul_le_mul_of_nonneg_right hBt height_of_finite_family_nonneg
    linarith
  have h_log_le_log_3 : Real.log lo ≤ Real.log Y := Real.log_le_log (by linarith) h_lo_bounded
  have h_lo_nonneg_2 : 0 ≤ Real.log lo := Real.log_nonneg hlo
  have hE : power_product_q0_x_a_d d q₀ x a ≤ x ^ (40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31))) := by
    have h_pow_le_pow_21 : (q₀ : ℝ) ^ (10 * d) ≤ (2 * x ^ C) ^ (10 * d) := pow_le_pow_left₀ h_q0_norm_pos.le t_fourth_bound _
    have h_d2_x_zero : (2 * x ^ C) ^ (10 * d) ≤ x ^ ((10 * d : ℕ) : ℝ) * x ^ (C * ((10 * d : ℕ) : ℝ)) := by
      rw [mul_pow, Real.rpow_natCast, Real.rpow_mul hx0.le, Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) _)
        (pow_nonneg (Real.rpow_nonneg hx0.le C) _)
    have hsum : x ^ ((10 * d : ℕ) : ℝ) * x ^ (C * ((10 * d : ℕ) : ℝ)) * x ^ (4 * (a + 30))
        = x ^ (((10 * d : ℕ) : ℝ) + C * ((10 * d : ℕ) : ℝ) + 4 * (a + 30)) := by
      rw [Real.rpow_add hx0, Real.rpow_add hx0]
    have exp_nilpotent_intertiner : ((10 * d : ℕ) : ℝ) + C * ((10 * d : ℕ) : ℝ) + 4 * (a + 30)
        ≤ 40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31)) := by
      have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have h1 : 0 ≤ (d : ℝ) * ((a + 12) * cH) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (Nat.cast_nonneg _))
      have h2 : 0 ≤ ((d : ℝ) - 1) * a := mul_nonneg (by linarith) ha
      simp only [h_c_def_3, cost_expression_a_cH]
      push_cast
      linarith
    calc power_product_q0_x_a_d d q₀ x a = (q₀ : ℝ) ^ (10 * d) * x ^ (4 * (a + 30)) := rfl
      _ ≤ (2 * x ^ C) ^ (10 * d) * x ^ (4 * (a + 30)) := mul_le_mul_of_nonneg_right h_pow_le_pow_21 h_mem_inf
      _ ≤ x ^ ((10 * d : ℕ) : ℝ) * x ^ (C * ((10 * d : ℕ) : ℝ)) * x ^ (4 * (a + 30)) :=
          mul_le_mul_of_nonneg_right h_d2_x_zero h_mem_inf
      _ = _ := hsum
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 exp_nilpotent_intertiner
  have h_uniform_exponent : 10 * |uniform_exponent| * max supported_by_K_only 1 ≤ power_product_q0_x_a_d d q₀ x a := by
    have hm : max supported_by_K_only 1 ≤ 1 + 4 * t := by
      rcases le_or_gt supported_by_K_only 1 with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h.le]
        have : supported_by_K_only ≤ supported_by_K_only ^ 10 := by
          calc supported_by_K_only = supported_by_K_only ^ 1 := (pow_one _).symm
            _ ≤ supported_by_K_only ^ 10 := pow_le_pow_right₀ h.le (by norm_num)
        linarith
    have hct : 50 * |uniform_exponent| ≤ t := by linarith
    have h1 : 10 * |uniform_exponent| * max supported_by_K_only 1 ≤ 10 * |uniform_exponent| * (1 + 4 * t) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    have h2 : |uniform_exponent| * 1 ≤ |uniform_exponent| * t := mul_le_mul_of_nonneg_left (by linarith) hc0
    have h3 : 50 * |uniform_exponent| * t ≤ t * t := mul_le_mul_of_nonneg_right hct height_of_finite_family_nonneg
    have h4 : t * t ≤ x := by
      rw [← galois_descent_main_group_action_analytic_chart_data]
      have h5 : (1 : ℝ) ≤ t * t := by nlinarith only [ten_le_t]
      have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left h5 (mul_nonneg height_of_finite_family_nonneg height_of_finite_family_nonneg)
      linarith
    linarith
  have hlast : (q₀ : ℝ) ^ ⌈x⌉₊ * lo ^ 3 ≤ q := by
    have lo_pos : 0 < lo := by linarith
    have h_poly_coeff_nonneg : 0 < (q₀ : ℝ) ^ ⌈x⌉₊ := pow_pos h_q0_norm_pos _
    have l_pos : 0 < lo ^ 3 := pow_pos lo_pos 3
    rw [← Real.log_le_log_iff (mul_pos h_poly_coeff_nonneg l_pos) hq, Real.log_mul h_poly_coeff_nonneg.ne' l_pos.ne', Real.log_pow,
      Real.log_pow]
    have hn : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx0.le).le
    have hlq : Real.log q₀ ≤ 1 + C * (4 * t) := by
      have h1 : Real.log q₀ ≤ Real.log (2 * x ^ C) := Real.log_le_log h_q0_norm_pos t_fourth_bound
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 C).ne', Real.log_rpow hx0] at h1
      have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      have h3 : C * Real.log x ≤ C * (4 * t) := mul_le_mul_of_nonneg_left h_height_bound_23 (by linarith)
      linarith
    have h_log_pos_6 : 0 ≤ Real.log q₀ := Real.log_nonneg integral_valued_implies_bounded_denominator
    have h_log_ratio : Real.log lo ≤ t ^ 2 := by linarith
    have h_c_le_t : 1 + C * (4 * t) ≤ t ^ 2 := by
      have h4 : 4 * C + 10 ≤ t := by linarith
      have h5 : (4 * C + 10) * t ≤ t * t := mul_le_mul_of_nonneg_right h4 height_of_finite_family_nonneg
      linarith
    have hA : (⌈x⌉₊ : ℝ) * Real.log q₀ ≤ (x + 1) * t ^ 2 := by
      calc (⌈x⌉₊ : ℝ) * Real.log q₀ ≤ (x + 1) * Real.log q₀ := mul_le_mul_of_nonneg_right hn h_log_pos_6
        _ ≤ (x + 1) * t ^ 2 := by
          have hlt : Real.log (q₀ : ℝ) ≤ t ^ 2 := by linarith
          have j_inv_variant_div : (0 : ℝ) ≤ x + 1 := by linarith
          exact mul_le_mul_of_nonneg_left hlt j_inv_variant_div
    have hfin : (x + 1) * t ^ 2 + 3 * t ^ 2 ≤ x ^ 2 := by
      rw [← galois_descent_main_group_action_analytic_chart_data]
      have hs0 : (0 : ℝ) ≤ t ^ 2 := by positivity
      have hs : (100 : ℝ) ≤ t ^ 2 := by nlinarith only [ten_le_t]
      have e1 : 4 * t ^ 2 ≤ t ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hs0
      have e2 : t ^ 2 * t ^ 2 ≤ t ^ 2 * t ^ 2 * t ^ 2 := by
        have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ t ^ 2) (mul_nonneg hs0 hs0)
        linarith
      have eval_rename_sum_inr_eq_aeval_map : 2 * (t ^ 2 * t ^ 2 * t ^ 2) ≤ t ^ 2 * (t ^ 2 * t ^ 2 * t ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg hs0 hs0) hs0)
      linarith
    push_cast
    linarith
  have eval_sum_result : (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) ≤ power_product_q0_x_a_d d q₀ x a := by
    rw [one_point_weighted_sum_probabilistic_independence_bounds]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ integral_valued_implies_bounded_denominator (by omega)) h_mem_inf
  have hd_one_one : ((q₀ : ℝ) ^ 2) ^ d ≤ power_product_q0_x_a_d d q₀ x a := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ integral_valued_implies_bounded_denominator (by omega)) q_le_exp_z
  have h12 : (d : ℝ) * (q₀ : ℝ) ^ 2 ≤ power_product_q0_x_a_d d q₀ x a := by
    have hdn : d < 2 ^ d := by first | exact Nat.lt_two_pow_self | exact Nat.nat_lt_two_pow_depth_size_tower_bounds d
    have modular_difference_expression_derivative : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hdn.le
    calc (d : ℝ) * (q₀ : ℝ) ^ 2 ≤ (q₀ : ℝ) ^ d * (q₀ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_trans modular_difference_expression_derivative (pow_le_pow_left₀ (by norm_num) h_valuation_le d)) (by positivity)
      _ = (q₀ : ℝ) ^ (d + 2) := by ring
      _ ≤ (q₀ : ℝ) ^ (10 * d) := pow_le_pow_right₀ integral_valued_implies_bounded_denominator (by omega)
      _ ≤ power_product_q0_x_a_d d q₀ x a := q_le_exp_z
  have h13 : Real.log ((q₀ : ℝ) ^ 2) ≤ power_product_q0_x_a_d d q₀ x a := by
    have h1 := Real.log_le_sub_one_of_pos (pow_pos h_q0_norm_pos 2)
    have h2 : (q₀ : ℝ) ^ 2 ≤ (q₀ : ℝ) ^ (10 * d) := pow_le_pow_right₀ integral_valued_implies_bounded_denominator (by omega)
    linarith
  refine ⟨hE, by linarith, h_is_integral_14, by linarith, by linarith, by linarith, h_uniform_exponent, by linarith, hxq, eval_sum_result, hd_one_one,
    h12, h13, hlast⟩

end spectral_character_approximation.independent_set_frobenius_density
