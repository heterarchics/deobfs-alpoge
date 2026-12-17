module
public import Proofs.bootstrap_iteration
public import Proofs.predicate_height_bounds

@[expose] public section

noncomputable section
namespace spectral_character_approximation.sieve_bootstrap_existence.error_term_asymptotic_bounds

theorem main_inequality_bound_error_term_asymptotic_bounds {x a₄ ρ T B c c' L R : ℝ} (hx : 10000 ≤ x) (hB : 100 * |B| ≤ x) (analytic_approx : 1 ≤ T)
    (hX1 : 1 ≤ x ^ a₄) (hρ : ρ ≤ x ^ a₄) (hc1 : 1 ≤ c) (hc : c ≤ x ^ a₄ * (2 * x)) (b_comp_c_le_one : 1 ≤ c')
    (hc' : c' ≤ x ^ a₄ * x) (l_pos : 0 ≤ L) (hL : L ≤ |B| * x) (hR : x ^ (3 * a₄ + 10) ≤ R) :
    ρ * Real.sqrt c + 1 / T + 100 * Real.sqrt (c' * x ^ 4) * L ≤ R := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have hB0 := abs_nonneg B
  have hsq : ∀ y : ℝ, 1 ≤ y → Real.sqrt y ≤ y := fun y hy =>
    (Real.sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_left hy (by linarith : (0 : ℝ) ≤ y); linarith)).trans
      (Real.sqrt_sq (by linarith)).le
  have h_x_cubed_le : x ^ (3 * a₄ + 10) = (x ^ a₄) ^ 3 * x ^ 10 := by
    rw [Real.rpow_add hxpos, show (3 : ℝ) * a₄ = a₄ * ((3 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_mul_natCast hxpos.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h_x_cubed_le] at hR
  have h_delta_bound_3 : 0 ≤ ρ ∨ ρ < 0 := le_or_gt 0 ρ
  have e1 : ρ * Real.sqrt c ≤ x ^ a₄ * (x ^ a₄ * (2 * x)) := by
    rcases h_delta_bound_3 with h_delta_bound_3 | h_delta_bound_3
    · exact mul_le_mul hρ ((hsq _ hc1).trans hc) (Real.sqrt_nonneg _) (by positivity)
    · have : ρ * Real.sqrt c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h_delta_bound_3.le (Real.sqrt_nonneg _)
      have : 0 ≤ x ^ a₄ * (x ^ a₄ * (2 * x)) := by positivity
      linarith
  have pfaffian_as_determinant_of_submatrix : (1 : ℝ) ≤ c' * x ^ 4 := one_le_mul_of_one_le_of_one_le b_comp_c_le_one (one_le_pow₀ hx1)
  have e2 : Real.sqrt (c' * x ^ 4) ≤ x ^ a₄ * x * x ^ 4 :=
    (hsq _ pfaffian_as_determinant_of_submatrix).trans (mul_le_mul_of_nonneg_right hc' (by positivity))
  have eval_rename_sum_inr_eq_aeval_map : 100 * Real.sqrt (c' * x ^ 4) * L ≤ 100 * (x ^ a₄ * x * x ^ 4) * (|B| * x) :=
    mul_le_mul (by linarith) hL l_pos (by positivity)
  have bounded_rational_projection_from_linear_map : 100 * |B| * (x ^ a₄ * x ^ 6) ≤ x * (x ^ a₄ * x ^ 6) :=
    mul_le_mul_of_nonneg_right hB (by positivity)
  have bounded_height_and_index_main_implication : 1 / T ≤ 1 := (div_le_one valuation_subring_integral).mpr analytic_approx
  have hX2 : (x ^ a₄) ^ 2 ≤ (x ^ a₄) ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
  have h_idempotent_eq : x ^ a₄ ≤ (x ^ a₄) ^ 3 := by simpa using pow_le_pow_right₀ hX1 (by norm_num : 1 ≤ 3)
  have h13 : (1 : ℝ) ≤ (x ^ a₄) ^ 3 := one_le_pow₀ hX1
  have f1 := mul_le_mul_of_nonneg_right hX2 (by positivity : (0 : ℝ) ≤ 2 * x)
  have f2 := mul_le_mul_of_nonneg_right h_idempotent_eq (by positivity : (0 : ℝ) ≤ x ^ 7)
  have swap_first_second_components := mul_le_mul_of_nonneg_right h13 (by positivity : (0 : ℝ) ≤ x)
  have g1 : 3 * x ≤ x ^ 2 := by nlinarith
  have g2 : 2 * x ^ 9 ≤ x ^ 10 := by nlinarith [pow_nonneg hxpos.le 9]
  have eval_sum_result : 3 * x + x ^ 7 ≤ x ^ 10 := by
    linarith [pow_le_pow_right₀ hx1 (show 2 ≤ 9 by norm_num), pow_le_pow_right₀ hx1 (show 7 ≤ 9 by norm_num)]
  have pair_four_eq_and := mul_le_mul_of_nonneg_left eval_sum_result (by positivity : (0 : ℝ) ≤ (x ^ a₄) ^ 3)
  linarith

theorem error_term_inequality_error_term_asymptotic_bounds {x A ε o T Φ F c c' w one_le_I_one : ℝ} (local_chart_independence_structure a : ℕ) (hx : 10000 ≤ x) (analytic_approx : 1 ≤ T)
    (hw : x ^ (local_chart_independence_structure + a + 6) ≤ w) (h_w_mem_t : w ≤ T) (exists_lift_with_decomposition : w ≤ Real.sqrt T) (hε0 : 0 ≤ ε) (epsilon_minus_one_mem : ε ≤ x ^ (-(A + 1)))
    (hA : A ≤ local_chart_independence_structure) (ho : o ≤ w⁻¹) (h_eq_image : one_le_I_one = w⁻¹) (prop_2 : 1 ≤ Φ) (h_nested_eval_mem : Φ ≤ x ^ a * x) (hF : F ≤ Φ)
    (hc' : 0 < c') (hcc : c ≤ 4 * c') :
    o + 2 * (1 / T) + 5 * (1 / T) + (ε * Real.sqrt (c / c') + one_le_I_one + one_le_I_one + F / Real.sqrt T) * Real.sqrt Φ +
      2 * Φ / T ≤ x ^ (-A) * Real.sqrt Φ := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have hw0 : 0 < w := lt_of_lt_of_le (pow_pos hxpos _) hw
  have h_slice_property : 0 ≤ w⁻¹ := by positivity
  have t_positive : 0 < Real.sqrt T := Real.sqrt_pos.mpr valuation_subring_integral
  have h_z_nonneg : 0 < x ^ (-A) := Real.rpow_pos_of_pos hxpos _
  have h_nonneg_product_27 : (x ^ local_chart_independence_structure)⁻¹ ≤ x ^ (-A) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hxpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg hA)
  have h_eps_bound_8 : ε ≤ x ^ (-A) / x := by
    refine epsilon_minus_one_mem.trans (le_of_eq ?_)
    rw [show -(A + 1) = -A - 1 by ring, Real.rpow_sub hxpos, Real.rpow_one]
  have h_ratio_in_oval : c / c' ≤ 4 := by
    rw [div_le_iff₀ hc']
    exact hcc
  have hsr : Real.sqrt (c / c') ≤ 2 := by
    calc _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt h_ratio_in_oval
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hε₁ : ε * Real.sqrt (c / c') + one_le_I_one + one_le_I_one ≤ x ^ (-A) / 4 + 2 * w⁻¹ := by
    have h1 := mul_le_mul h_eps_bound_8 hsr (Real.sqrt_nonneg _) (by positivity)
    have h2 : x ^ (-A) / x * 2 ≤ x ^ (-A) / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hxpos (by norm_num)]
      have := mul_le_mul_of_nonneg_left (show (8 : ℝ) ≤ x by linarith) h_z_nonneg.le
      linarith
    rw [h_eq_image]
    linarith
  have height_bound_witness : 1 / T ≤ w⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hw0 h_w_mem_t
  have h_obtain_5 : F / Real.sqrt T ≤ Φ * w⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hF (inv_anti₀ hw0 exists_lift_with_decomposition) (by positivity) (by linarith)
  have h_entry_le_one : 2 * Φ / T ≤ 2 * Φ * w⁻¹ := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left height_bound_witness (by linarith)
  have v_le_bound_expr : 26 * Φ * x ^ local_chart_independence_structure ≤ w := by
    refine le_trans ?_ hw
    rw [pow_add, pow_add]
    have h_pos_anti : 26 * x ≤ x ^ 6 := by
      have h2 : 26 * x ≤ x ^ 2 := by nlinarith
      linarith [pow_le_pow_right₀ hx1 (show 2 ≤ 6 by norm_num)]
    have h1 : 26 * Φ ≤ x ^ a * x ^ 6 := by
      have := mul_le_mul_of_nonneg_left h_pos_anti (by positivity : (0 : ℝ) ≤ x ^ a)
      linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ x ^ local_chart_independence_structure)
    linarith
  have h_inv_bound_7 : 13 * Φ * w⁻¹ ≤ x ^ (-A) / 2 := by
    have hxA : 0 < x ^ local_chart_independence_structure := by positivity
    have h1 : 13 * Φ * w⁻¹ ≤ (x ^ local_chart_independence_structure)⁻¹ / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hw0]
      have h2 : (x ^ local_chart_independence_structure)⁻¹ / 2 * (26 * Φ * x ^ local_chart_independence_structure) ≤ (x ^ local_chart_independence_structure)⁻¹ / 2 * w :=
        mul_le_mul_of_nonneg_left v_le_bound_expr (by positivity)
      have h3 : (x ^ local_chart_independence_structure)⁻¹ / 2 * (26 * Φ * x ^ local_chart_independence_structure) = 13 * Φ := by
        field_simp
        ring
      linarith
    linarith
  have h_log_height_bound_4 : (1 : ℝ) ≤ Real.sqrt Φ := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt prop_2
  have hsum : ε * Real.sqrt (c / c') + one_le_I_one + one_le_I_one + F / Real.sqrt T ≤ x ^ (-A) / 4 + 2 * w⁻¹ + Φ * w⁻¹ := by
    linarith
  have g1 := mul_le_mul_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ Real.sqrt Φ)
  have g2 : o + 2 * (1 / T) + 5 * (1 / T) ≤ 8 * w⁻¹ * Real.sqrt Φ := by
    have := le_mul_of_one_le_right h_slice_property h_log_height_bound_4
    linarith
  have eta2_over_eta3_cubed : 2 * Φ * w⁻¹ ≤ 2 * Φ * w⁻¹ * Real.sqrt Φ := le_mul_of_one_le_right (by positivity) h_log_height_bound_4
  have analytic_zeta_polynomial_dependence_result : (x ^ (-A) / 4 + 13 * Φ * w⁻¹) * Real.sqrt Φ ≤ x ^ (-A) * Real.sqrt Φ :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have integer_null_vector_existence_result := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right prop_2 h_slice_property) (Real.sqrt_nonneg Φ)
  linarith

theorem asymptotic_bound_from_growth {H T : ℝ} {ω : additive_combinatorics_sieve.prime_weight_structure} (hT : 10 ^ 12 ≤ T) (hH : T ^ 3 ≤ H) (hΛ : (H * T) ^ 280 ≤ ω.Λ) :
    spectral_character_approximation.matrix_word_data.parameter_constraints_predicate_height_bounds ((H * T) ^ 2) T (1 / T) := by
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have one_le_h : 1 ≤ H := le_trans (one_le_pow₀ analytic_approx) hH
  have h_t_le_h_t : T ≤ H * T := le_mul_of_one_le_left valuation_subring_integral.le one_le_h
  have height_times_period : 1 ≤ H * T := analytic_approx.trans h_t_le_h_t
  have ht_sq_bound : H * T ≤ (H * T) ^ 2 := by
    have := mul_le_mul_of_nonneg_left height_times_period (by linarith : (0 : ℝ) ≤ H * T)
    linarith
  refine ⟨le_trans (by norm_num) (hT.trans (h_t_le_h_t.trans ht_sq_bound)), le_trans (by norm_num) hT, h_t_le_h_t.trans ht_sq_bound, ?_,
    le_rfl, (div_le_one valuation_subring_integral).mpr analytic_approx, ⟨ω, ?_⟩⟩
  · calc T ^ 8 = (T ^ 3) ^ 2 * T ^ 2 := by ring
      _ ≤ H ^ 2 * T ^ 2 := by gcongr
      _ = (H * T) ^ 2 := by ring
  · calc ((H * T) ^ 2) ^ 140 = (H * T) ^ 280 := by ring
      _ ≤ ω.Λ := hΛ

theorem power_inequality_inversion {x T : ℝ} (hx1 : 1 ≤ x) (valuation_subring_integral : 0 < T) (k n : ℕ) (hn : n ≠ 0) (h : x ^ (k * n) ≤ T) :
    x ^ k ≤ T ^ ((n : ℝ)⁻¹) := by
  have h1 : (x ^ k) ^ n ≤ (T ^ ((n : ℝ)⁻¹)) ^ n := by
    rw [← pow_mul, Real.rpow_inv_natCast_pow valuation_subring_integral.le hn]
    exact h
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) hn).mp h1

theorem tenth_root_dominates_three {T : ℝ} (valuation_subring_integral : 0 < T) (hu : 4 ≤ T ^ (1 / 1000 : ℝ)) : 3 * T ^ (1 / 1000 : ℝ) ≤ T := by
  have h_pow_cancel : (T ^ (1 / 1000 : ℝ)) ^ 1000 = T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have h2 : (T ^ (1 / 1000 : ℝ)) ^ 2 ≤ (T ^ (1 / 1000 : ℝ)) ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
  rw [h_pow_cancel] at h2
  have := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ T ^ (1 / 1000 : ℝ) by linarith)
    (by linarith : (0 : ℝ) ≤ T ^ (1 / 1000 : ℝ))
  nlinarith

theorem error_term_inequality_T_substitution {x A ε o T Φ F c c' one_le_I_one : ℝ} (local_chart_independence_structure a : ℕ) (hx : 10000 ≤ x) (analytic_approx : 1 ≤ T)
    (hw : x ^ (local_chart_independence_structure + a + 6) ≤ T ^ (1 / 243 : ℝ)) (hε0 : 0 ≤ ε) (epsilon_minus_one_mem : ε ≤ x ^ (-(A + 1))) (hA : A ≤ local_chart_independence_structure)
    (ho : o ≤ T ^ (-(1 / 2 : ℝ))) (h_eq_image : one_le_I_one = T ^ (-((1 / 3 : ℝ) ^ 5))) (prop_2 : 1 ≤ Φ) (h_nested_eval_mem : Φ ≤ x ^ a * x)
    (hF : F ≤ Φ) (hc' : 0 < c') (hcc : c ≤ 4 * c') :
    o + 2 * (1 / T) + 5 * (1 / T) + (ε * Real.sqrt (c / c') + one_le_I_one + one_le_I_one + F / Real.sqrt T) * Real.sqrt Φ +
      2 * Φ / T ≤ x ^ (-A) * Real.sqrt Φ := by
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have hw0 : 0 < T ^ (1 / 243 : ℝ) := by positivity
  have h_w_mem_t : T ^ (1 / 243 : ℝ) ≤ T := by
    calc T ^ (1 / 243 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = T := Real.rpow_one _
  have exists_lift_with_decomposition : T ^ (1 / 243 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_nonneg_defect : one_le_I_one = (T ^ (1 / 243 : ℝ))⁻¹ := by
    rw [h_eq_image, show ((1 / 3 : ℝ) ^ 5) = 1 / 243 by norm_num, Real.rpow_neg valuation_subring_integral.le]
  have ho' : o ≤ (T ^ (1 / 243 : ℝ))⁻¹ := by
    refine ho.trans ?_
    rw [Real.rpow_neg valuation_subring_integral.le]
    exact inv_anti₀ hw0 exists_lift_with_decomposition
  refine error_term_inequality_error_term_asymptotic_bounds local_chart_independence_structure a hx analytic_approx hw h_w_mem_t ?_ hε0 epsilon_minus_one_mem hA ho' h_nonneg_defect prop_2 h_nested_eval_mem hF hc' hcc
  rw [Real.sqrt_eq_rpow]
  exact exists_lift_with_decomposition

end spectral_character_approximation.sieve_bootstrap_existence.error_term_asymptotic_bounds
