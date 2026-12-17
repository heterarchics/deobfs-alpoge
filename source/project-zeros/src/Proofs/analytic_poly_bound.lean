module

public import Proofs.spectral_frame_parameters

@[expose] public section

noncomputable section

namespace spectral_character_approximation.crt_frame_approximation.cost_bounds.analytic_inequality

set_option maxHeartbeats 800000 in
theorem mixed_bound_B_plus {C T S M β n z t L D W ε frame_param epsilon_param_4 o R Rx : ℝ} (hC : 0 < C) (hCS : C ≤ S) (hz : 10 ^ 6 ≤ z)
    (h_witness_3 : z ≤ S) (hST : S ^ 40 ≤ T) (h_bound_122 : T ^ 4 ≤ β) (hM1 : 1 ≤ M) (hn1 : 1 ≤ n) (hnz : n ≤ z)
    (height_of_finite_family_nonneg : 0 ≤ t) (ht : t ≤ 2 * n * β) (l_pos : 0 ≤ L) (hL : L ≤ 2 * z) (hW : 0 ≤ W) (hε0 : 0 ≤ ε) (epsilon_minus_one_mem : ε ≤ 1)
    (h_o_nonneg : 0 ≤ o) (ho : o ≤ (S ^ 10)⁻¹)
    (h_inner_bound_6 : frame_param ≤ 100 * M / Real.sqrt T + ε * Real.sqrt M * Real.sqrt (3 * z * M))
    (h_pos_10 : 0 ≤ epsilon_param_4) (h_strict_witness : epsilon_param_4 ≤ Real.sqrt (M * (z + 1)) + ε * Real.sqrt M)
    (hR1 : 1 ≤ R) (h_config_exists : 0 ≤ Rx) (cyclic_cond : 2 * (R + Rx + 4) ≤ 4 * T ^ 2) :
    D - (W - L * (2 * M * β / z ^ 2 + M * β / S ^ 2 + ε * Real.sqrt M * t * Real.sqrt (3 * z * M))) +
        t * L * (frame_param + epsilon_param_4 ^ 2 / (2 * S ^ 10)) + C * t * L * (o + 1 / T) * Real.sqrt (3 * z * M) +
        S ^ 10 * (2000 * (Real.sqrt (3 * z * M) + 1)) +
        2000 * (R + Rx + 4) * Real.log (32 * (R + Rx + 4) * T) ≤
      D - W + M * β * (20 * ε * n * z ^ 2 + 9 / z) := by
  have norm_nonneg_z : 0 < z := by linarith
  have hz' : z ≠ 0 := norm_nonneg_z.ne'
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hS' : S ≠ 0 := hS0.ne'
  have h_s_ge_ten : 0 < S ^ 10 := pow_pos hS0 10
  have h_s_pow_le_lam : 1 ≤ S ^ 40 := one_le_pow₀ hS1
  have analytic_approx : 1 ≤ T := le_trans h_s_pow_le_lam hST
  have valuation_subring_integral : 0 < T := by linarith
  have cumulative_implication : 1 ≤ T ^ 4 := one_le_pow₀ analytic_approx
  have beta_ne_zero : 0 < β := by linarith
  have omega1_relation : 0 < M := by linarith
  have quadratic_form_real_part_nonnegativity : 0 < n := by linarith
  have hB0 : 0 < M * β := mul_pos omega1_relation beta_ne_zero
  have hu0 : 0 ≤ M * β / z := div_nonneg hB0.le norm_nonneg_z.le
  have h_house_sum_bound : 0 ≤ ε * n * z ^ 2 * (M * β) := by
    have := mul_nonneg (mul_nonneg hε0 quadratic_form_real_part_nonnegativity.le) (sq_nonneg z)
    exact mul_nonneg this hB0.le
  have h_nonneg_product_26 : 0 ≤ t * L := mul_nonneg height_of_finite_family_nonneg l_pos
  have h4 : 0 ≤ 4 * n * β * z := by
    have := mul_nonneg (mul_nonneg quadratic_form_real_part_nonnegativity.le beta_ne_zero.le) norm_nonneg_z.le
    linarith
  have h_intro_16 : t * L ≤ 4 * n * β * z := by
    have := mul_le_mul ht hL l_pos (by linarith)
    linarith
  have h_sq_le_sq : z ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ norm_nonneg_z.le h_witness_3 2
  have h_sqrt_le_z : Real.sqrt (3 * z) ≤ z := by
    calc Real.sqrt (3 * z) ≤ Real.sqrt (z ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = z := Real.sqrt_sq norm_nonneg_z.le
  have sqrt_nonneg_5 : 0 ≤ Real.sqrt (3 * z) := Real.sqrt_nonneg _
  have b_mem_m : Real.sqrt M ≤ M := by
    calc Real.sqrt M ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = M := Real.sqrt_sq omega1_relation.le
  have hsplit : Real.sqrt (3 * z * M) = Real.sqrt (3 * z) * Real.sqrt M := by
    rw [Real.sqrt_mul (by linarith)]
  have hQ : Real.sqrt M * Real.sqrt (3 * z * M) = M * Real.sqrt (3 * z) := by
    rw [hsplit, mul_comm (Real.sqrt (3 * z)), ← mul_assoc, Real.mul_self_sqrt omega1_relation.le]
  have h_log_height_nonneg_2 : 0 ≤ Real.sqrt (3 * z * M) := Real.sqrt_nonneg _
  have sqrt_bound_7 : Real.sqrt (3 * z * M) ≤ z * M := by
    rw [hsplit]
    exact mul_le_mul h_sqrt_le_z b_mem_m (Real.sqrt_nonneg _) norm_nonneg_z.le
  have H1 : L * (2 * M * β / z ^ 2) ≤ 4 * (M * β / z) := by
    calc L * (2 * M * β / z ^ 2) ≤ 2 * z * (2 * M * β / z ^ 2) :=
          mul_le_mul_of_nonneg_right hL (div_nonneg (by linarith) (sq_nonneg z))
      _ = 4 * (M * β / z) := by field_simp <;> ring
  have H2 : L * (M * β / S ^ 2) ≤ 2 * (M * β / z) := by
    calc L * (M * β / S ^ 2) ≤ 2 * z * (M * β / S ^ 2) :=
          mul_le_mul_of_nonneg_right hL (div_nonneg hB0.le (sq_nonneg S))
      _ = 2 * (M * β / z) * (z ^ 2 / S ^ 2) := by field_simp <;> ring
      _ ≤ 2 * (M * β / z) * 1 :=
          mul_le_mul_of_nonneg_left (div_le_one_of_le₀ h_sq_le_sq (sq_nonneg S)) (by linarith)
      _ = 2 * (M * β / z) := mul_one _
  have ideal_generation_bounds : L * (ε * Real.sqrt M * t * Real.sqrt (3 * z * M)) ≤ 4 * ε * n * z ^ 2 * (M * β) := by
    have ceiling_quotient_formula : ε * (M * Real.sqrt (3 * z)) ≤ ε * (M * z) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_sqrt_le_z omega1_relation.le) hε0
    have degree_formula_local_embedding_approximation := mul_le_mul h_intro_16 ceiling_quotient_formula (mul_nonneg hε0 (mul_nonneg omega1_relation.le sqrt_nonneg_5)) h4
    have e : L * (ε * Real.sqrt M * t * Real.sqrt (3 * z * M)) = t * L * (ε * (Real.sqrt M * Real.sqrt (3 * z * M))) := by ring
    rw [e, hQ]
    linarith
  have bounded_degree_and_evaluation_matrix : t * L * frame_param ≤ t * L * (100 * M / Real.sqrt T) + t * L * (ε * Real.sqrt M * Real.sqrt (3 * z * M)) := by
    have := mul_le_mul_of_nonneg_left h_inner_bound_6 h_nonneg_product_26
    linarith
  have h_mul_le_26 : S ^ 20 ≤ Real.sqrt T := by
    calc S ^ 20 = Real.sqrt ((S ^ 20) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt T := Real.sqrt_le_sqrt (by
          calc (S ^ 20) ^ 2 = S ^ 40 := by ring
            _ ≤ T := hST)
  have h_z_support : z ^ 4 ≤ S ^ 20 := by
    have h1 : z ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ norm_nonneg_z.le h_witness_3 4
    have h2 : S ^ 4 ≤ S ^ 20 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have h_nz_sq_le_z_cube : n * z ^ 2 ≤ z ^ 3 := by
    have := mul_le_mul_of_nonneg_right hnz (sq_nonneg z)
    linarith
  have cubic_le_quartic_2 : 800 * z ^ 3 ≤ z ^ 4 := by
    have := mul_le_mul_of_nonneg_right (show (800 : ℝ) ≤ z by linarith) (pow_nonneg norm_nonneg_z.le 3)
    linarith
  have t_positive : 0 < Real.sqrt T := Real.sqrt_pos.2 valuation_subring_integral
  have tl_bound : t * L * (100 * M / Real.sqrt T) ≤ 1 / 2 * (M * β / z) := by
    calc t * L * (100 * M / Real.sqrt T) ≤ 4 * n * β * z * (100 * M / Real.sqrt T) :=
          mul_le_mul_of_nonneg_right h_intro_16 (div_nonneg (by linarith) t_positive.le)
      _ = M * β / z * (400 * n * z ^ 2 / Real.sqrt T) := by field_simp <;> ring
      _ ≤ M * β / z * (1 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hu0
          rw [div_le_iff₀ t_positive]
          linarith
      _ = 1 / 2 * (M * β / z) := by ring
  have hw : Real.sqrt (z + 1) ≤ z := by
    calc Real.sqrt (z + 1) ≤ Real.sqrt (z ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = z := Real.sqrt_sq norm_nonneg_z.le
  have hw0 : 0 ≤ Real.sqrt (z + 1) := Real.sqrt_nonneg _
  have exists_lift_with_decomposition : Real.sqrt (z + 1) ^ 2 = z + 1 := Real.sq_sqrt (by linarith)
  have h_r_bound_le_qy : epsilon_param_4 ≤ Real.sqrt M * (Real.sqrt (z + 1) + 1) := by
    rw [Real.sqrt_mul omega1_relation.le] at h_strict_witness
    have := mul_le_of_le_one_left (Real.sqrt_nonneg M) epsilon_minus_one_mem
    linarith
  have h_bound_plus_kappa : epsilon_param_4 ^ 2 ≤ 4 * z * M := by
    have h1 := pow_le_pow_left₀ h_pos_10 h_r_bound_le_qy 2
    rw [mul_pow, Real.sq_sqrt omega1_relation.le] at h1
    have h2 : (Real.sqrt (z + 1) + 1) ^ 2 ≤ 4 * z := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 omega1_relation.le
    linarith
  have h_degree_bound_23 : 16 * n * z ^ 3 ≤ S ^ 9 := by
    have h1 := mul_le_mul_of_nonneg_right hnz (pow_nonneg norm_nonneg_z.le 3)
    have h2 := mul_le_mul_of_nonneg_right (show (16 : ℝ) ≤ z by linarith) (pow_nonneg norm_nonneg_z.le 4)
    have h3 : z ^ 5 ≤ S ^ 5 := pow_le_pow_left₀ norm_nonneg_z.le h_witness_3 5
    have h4 : S ^ 5 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have h_pow_le_pow_20 : S ^ 9 ≤ S ^ 10 := pow_le_pow_right₀ hS1 (by norm_num)
  have minimal_prime_bounds : t * L * (epsilon_param_4 ^ 2 / (2 * S ^ 10)) ≤ 1 / 2 * (M * β / z) := by
    calc t * L * (epsilon_param_4 ^ 2 / (2 * S ^ 10)) ≤ 4 * n * β * z * (4 * z * M / (2 * S ^ 10)) :=
          mul_le_mul h_intro_16 (div_le_div_of_nonneg_right h_bound_plus_kappa (by positivity))
            (div_nonneg (sq_nonneg epsilon_param_4) (by positivity)) h4
      _ = M * β / z * (8 * n * z ^ 3 / S ^ 10) := by field_simp <;> ring
      _ ≤ M * β / z * (1 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hu0
          rw [div_le_iff₀ h_s_ge_ten]
          linarith
      _ = 1 / 2 * (M * β / z) := by ring
  have h_bound_127 : o + 1 / T ≤ 2 / S ^ 10 := by
    have h1 : S ^ 10 ≤ T := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) hST
    have h2 : 1 / T ≤ 1 / S ^ 10 := one_div_le_one_div_of_le h_s_ge_ten h1
    rw [inv_eq_one_div] at ho
    calc o + 1 / T ≤ 1 / S ^ 10 + 1 / S ^ 10 := add_le_add ho h2
      _ = 2 / S ^ 10 := by ring
  have nonneg_sum : 0 ≤ o + 1 / T := by positivity
  have height_bounds_and_monotonicity : C * t * L * (o + 1 / T) * Real.sqrt (3 * z * M) ≤ 1 / 2 * (M * β / z) := by
    have a1 : C * (t * L) ≤ S * (4 * n * β * z) := mul_le_mul hCS h_intro_16 h_nonneg_product_26 hS0.le
    have a2 := mul_le_mul a1 h_bound_127 nonneg_sum (mul_nonneg hS0.le h4)
    have a3 := mul_le_mul a2 sqrt_bound_7 h_log_height_nonneg_2 (mul_nonneg (mul_nonneg hS0.le h4) (by positivity))
    have e : S * (4 * n * β * z) * (2 / S ^ 10) * (z * M) = M * β / z * (8 * n * z ^ 3 / S ^ 9) := by
      field_simp <;> ring
    have a_le_t_minus_invR_times_J_with_Q : M * β / z * (8 * n * z ^ 3 / S ^ 9) ≤ M * β / z * (1 / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hu0
      rw [div_le_iff₀ (pow_pos hS0 9)]
      linarith
    have e2 : C * t * L * (o + 1 / T) * Real.sqrt (3 * z * M) = C * (t * L) * (o + 1 / T) * Real.sqrt (3 * z * M) := by ring
    rw [e2]
    linarith
  have analytic_section_result : 8000 * z ^ 2 * S ^ 10 ≤ β := by
    have h1 := mul_le_mul_of_nonneg_right (show (8000 : ℝ) ≤ z by linarith) (sq_nonneg z)
    have h2 : z ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ norm_nonneg_z.le h_witness_3 3
    have h3 : S ^ 13 ≤ S ^ 160 := pow_le_pow_right₀ hS1 (by norm_num)
    have h4 : S ^ 160 ≤ T ^ 4 := by
      have := pow_le_pow_left₀ (by positivity) hST 4
      calc S ^ 160 = (S ^ 40) ^ 4 := by ring
        _ ≤ T ^ 4 := this
    have h5 := mul_le_mul_of_nonneg_right (show 8000 * z ^ 2 ≤ S ^ 3 by linarith) (pow_nonneg hS0.le 10)
    have e : S ^ 3 * S ^ 10 = S ^ 13 := by ring
    linarith
  have valuation_uniqueness_discriminant_bound : S ^ 10 * (2000 * (Real.sqrt (3 * z * M) + 1)) ≤ 1 / 2 * (M * β / z) := by
    have h1 : Real.sqrt (3 * z * M) + 1 ≤ 2 * z * M := by
      have : 1 ≤ z * M := one_le_mul_of_one_le_of_one_le (by linarith) hM1
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2000 * S ^ 10 by positivity)
    have h3 : 1 / 2 * (M * β / z) = M * β / (2 * z) := by field_simp
    rw [h3, le_div_iff₀ (by linarith)]
    have h4 := mul_le_mul_of_nonneg_left analytic_section_result omega1_relation.le
    have h5 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 2 * z by linarith)
    linarith
  have h_log_height_nonneg_4 : 0 < R + Rx + 4 := by linarith
  have h_norm_le_t : R + Rx + 4 ≤ 2 * T ^ 2 := by linarith
  have t_lower_bound_5 : 64 ≤ T := by
    have h1 : z ^ 2 ≤ S ^ 40 := le_trans h_sq_le_sq (pow_le_pow_right₀ hS1 (by norm_num))
    have := mul_le_mul hz hz (by norm_num) norm_nonneg_z.le
    linarith
  have nonvanishing_log_representation : Real.log (32 * (R + Rx + 4) * T) ≤ 4 * T := by
    have h1 : 32 * (R + Rx + 4) * T ≤ T ^ 4 := by
      have := mul_le_mul_of_nonneg_right h_norm_le_t valuation_subring_integral.le
      have h2 := mul_le_mul_of_nonneg_right t_lower_bound_5 (pow_nonneg valuation_subring_integral.le 3)
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_le_sub_one_of_pos valuation_subring_integral
    push_cast at h2
    linarith
  have h_log_nonneg_59 : 0 ≤ Real.log (32 * (R + Rx + 4) * T) :=
    Real.log_nonneg (by
      have := mul_le_mul (show (1 : ℝ) ≤ 32 * (R + Rx + 4) by linarith) analytic_approx zero_le_one (by linarith)
      linarith)
  have galois_module_rank_bound : 2000 * (R + Rx + 4) * Real.log (32 * (R + Rx + 4) * T) ≤ 1 / 2 * (M * β / z) := by
    have h1 := mul_le_mul h_norm_le_t nonvanishing_log_representation h_log_nonneg_59 (by positivity)
    have hypothesis_z : 32000 * z ≤ T := by
      have h2 : z ^ 2 ≤ S ^ 40 := le_trans h_sq_le_sq (pow_le_pow_right₀ hS1 (by norm_num))
      have := mul_le_mul_of_nonneg_right (show (32000 : ℝ) ≤ z by linarith) norm_nonneg_z.le
      linarith
    have h3 : 1 / 2 * (M * β / z) = M * β / (2 * z) := by field_simp
    rw [h3, le_div_iff₀ (by linarith)]
    have h4 := mul_le_mul_of_nonneg_right hypothesis_z (pow_nonneg valuation_subring_integral.le 3)
    have h5 := le_mul_of_one_le_left beta_ne_zero.le hM1
    have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ z by linarith)
    linarith
  have bilinear_vanishing_main_implication : M * β * (20 * ε * n * z ^ 2 + 9 / z) = 20 * (ε * n * z ^ 2 * (M * β)) + 9 * (M * β / z) := by
    field_simp
  linarith

end spectral_character_approximation.crt_frame_approximation.cost_bounds.analytic_inequality

end
