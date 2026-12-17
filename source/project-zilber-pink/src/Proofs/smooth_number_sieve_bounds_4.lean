import Proofs.valuation_approximation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.main_construction_data_additive_combinatorics_sieve

theorem is_smooth_number_sieve_bounds : sieve_error_bounds := by
  intro A d n S b C J t hN hB
  have h_j_ge_twenty := hB.U36_one_plus_U_bound
  have j_squared_eq_neg_one : (0:ℝ) ≤ J := by linarith
  have hJ1 : (1:ℝ) ≤ J := by linarith
  have h_pos_2 : (0:ℝ) < J := by linarith
  obtain ⟨_, alternative_bound_from_bundle_holds, _⟩ := hB.t_lower_bound
  have quadratic_form_real_part_nonnegativity : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have t_lower_bound_4 : (20:ℝ) ≤ t := by linarith
  have main_hypothesis_bundle_instance : (1:ℝ) ≤ t := by linarith
  have height_of_finite_family_nonneg : (0:ℝ) < t := by linarith
  have h_t_pow_le_j : t ^ 500 ≤ J := by
    have hb := hB.b_lower_bound
    calc t ^ 500 ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ main_hypothesis_bundle_instance (by omega)
      _ ≤ J := hB.growth_bound_ineq
  set w : ℝ := J ^ (1/24 : ℝ) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos h_pos_2 _
  have hw1 : 1 ≤ w := Real.one_le_rpow hJ1 (by norm_num)
  have h_pos_weight : w ^ 24 = J := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul j_squared_eq_neg_one]; norm_num
  have h_j_pow_eq_w_pow : J ^ (1/4 : ℝ) = w ^ 6 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul j_squared_eq_neg_one]; norm_num
  have j_pow_eq_inv : J ^ (-7/8 : ℝ) = (w ^ 21)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul j_squared_eq_neg_one, ← Real.rpow_neg j_squared_eq_neg_one]; norm_num
  have j_inv_cubed_eq : J ^ (-1/3 : ℝ) = (w ^ 8)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul j_squared_eq_neg_one, ← Real.rpow_neg j_squared_eq_neg_one]; norm_num
  have quadratic_fourier_bound : (S.cubic_rational_function_identity : ℝ) ≤ w ^ 6 := by
    rw [hN.cubic_rational_function_identity, ← h_j_pow_eq_w_pow]; exact Nat.floor_le (Real.rpow_nonneg j_squared_eq_neg_one _)
  have height_of_pair_u_one : t ^ 2 ≤ J := le_trans (pow_le_pow_right₀ main_hypothesis_bundle_instance (by norm_num)) h_t_pow_le_j
  have h_sieve_inequality : S.sieve_constant ≤ 5 * J ^ 5 := by
    have valuation_compat : (S.cubic_rational_function_identity : ℝ) ^ 2 ≤ J := by
      calc (S.cubic_rational_function_identity : ℝ) ^ 2 ≤ (w ^ 6) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) quadratic_fourier_bound 2
        _ = w ^ 12 := by ring
        _ ≤ w ^ 24 := pow_le_pow_right₀ hw1 (by norm_num)
        _ = J := h_pos_weight
    have hX : S.c₀ * (S.cubic_rational_function_identity : ℝ) ^ 2 ≤ J ^ 2 := by
      calc S.c₀ * (S.cubic_rational_function_identity : ℝ) ^ 2 ≤ t ^ 2 * (S.cubic_rational_function_identity : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hN.c₀ (by positivity)
        _ ≤ J * J := mul_le_mul height_of_pair_u_one valuation_compat (by positivity) j_squared_eq_neg_one
        _ = J ^ 2 := by ring
    have h4 : 4 * J ^ 2 ≤ J ^ 3 := by nlinarith [sq_nonneg J]
    have j_nonzero : J ≠ 0 := h_pos_2.ne'
    show 4 * (S.data_structure_height_bounds_and_theta_series_approximation + S.c₀ * (S.cubic_rational_function_identity : ℝ) ^ 2) / S.η ≤ 5 * J ^ 5
    rw [hN.data_structure_height_bounds_and_theta_series_approximation, hN.η, div_le_iff₀ (by positivity)]
    have e : 5 * J ^ 5 * J⁻¹ ^ 2 = 5 * J ^ 3 := by field_simp <;> ring
    rw [e]
    linarith
  have pred_trace : S.transpose_2 ≤ 3 * J ^ (-7/8 : ℝ) := by
    rw [j_pow_eq_inv]
    show Real.sqrt (8 * S.cubic_rational_function_identity * S.η) ≤ _
    rw [hN.η, ← h_pos_weight]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have w_ne_zero : w ≠ 0 := hw0.ne'
    calc 8 * (S.cubic_rational_function_identity : ℝ) * ((w ^ 24)⁻¹) ^ 2 ≤ 8 * w ^ 6 * ((w ^ 24)⁻¹) ^ 2 := by gcongr
      _ = 8 / w ^ 42 := by field_simp <;> ring
      _ ≤ 9 / w ^ 42 := by gcongr; norm_num
      _ = (3 * (w ^ 21)⁻¹) ^ 2 := by field_simp <;> ring
  refine ⟨h_sieve_inequality, pred_trace, ?_⟩
  intro p hp0 hp
  rw [j_inv_cubed_eq] at hp
  have hwt : 32 * t ^ 14 ≤ w ^ 8 := by
    have galois_descent_main_group_action_analytic_chart_data : (20:ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) t_lower_bound_4 4
    have h3 : (32 * t ^ 14) ^ 3 ≤ (w ^ 8) ^ 3 := by
      calc (32 * t ^ 14) ^ 3 = 32768 * t ^ 42 := by ring
        _ ≤ t ^ 4 * t ^ 42 := by gcongr; norm_num at galois_descent_main_group_action_analytic_chart_data; linarith
        _ = t ^ 46 := by ring
        _ ≤ t ^ 500 := pow_le_pow_right₀ main_hypothesis_bundle_instance (by norm_num)
        _ ≤ J := h_t_pow_le_j
        _ = w ^ 24 := h_pos_weight.symm
        _ = (w ^ 8) ^ 3 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
  have pow_eight_pos : 0 < w ^ 8 := by positivity
  have h_one_le_pow_21 : (1:ℝ) ≤ t ^ 14 := one_le_pow₀ main_hypothesis_bundle_instance
  have h_pow_eight_bound : (4:ℝ) ≤ w ^ 8 := by linarith
  set q : ℝ := 2 * (w ^ 8)⁻¹ with hq
  have pos_power_term : 0 < q := by positivity
  have q_le_half : q ≤ 2⁻¹ := by
    calc q = 2 * (w ^ 8)⁻¹ := hq
      _ ≤ 2 * (4:ℝ)⁻¹ := by gcongr
      _ = 2⁻¹ := by norm_num
  have integral_valued_implies_bounded_denominator : 1 - q > 0 := by linarith
  have hHp : Real.binEntropy p ≤ Real.binEntropy q :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, le_trans hp q_le_half⟩ ⟨pos_power_term.le, q_le_half⟩ hp
  have h_bounded_scaling_eq : Real.binEntropy q ≤ q * t + q := by
    unfold Real.binEntropy
    have hA : Real.log q⁻¹ ≤ t := by
      have h_q_inv_le_j : q⁻¹ ≤ J := by
        rw [hq, mul_inv, inv_inv, ← h_pos_weight]
        have : w ^ 8 ≤ w ^ 24 := pow_le_pow_right₀ hw1 (by norm_num)
        linarith
      calc Real.log q⁻¹ ≤ Real.log J := Real.log_le_log (inv_pos.mpr pos_power_term) h_q_inv_le_j
        _ ≤ t := hB.log_bound_by_c
    have hB' : (1 - q) * Real.log (1 - q)⁻¹ ≤ q := by
      have h1 := Real.one_sub_inv_le_log_of_pos integral_valued_implies_bounded_denominator
      have h2 : (1 - q) * (1 - (1 - q)⁻¹) ≤ (1 - q) * Real.log (1 - q) :=
        mul_le_mul_of_nonneg_left h1 integral_valued_implies_bounded_denominator.le
      have h3 : (1 - q) * (1 - (1 - q)⁻¹) = -q := by
        rw [mul_sub, mul_inv_cancel₀ integral_valued_implies_bounded_denominator.ne']; ring
      rw [Real.log_inv]
      linarith
    have hA' : q * Real.log q⁻¹ ≤ q * t := mul_le_mul_of_nonneg_left hA pos_power_term.le
    linarith
  have hX : Real.binEntropy p + p * (n * S.linear_poly_t) ≤ 2 * t ^ 2 * (w ^ 8)⁻¹ := by
    rw [hN.linear_poly_t]
    have hpn : p * (n * (11 * t)) ≤ q * (n * (11 * t)) := mul_le_mul_of_nonneg_right hp (by positivity)
    have h_norm_sq_nonneg : t * (11 * (n : ℝ) + 20) ≤ t * t := mul_le_mul_of_nonneg_left alternative_bound_from_bundle_holds height_of_finite_family_nonneg.le
    have v_le_bound_expr : t + 1 + n * (11 * t) ≤ t ^ 2 := by nlinarith
    have hk : q * (t + 1 + n * (11 * t)) ≤ q * t ^ 2 := mul_le_mul_of_nonneg_left v_le_bound_expr pos_power_term.le
    have norm_inv_two_rat_le_one : 2 * t ^ 2 * (w ^ 8)⁻¹ = q * t ^ 2 := by rw [hq]; ring
    rw [norm_inv_two_rat_le_one]
    nlinarith
  have hsq : Real.sqrt (Real.binEntropy p + p * (n * S.linear_poly_t)) ≤ 1 / (4 * t ^ 6) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have e1 : 2 * t ^ 2 * (w ^ 8)⁻¹ = (2 * t ^ 2) / w ^ 8 := by ring
    have e2 : (1 / (4 * t ^ 6)) ^ 2 = 1 / (16 * t ^ 12) := by ring
    calc _ ≤ 2 * t ^ 2 * (w ^ 8)⁻¹ := hX
      _ ≤ (1 / (4 * t ^ 6)) ^ 2 := by
        rw [e1, e2, div_le_div_iff₀ pow_eight_pos (by positivity)]
        calc 2 * t ^ 2 * (16 * t ^ 12) = 32 * t ^ 14 := by ring
          _ ≤ w ^ 8 := hwt
          _ = 1 * w ^ 8 := by ring
  show 4 * (S.lam : ℝ) * Real.sqrt (Real.binEntropy p + p * (n * S.linear_poly_t)) ≤ S.lam / t ^ 6
  have is_homogeneous_2 : (0:ℝ) ≤ S.lam := S.lam.2
  calc 4 * (S.lam : ℝ) * Real.sqrt (Real.binEntropy p + p * (n * S.linear_poly_t))
      ≤ 4 * S.lam * (1 / (4 * t ^ 6)) := by gcongr
    _ = S.lam / t ^ 6 := by ring

end bounded_height_framework.E.main_construction_data_additive_combinatorics_sieve
