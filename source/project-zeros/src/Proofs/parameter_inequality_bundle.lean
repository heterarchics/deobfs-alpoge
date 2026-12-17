module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension.parameter_inequality_bundle_2

theorem parameter_inequality_bundle {N r r' H ε e κ : ℝ} {K : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (hr' : 1 ≤ r')
    (hH : 0 ≤ H) (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1) (he : 0 < e) (h_norm_le_eps : e ≤ (ε / (40 * N * r * r')) ^ 4)
    (hκ : 0 ≤ κ)
    (hK1 : 152 * (N * (H + 1) * r * r' / e) ^ (152 : ℝ) * ((K + 1) * κ ^ (1 / 4 : ℝ)) ≤ 1)
    (hK2 : 152 * (N * (H + 1) * r * r' / e) ^ (152 : ℝ) ≤ K) :
    e + 2 * κ ≤ 1 ∧
    2 * N * r * r' + ε / 2 + 2 * κ * N * (8 * N * r * r' / e) ≤ 8 * N * r * r' / e * e ∧
    2 * N * (κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ))) + 2 * κ * N * (8 * N * r * r' / e) ≤
      ε / 2 ∧
    8 * N * r * r' / e * (N * H) + N * (H + r * r) + N * (r * r) < K * (ε / 2) := by
  have valuation_bound_submodule_2 : 0 ≤ N := by linarith
  have hr0 : 0 ≤ r := by linarith
  have h_ne_zero_4 : 0 ≤ r' := by linarith
  have term_cyqaoq : N ≤ N * r := le_mul_of_one_le_right valuation_bound_submodule_2 hr
  have h_mul_le_right : N * r ≤ N * r * r' := le_mul_of_one_le_right (by linarith) hr'
  have r_leq_n_mul_r : r ≤ N * r := le_mul_of_one_le_left hr0 hN
  have hM1 : 1 ≤ N * r * r' := by linarith
  have hG : N * r * r' ≤ N * (H + 1) * r * r' := by
    rw [show N * (H + 1) * r * r' = N * r * r' * (H + 1) by ring]
    exact le_mul_of_one_le_right (by linarith) (by linarith)
  have nat_le_mul_height : N * (H + 1) ≤ N * (H + 1) * r * r' := by
    rw [show N * (H + 1) * r * r' = N * (H + 1) * (r * r') by ring]
    exact le_mul_of_one_le_right (mul_nonneg valuation_bound_submodule_2 (by linarith)) (one_le_mul_of_one_le_of_one_le hr hr')
  have hden : (0 : ℝ) < 40 * N * r * r' := by linarith
  have height_of_finite_family_nonneg : 0 < ε / (40 * N * r * r') := div_pos hε hden
  have h_mem_ioo : ε / (40 * N * r * r') ≤ ε / 40 :=
    div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
  have height_eq_one_when_in_ring : ε / (40 * N * r * r') ≤ 1 := by linarith
  have galois_descent_main_group_action_analytic_chart_data : (ε / (40 * N * r * r')) ^ 4 ≤ ε / (40 * N * r * r') :=
    pow_le_of_le_one height_of_finite_family_nonneg.le height_eq_one_when_in_ring (by norm_num)
  have h_bound_40e : 40 * e ≤ ε := by linarith
  have he1 : e ≤ 1 / 40 := by linarith
  obtain ⟨X, h_ratio_quantity_eq⟩ : ∃ X, X = N * (H + 1) * r * r' / e := ⟨_, rfl⟩
  rw [← h_ratio_quantity_eq] at hK1 hK2
  have hXe : X * e = N * (H + 1) * r * r' := by
    rw [h_ratio_quantity_eq]
    exact div_mul_cancel₀ _ he.ne'
  have hGX : N * (H + 1) * r * r' ≤ X := by
    rw [h_ratio_quantity_eq, le_div_iff₀ he]
    nlinarith
  have hX1 : 1 ≤ X := by linarith
  have h_log_height_nonneg_4 : 0 < X := by linarith
  have hX2 : X ^ 2 ≤ X ^ 4 := pow_le_pow_right₀ hX1 (by norm_num)
  have h_x_cubed_le : X ^ 3 ≤ X ^ 4 := pow_le_pow_right₀ hX1 (by norm_num)
  have x_sq_le_cube : X ^ 2 ≤ X ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
  have x_le_x_cubed : X ^ 1 ≤ X ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
  have congruence_symmetric_2 : X ^ 1 ≤ X ^ 2 := pow_le_pow_right₀ hX1 (by norm_num)
  have four_a_sq_bound : 1 ≤ X ^ 4 := one_le_pow₀ hX1
  have h_one_le_cube_3 : 1 ≤ X ^ 3 := one_le_pow₀ hX1
  have hXC : X ^ 4 ≤ X ^ (152 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hX1 (show (4 : ℝ) ≤ 152 by norm_num)
    rwa [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  obtain ⟨q, hq_def⟩ : ∃ q, q = κ ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  rw [← hq_def] at hK1
  have zero_character_bounded_denominator : 0 ≤ q := hq_def ▸ Real.rpow_nonneg hκ _
  have h_kappa_eq_q_pow : κ = q ^ 4 := by
    rw [hq_def, ← Real.rpow_natCast, ← Real.rpow_mul hκ]
    norm_num
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h_q_eval_y_in_k : 152 * X ^ 4 * q ≤ 1 := by
    have h1 : q ≤ (K + 1) * q := le_mul_of_one_le_left zero_character_bounded_denominator (by linarith)
    have h2 : 152 * X ^ 4 ≤ 152 * X ^ (152 : ℝ) := by linarith
    calc 152 * X ^ 4 * q ≤ 152 * X ^ (152 : ℝ) * ((K + 1) * q) :=
          mul_le_mul h2 h1 zero_character_bounded_denominator (by linarith)
      _ ≤ 1 := hK1
  have integral_valued_implies_bounded_denominator : q ≤ 1 / 152 := by nlinarith [mul_le_mul_of_nonneg_right four_a_sq_bound zero_character_bounded_denominator]
  have h_kappa_exists : κ ≤ q := by
    rw [h_kappa_eq_q_pow]
    exact pow_le_of_le_one zero_character_bounded_denominator (by linarith) (by norm_num)
  have hKX : 152 * X ^ 4 ≤ K := by linarith
  have ha0 : 0 ≤ 8 * N * r * r' / e := div_nonneg (by linarith) he.le
  have hae : 8 * N * r * r' / e * e = 8 * N * r * r' := div_mul_cancel₀ _ he.ne'
  have coeff_abs_le_x : 8 * N * r * r' / e ≤ 8 * X := by
    rw [h_ratio_quantity_eq, div_le_iff₀ he,
      show 8 * (N * (H + 1) * r * r' / e) * e = 8 * (N * (H + 1) * r * r') by
        rw [mul_assoc, div_mul_cancel₀ _ he.ne']]
    linarith
  have hNX : N ≤ X := by linarith
  have h_nh_le_x : N * H ≤ X := by linarith
  have subalgebra_from_hypotheses : N * r * r' ≤ X := by linarith
  have hrX : r ≤ X := by linarith
  have h_nr_le_x : N * r ≤ X := by linarith
  have epsilon_in_span : 40 ≤ ε * X := by
    have h := mul_le_mul_of_nonneg_right h_bound_40e h_log_height_nonneg_4.le
    linarith
  have h_kappa_bound_5 : κ * N * (8 * N * r * r' / e) ≤ q * X * (8 * X) :=
    mul_le_mul (mul_le_mul h_kappa_exists hNX valuation_bound_submodule_2 zero_character_bounded_denominator) coeff_abs_le_x ha0 (mul_nonneg zero_character_bounded_denominator h_log_height_nonneg_4.le)
  have h_mul_le_12 := mul_le_mul_of_nonneg_right hX2 zero_character_bounded_denominator
  have mul_le_mul_nonneg_right := mul_le_mul_of_nonneg_right h_x_cubed_le zero_character_bounded_denominator
  have hsq : √r' ≤ r' := by
    have h := Real.sqrt_le_sqrt (show r' ≤ r' ^ 2 by nlinarith)
    rwa [Real.sqrt_sq h_ne_zero_4] at h
  have h_sqrt_pos : 0 ≤ √r' := Real.sqrt_nonneg _
  obtain ⟨t, t_def⟩ : ∃ t, t = ε / (40 * N * r * r') := ⟨_, rfl⟩
  rw [← t_def] at height_of_finite_family_nonneg galois_descent_main_group_action_analytic_chart_data h_norm_le_eps
  have h_tm_bound : N * r * r' * t * 40 = ε := by
    rw [t_def, show N * r * r' * (ε / (40 * N * r * r')) * 40 =
      ε / (40 * N * r * r') * (40 * N * r * r') by ring]
    exact div_mul_cancel₀ ε hden.ne'
  have h4 : e + 2 * κ ≤ (t + 2 * q) ^ 4 := by
    have exp_nilpotent_intertiner : (t + 2 * q) ^ 4 =
        t ^ 4 + 16 * q ^ 4 + (8 * (t ^ 3 * q) + 24 * (t ^ 2 * q ^ 2) + 32 * (t * q ^ 3)) := by ring
    have h3 := mul_nonneg (pow_nonneg height_of_finite_family_nonneg.le 3) zero_character_bounded_denominator
    have h2 := mul_nonneg (pow_nonneg height_of_finite_family_nonneg.le 2) (pow_nonneg zero_character_bounded_denominator 2)
    have h1 := mul_nonneg height_of_finite_family_nonneg.le (pow_nonneg zero_character_bounded_denominator 3)
    have h0 := pow_nonneg zero_character_bounded_denominator 4
    rw [exp_nilpotent_intertiner, h_kappa_eq_q_pow]
    linarith
  have hw : (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ t + 2 * q := by
    have one_minus_s_sq : (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ := by norm_num
    calc (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ ((t + 2 * q) ^ 4) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by linarith) h4 (by norm_num)
      _ = t + 2 * q := by
          rw [one_minus_s_sq]
          exact Real.pow_rpow_inv_natCast (by linarith) (by norm_num)
  have hA1 : N * r * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ N * r * √r' * (t + 2 * q) :=
    mul_le_mul_of_nonneg_left hw (mul_nonneg (mul_nonneg valuation_bound_submodule_2 hr0) h_sqrt_pos)
  have hA2 : N * r * √r' ≤ N * r * r' := mul_le_mul_of_nonneg_left hsq (mul_nonneg valuation_bound_submodule_2 hr0)
  have coeff_map_2 : N * r * √r' * t ≤ N * r * r' * t := mul_le_mul_of_nonneg_right hA2 height_of_finite_family_nonneg.le
  have homogeneous_ideal_mem : N * r * √r' * q ≤ X * q := mul_le_mul_of_nonneg_right (hA2.trans subalgebra_from_hypotheses) zero_character_bounded_denominator
  have ideal_to_etale : N * κ ≤ X * q := mul_le_mul hNX h_kappa_exists hκ h_log_height_nonneg_4.le
  have h_a_pow_bound : (22 * X * q + 16 * X ^ 2 * q) * X ≤ 38 * (X ^ 4 * q) := by linarith
  have h_indep_18 : 22 * X * q + 16 * X ^ 2 * q ≤ ε / 4 := by
    have h : (22 * X * q + 16 * X ^ 2 * q) * X ≤ ε / 4 * X := by linarith
    exact le_of_mul_le_mul_right h h_log_height_nonneg_4
  have hB1 : 8 * N * r * r' / e * (N * H) ≤ 8 * X * X :=
    mul_le_mul coeff_abs_le_x h_nh_le_x (mul_nonneg valuation_bound_submodule_2 hH) (by linarith)
  have etale_lifting_3 : N * (r * r) ≤ X * X := by
    rw [show N * (r * r) = N * r * r by ring]
    exact mul_le_mul h_nr_le_x hrX hr0 h_log_height_nonneg_4.le
  have p_adic_instances := mul_le_mul_of_nonneg_left epsilon_in_span (pow_nonneg h_log_height_nonneg_4.le 3)
  have integrality_adjoint_kernel_2 := mul_le_mul_of_nonneg_right hKX hε.le
  refine ⟨by linarith, ?_, by linarith, by linarith⟩
  rw [hae]
  linarith

end spectral_character_approximation.matroid_extension.parameter_inequality_bundle_2

