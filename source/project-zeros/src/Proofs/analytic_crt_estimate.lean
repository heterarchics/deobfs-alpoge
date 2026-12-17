module

public import Proofs.zmod_crt_lift

@[expose] public section

open scoped BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.crt_lift_and_zmod_family

open additive_combinatorics_sieve

set_option maxHeartbeats 800000 in
theorem analytic_estimate_main_crt_lift_and_zmod_family {T Θ θ I R P S ν C : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ) (h_scaled_bound_le_threshold : Θ ^ 3000 ≤ T)
    (h_siegel_exists : 0 ≤ θ) (hθ : θ ≤ 5 * Θ) (hI0 : 0 ≤ I) (hI : I ≤ 2 * Θ ^ 2) (r_nonneg : 0 ≤ R)
    (hP : 4 * R * T ^ 20 ≤ P) (hP0 : 0 < P) (hS0 : 0 ≤ S) (hS : S ≤ I * T ^ (1 / 1000 : ℝ))
    (h_nonneg_12 : 0 ≤ ν) (hν : ν * Real.log 2 ≤ T ^ (1 / 1000 : ℝ) / 2) (valuation_compat_3 : 0 ≤ C) (hC : C ≤ Θ) :
    I ≤ T ^ (1 / 1000 : ℝ) ∧ 0 ≤ I * R / P ∧ I * R / P ≤ 1 ∧
      θ * (T ^ (-((1 / 3 : ℝ) ^ 1)) * Real.sqrt I) + θ * 8 * sqrt_three_tau_power_plus_tau_h (I * R / P) S +
          2 * (θ * Real.sqrt (I * (C * ν / T))) ≤ Θ ^ 10 * T ^ (-(1 / 81 : ℝ)) := by
  have h_sixteen_le_t : (16 : ℝ) ≤ T := by
    refine le_trans ?_ hT
    calc (16 : ℝ) ≤ 10 ^ 2 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  clear hT
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have valuation_subring_integral : 0 < T := by linarith
  have h_defect_lower_bound : 1 ≤ Θ := by linarith
  have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = T ^ (1 / 1000 : ℝ) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = T ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = I * R / P := ⟨_, rfl⟩
  rw [← hu] at hS hν ⊢
  rw [← hτ]
  have hu0 : 0 ≤ u := hu ▸ Real.rpow_nonneg valuation_subring_integral.le _
  have h_log_height_nonneg_2 : 0 ≤ Q := hQ ▸ Real.rpow_nonneg valuation_subring_integral.le _
  have h_pow_cancel : u ^ 1000 = T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le,
      show (1 / 1000 : ℝ) * ((1000 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have q_ge_four : Q ^ 4 = T := by
    rw [hQ, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le,
      show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have card_lower_bound_5 : 2 ≤ Q := by
    have pow_k_eq_16 : (2 : ℝ) ^ 4 ≤ Q ^ 4 := by
      rw [q_ge_four]; linarith
    exact (pow_le_pow_iff_left₀ (by norm_num) h_log_height_nonneg_2 (by norm_num)).1 pow_k_eq_16
  have h_q_plus_one_bound : 1 ≤ Q := by linarith
  have q_pos_3 : 0 < Q := by linarith
  have hensel_iteration_witness : Θ ^ 3 ≤ u := by
    refine (pow_le_pow_iff_left₀ (pow_nonneg h_cast_nonneg_4 3) hu0 (n := 1000) (by norm_num)).1 ?_
    calc (Θ ^ 3) ^ 1000 = Θ ^ 3000 := by ring
      _ ≤ T := h_scaled_bound_le_threshold
      _ = u ^ 1000 := h_pow_cancel.symm
  have u_q_eq_n_plus_one : u ≤ Q := by
    refine (pow_le_pow_iff_left₀ hu0 h_log_height_nonneg_2 (n := 1000) (by norm_num)).1 ?_
    rw [h_pow_cancel, ← q_ge_four]
    exact pow_le_pow_right₀ h_q_plus_one_bound (by norm_num)
  have hu3 : u ^ 3 ≤ Q ^ 2 := by
    refine (pow_le_pow_iff_left₀ (pow_nonneg hu0 3) (pow_nonneg h_log_height_nonneg_2 2) (n := 1000) (by norm_num)).1 ?_
    calc (u ^ 3) ^ 1000 = (u ^ 1000) ^ 3 := by ring
      _ = Q ^ 12 := by rw [h_pow_cancel, ← q_ge_four]; ring
      _ ≤ Q ^ 2000 := pow_le_pow_right₀ h_q_plus_one_bound (by norm_num)
      _ = (Q ^ 2) ^ 1000 := by ring
  have i_le_theta_cubed : I ≤ Θ ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg Θ) (show (0 : ℝ) ≤ Θ - 2 by linarith)]
  have smul_is_unit_submodule : I ≤ u := i_le_theta_cubed.trans hensel_iteration_witness
  have hIQ : I ≤ Q := smul_is_unit_submodule.trans u_q_eq_n_plus_one
  have g_nonzero_tau : 0 ≤ τ := hτ ▸ div_nonneg (mul_nonneg hI0 r_nonneg) hP0.le
  have aeval_residual_eq : τ * (4 * T ^ 20) ≤ I := by
    rw [hτ, div_mul_eq_mul_div, div_le_iff₀ hP0]
    nlinarith [mul_le_mul_of_nonneg_left hP hI0]
  have hW : 4 * (τ * Q ^ 79) ≤ 1 := by
    have h1 : Q * (4 * (τ * Q ^ 79)) ≤ Q * 1 := by
      have e : τ * (4 * T ^ 20) = Q * (4 * (τ * Q ^ 79)) := by rw [← q_ge_four]; ring
      linarith
    exact le_of_mul_le_mul_left h1 q_pos_3
  have h_w_nonneg_2 : 0 ≤ τ * Q ^ 79 := mul_nonneg g_nonzero_tau (pow_nonneg h_log_height_nonneg_2 79)
  have tau_le_bound : τ ≤ τ * Q ^ 79 := le_mul_of_one_le_right g_nonzero_tau (one_le_pow₀ h_q_plus_one_bound)
  have subharmonic_implication : S ≤ Q ^ 2 := by
    have : I * u ≤ Q * Q := mul_le_mul hIQ u_q_eq_n_plus_one hu0 h_log_height_nonneg_2
    nlinarith
  have h_tau_in_s : τ * S * Q ^ 4 ≤ 1 := by
    have h1 : τ * S * Q ^ 4 ≤ τ * Q ^ 2 * Q ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left subharmonic_implication g_nonzero_tau) (pow_nonneg h_log_height_nonneg_2 4)
    have h2 : τ * Q ^ 2 * Q ^ 4 ≤ τ * Q ^ 79 := by
      rw [mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_q_plus_one_bound (by norm_num)) g_nonzero_tau
    linarith
  have ha0 : 0 ≤ τ ^ ((3 : ℝ) / 4) := Real.rpow_nonneg g_nonzero_tau _
  have ha4 : (τ ^ ((3 : ℝ) / 4)) ^ 4 = τ ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul g_nonzero_tau,
      show (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h_log_deriv : τ ^ ((3 : ℝ) / 4) * Q ^ 4 ≤ 1 := by
    have h : (τ ^ ((3 : ℝ) / 4) * Q ^ 4) ^ 4 ≤ 1 ^ 4 := by
      calc (τ ^ ((3 : ℝ) / 4) * Q ^ 4) ^ 4 = τ ^ 3 * Q ^ 16 := by rw [mul_pow, ha4]; ring
        _ ≤ τ ^ 3 * Q ^ 237 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_q_plus_one_bound (by norm_num)) (pow_nonneg g_nonzero_tau 3)
        _ = (τ * Q ^ 79) ^ 3 := by ring
        _ ≤ 1 := pow_le_one₀ h_w_nonneg_2 (by linarith)
        _ = 1 ^ 4 := by norm_num
    exact (pow_le_pow_iff_left₀ (mul_nonneg ha0 (pow_nonneg h_log_height_nonneg_2 4)) zero_le_one (by norm_num)).1 h
  have hk : sqrt_three_tau_power_plus_tau_h τ S ≤ 1 / Q := by
    have hx : (3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 2 ≤ 1 := by
      have h4 : (3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 4 ≤ 4 := by
        have e : (3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 4
            = 3 * (τ ^ ((3 : ℝ) / 4) * Q ^ 4) + τ * S * Q ^ 4 := by ring
        linarith
      have h_squarefree : 4 ≤ Q ^ 2 := by nlinarith
      have h5 : Q ^ 2 * ((3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 2) ≤ Q ^ 2 * 1 := by
        have e : Q ^ 2 * ((3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 2)
            = (3 * τ ^ ((3 : ℝ) / 4) + τ * S) * Q ^ 4 := by ring
        linarith
      exact le_of_mul_le_mul_left h5 (by positivity)
    unfold sqrt_three_tau_power_plus_tau_h
    calc Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ Real.sqrt ((1 / Q) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
          exact hx
      _ = 1 / Q := Real.sqrt_sq (by positivity)
  have nonvanishing_log_representation : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h_nu_le_u : ν ≤ u := by nlinarith [mul_le_mul_of_nonneg_left nonvanishing_log_representation.le h_nonneg_12]
  have h_unit_cofactor : C ≤ u := by
    have : Θ ≤ Θ ^ 3 := le_self_pow₀ h_defect_lower_bound (by norm_num)
    linarith
  have h3 : Real.sqrt (I * (C * ν / T)) ≤ 1 / Q := by
    have h_icv_le_q2 : I * C * ν ≤ Q ^ 2 := by
      have h1 : I * C * ν ≤ u * u * u :=
        mul_le_mul (mul_le_mul smul_is_unit_submodule h_unit_cofactor valuation_compat_3 hu0) h_nu_le_u h_nonneg_12 (mul_nonneg hu0 hu0)
      have e : u * u * u = u ^ 3 := by ring
      linarith
    have hx : I * (C * ν / T) ≤ (1 / Q) ^ 2 := by
      rw [div_pow, one_pow, ← q_ge_four, show I * (C * ν / Q ^ 4) = (I * C * ν) / Q ^ 4 by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      calc I * C * ν * Q ^ 2 ≤ Q ^ 2 * Q ^ 2 := mul_le_mul_of_nonneg_right h_icv_le_q2 (sq_nonneg Q)
        _ = 1 * Q ^ 4 := by ring
    calc Real.sqrt (I * (C * ν / T)) ≤ Real.sqrt ((1 / Q) ^ 2) := Real.sqrt_le_sqrt hx
      _ = 1 / Q := Real.sqrt_sq (by positivity)
  have h_sym_in_implies : Real.sqrt I ≤ 2 * Θ := by
    calc Real.sqrt I ≤ Real.sqrt ((2 * Θ) ^ 2) := Real.sqrt_le_sqrt (by
          have e : (2 * Θ) ^ 2 = 4 * Θ ^ 2 := by ring
          have := sq_nonneg Θ
          linarith)
      _ = 2 * Θ := Real.sqrt_sq (by linarith)
  have inv_mul_eq_one_2 : T ^ (-(1 / 4 : ℝ)) = 1 / Q := by rw [hQ, Real.rpow_neg valuation_subring_integral.le, inv_eq_one_div]
  have h13 : T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ 1 / Q := by
    rw [← inv_mul_eq_one_2]; exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have exp8_lower_bound : 1 / Q ≤ T ^ (-(1 / 81 : ℝ)) := by
    rw [← inv_mul_eq_one_2]; exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have he0 : 0 ≤ 1 / Q := by positivity
  refine ⟨smul_is_unit_submodule, g_nonzero_tau, by linarith, ?_⟩
  have choice_2_aI1_n1_le_k0_2T : θ * (T ^ (-((1 / 3 : ℝ) ^ 1)) * Real.sqrt I) ≤ (5 * Θ) * (1 / Q * (2 * Θ)) :=
    mul_le_mul hθ (mul_le_mul h13 h_sym_in_implies (Real.sqrt_nonneg _) he0)
      (mul_nonneg (Real.rpow_nonneg valuation_subring_integral.le _) (Real.sqrt_nonneg _)) (by linarith)
  have choice_a_n1_bound : θ * 8 * sqrt_three_tau_power_plus_tau_h τ S ≤ (5 * Θ) * 8 * (1 / Q) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hθ (by norm_num)) hk (Real.sqrt_nonneg _) (by linarith)
  have card_le_two_pow_T : 2 * (θ * Real.sqrt (I * (C * ν / T))) ≤ 2 * ((5 * Θ) * (1 / Q)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hθ h3 (Real.sqrt_nonneg _) (by linarith)) (by norm_num)
  have h_div_le_self : 10 * Θ ^ 2 + 50 * Θ ≤ Θ ^ 10 := by
    have mf_height_exponent_bound : Θ ≤ Θ ^ 2 := by
      calc Θ = Θ * 1 := (mul_one Θ).symm
        _ ≤ Θ * Θ := mul_le_mul_of_nonneg_left h_defect_lower_bound h_cast_nonneg_4
        _ = Θ ^ 2 := (sq Θ).symm
    have h_theta_ge_eight : (60 : ℝ) ≤ Θ ^ 8 := le_trans (by linarith) (le_self_pow₀ h_defect_lower_bound (by norm_num))
    have h1 : 60 * Θ ^ 2 ≤ Θ ^ 8 * Θ ^ 2 := mul_le_mul_of_nonneg_right h_theta_ge_eight (sq_nonneg Θ)
    have e : Θ ^ 10 = Θ ^ 8 * Θ ^ 2 := by ring
    linarith only [h1, e, mf_height_exponent_bound]
  have hfin : (10 * Θ ^ 2 + 50 * Θ) * (1 / Q) ≤ Θ ^ 10 * (1 / Q) := mul_le_mul_of_nonneg_right h_div_le_self he0
  have hlast : Θ ^ 10 * (1 / Q) ≤ Θ ^ 10 * T ^ (-(1 / 81 : ℝ)) :=
    mul_le_mul_of_nonneg_left exp8_lower_bound (pow_nonneg h_cast_nonneg_4 10)
  linarith only [choice_2_aI1_n1_le_k0_2T, choice_a_n1_bound, card_le_two_pow_T, hfin, hlast]

end spectral_character_approximation.Filter.crt_lift_and_zmod_family
