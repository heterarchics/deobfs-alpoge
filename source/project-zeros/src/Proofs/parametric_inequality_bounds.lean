module
public import Proofs.sieve_weighted_indicator

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.truncation_scaling_distortion_bounds
open additive_combinatorics_sieve

theorem ratio_bound_eight {T G Λ δ S N c : ℝ} (hT : (1000000 : ℝ) ≤ T) (hc : 0 < c) (h_case : c ≤ T) (hG : 1 ≤ G)
    (hδ : 0 < δ) (delta_in_t : 1 / δ ≤ T) (valuation_bound_submodule_2 : 0 ≤ N) (hN : N ≤ 2 * (G ^ 2 * T ^ 2)) (hS1 : G ≤ S)
    (hS2 : S ≤ 21 * (G ^ 3 * T ^ 2)) (hΛ : G ^ 20 * T ^ 400 ≤ Λ) :
    N * (N * (G + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * Λ)) ≤ c⁻¹ / 2 := by
  have analytic_approx : 1 ≤ T := le_trans (by norm_num) hT
  have h_u_pos : 0 < S := by linarith
  have h_lambda_pos : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hA : G + 2000 * S * (2 * S / δ) ≤ 4001 * S ^ 2 * T := by
    have eval_rename_sum_inr_eq_aeval_map : G ≤ S ^ 2 * T := by
      have h1 : S ≤ S ^ 2 := by nlinarith
      have h2 : S ^ 2 ≤ S ^ 2 * T := le_mul_of_one_le_right (by positivity) analytic_approx
      linarith
    calc G + 2000 * S * (2 * S / δ) = G + 2000 * S * (2 * S * (1 / δ)) := by ring
      _ ≤ G + 2000 * S * (2 * S * T) := by gcongr
      _ = G + 4000 * (S ^ 2 * T) := by ring
      _ ≤ S ^ 2 * T + 4000 * (S ^ 2 * T) := by linarith
      _ = 4001 * S ^ 2 * T := by ring
  have hB : 1 / δ ^ 2 ≤ T ^ 2 := by
    rw [one_div, ← inv_pow, ← one_div]
    exact pow_le_pow_left₀ (by positivity) delta_in_t 2
  have heq : N * (N * (G + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * Λ)) =
      (N * N * (G + 2000 * S * (2 * S / δ)) * (8 * S) * (1 / δ ^ 2)) / Λ := by
    field_simp
  have h0 : 0 ≤ G + 2000 * S * (2 * S / δ) := by positivity
  have hnum : N * N * (G + 2000 * S * (2 * S / δ)) * (8 * S) * (1 / δ ^ 2) ≤ 2 * 10 ^ 9 * (G ^ 13 * T ^ 13) := by
    calc N * N * (G + 2000 * S * (2 * S / δ)) * (8 * S) * (1 / δ ^ 2)
        ≤ N * N * (4001 * S ^ 2 * T) * (8 * S) * T ^ 2 := by gcongr
      _ = 32008 * (N ^ 2 * (S ^ 3 * T ^ 3)) := by ring
      _ ≤ 32008 * ((2 * (G ^ 2 * T ^ 2)) ^ 2 * ((21 * (G ^ 3 * T ^ 2)) ^ 3 * T ^ 3)) := by gcongr
      _ = 1185704352 * (G ^ 13 * T ^ 13) := by ring
      _ ≤ 2 * 10 ^ 9 * (G ^ 13 * T ^ 13) := by gcongr; norm_num
  have hfin : 2 * 10 ^ 9 * (G ^ 13 * T ^ 13) * (2 * c) ≤ G ^ 20 * T ^ 400 := by
    have g1 : G ^ 13 ≤ G ^ 20 := pow_le_pow_right₀ hG (by norm_num)
    have t2 : 4 * 10 ^ 9 * T ^ 14 ≤ T ^ 400 := by
      have a1 : T ^ 16 ≤ T ^ 400 := pow_le_pow_right₀ analytic_approx (by norm_num)
      have a2 : (4 * 10 ^ 9 : ℝ) ≤ T ^ 2 := by nlinarith
      have a3 : 4 * 10 ^ 9 * T ^ 14 ≤ T ^ 2 * T ^ 14 := mul_le_mul_of_nonneg_right a2 (by positivity)
      have a_le_t_minus_invR_times_J_with_Q : T ^ 2 * T ^ 14 = T ^ 16 := by ring
      linarith
    calc 2 * 10 ^ 9 * (G ^ 13 * T ^ 13) * (2 * c) ≤ 2 * 10 ^ 9 * (G ^ 13 * T ^ 13) * (2 * T) := by gcongr
      _ = G ^ 13 * (4 * 10 ^ 9 * T ^ 14) := by ring
      _ ≤ G ^ 20 * T ^ 400 := by gcongr
  rw [heq]
  calc N * N * (G + 2000 * S * (2 * S / δ)) * (8 * S) * (1 / δ ^ 2) / Λ
      ≤ 2 * 10 ^ 9 * (G ^ 13 * T ^ 13) / Λ := div_le_div_of_nonneg_right hnum h_lambda_pos.le
    _ ≤ c⁻¹ / 2 := by
      have e : c⁻¹ / 2 * Λ = Λ / (2 * c) := by field_simp
      rw [div_le_iff₀ h_lambda_pos, e, le_div_iff₀ (by positivity)]
      linarith

theorem simplified_parametric_inequality {T G N c : ℝ} (hc : 100 ≤ c) (hT : c ^ 3 = T) (hG : 0 < G) (hN : G ^ 2 * T ^ 2 ≤ N) :
    19 * (c⁻¹ / 100) + 2 * G / Real.sqrt N + 2 * G / Real.sqrt (N * (c⁻¹ / 2)) ≤ c⁻¹ := by
  subst hT
  have hc0 : 0 < c := by linarith
  have norm_inv_two_complex_le_one : 10000 ≤ c ^ 2 := by nlinarith
  have subordinate_pair : 0 < G * c ^ 3 := by positivity
  have t1 : 2 * G / Real.sqrt N ≤ c⁻¹ / 100 := by
    have hsq : G * c ^ 3 ≤ Real.sqrt N := by
      have h := Real.sqrt_le_sqrt (show (G * c ^ 3) ^ 2 ≤ N by nlinarith)
      rwa [Real.sqrt_sq subordinate_pair.le] at h
    calc 2 * G / Real.sqrt N ≤ 2 * G / (G * c ^ 3) := div_le_div_of_nonneg_left (by positivity) subordinate_pair hsq
      _ = 2 / c ^ 3 := by field_simp
      _ ≤ c⁻¹ / 100 := by
        rw [div_le_iff₀ (by positivity)]
        have e : c⁻¹ / 100 * c ^ 3 = c ^ 2 / 100 := by field_simp
        rw [e]; linarith
  have t2 : 2 * G / Real.sqrt (N * (c⁻¹ / 2)) ≤ c⁻¹ / 2 := by
    have hq : 0 < G * c ^ 3 / c := by positivity
    have hsq : G * c ^ 3 / c ≤ Real.sqrt (N * (c⁻¹ / 2)) := by
      have h1 : (G * c ^ 3 / c) ^ 2 ≤ N * (c⁻¹ / 2) := by
        have e1 : (G * c ^ 3 / c) ^ 2 = G ^ 2 * (c ^ 3) ^ 2 * (1 / c ^ 2) := by field_simp
        have e2 : 1 / c ^ 2 ≤ c⁻¹ / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
          have : c⁻¹ * c ^ 2 = c := by field_simp
          rw [this]; linarith
        rw [e1]
        calc G ^ 2 * (c ^ 3) ^ 2 * (1 / c ^ 2) ≤ N * (1 / c ^ 2) := by gcongr
          _ ≤ N * (c⁻¹ / 2) := mul_le_mul_of_nonneg_left e2 (le_trans (by positivity) hN)
      have h := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq hq.le] at h
    calc 2 * G / Real.sqrt (N * (c⁻¹ / 2)) ≤ 2 * G / (G * c ^ 3 / c) := div_le_div_of_nonneg_left (by positivity) hq hsq
      _ = 2 / c ^ 2 := by field_simp
      _ ≤ c⁻¹ / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have e : c⁻¹ / 2 * c ^ 2 = c / 2 := by field_simp
        rw [e]; linarith
  have eval_rename_sum_inr_eq_aeval_map : 19 * (c⁻¹ / 100) + c⁻¹ / 100 + c⁻¹ / 2 ≤ c⁻¹ := by
    have : 0 < c⁻¹ := inv_pos.2 hc0
    linarith
  linarith

theorem epsilon_bound_from_condition {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) :
    let ε := zmod_equidistribution_main.sieve_decay_power sc 1
    let δ := ε / 100
    let N := ⌈sc.G ^ 2 * sc.T ^ 2⌉₊
    let S := N * (sc.G + 8 * δ) + sc.G + 2 * δ
    0 < δ ∧ 0 < N ∧ ε / 2 + N * (N * (sc.G + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * sc.ω.Λ)) ≤ ε ∧
      19 * δ + 2 * sc.G / Real.sqrt N + 2 * sc.G / Real.sqrt (N * (ε / 2)) ≤ ε := by
  intro ε δ N S
  have h_coeff_zero_2 : ε = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  have h_delta_pow_le_bound : δ = ε / 100 := rfl
  have h_det_nonzero : N = ⌈sc.G ^ 2 * sc.T ^ 2⌉₊ := rfl
  have hSd : S = N * (sc.G + 8 * δ) + sc.G + 2 * δ := rfl
  clear_value ε δ N S
  obtain ⟨valuation_subring_integral, -, he⟩ := hT
  have h_ideal_gen_prop : sc.T ≤ sc.G := sc.t_upper_bound
  have hΛ : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.scale_bound
  have h_exp_pos : 0 < sc.e := sc.chain_edge_lengths_positive
  generalize sc.T = T at *
  generalize sc.G = G at *
  generalize sc.ω.Λ = Λ at *
  generalize sc.e = e at *
  have analytic_approx : (1000000 : ℝ) ≤ T := by
    calc (1000000 : ℝ) = 10 ^ 6 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ T := valuation_subring_integral
  clear valuation_subring_integral
  have h_t_pos_2 : 0 < T := by linarith
  have wronskian_valuation_bounds_2 : 1 ≤ G := by linarith
  have norm_pos_x : 0 < G := by linarith
  obtain ⟨c, hcpos, hc3, hε⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 3 = T ∧ ε = c⁻¹ := by
    refine ⟨T ^ (1 / 3 : ℝ), Real.rpow_pos_of_pos h_t_pos_2 _, ?_, ?_⟩
    · rw [← Real.rpow_natCast, ← Real.rpow_mul h_t_pos_2.le]; norm_num
    · rw [h_coeff_zero_2, pow_one, Real.rpow_neg h_t_pos_2.le]
  clear h_coeff_zero_2
  have h_support_ge_100_2 : 100 ≤ c := by
    by_contra h
    push Not at h
    have : c ^ 3 < 100 ^ 3 := pow_lt_pow_left₀ h hcpos.le (by norm_num)
    linarith
  have norm_inv_two_complex_le_one : 10000 ≤ c ^ 2 := by nlinarith
  have h_case : c ≤ T := by rw [← hc3]; nlinarith
  have h_ramification_tower : e * T ^ 20 ≤ 1 := by
    have h_pow_le_pow_48 : T ^ (-20 : ℝ) = (T ^ 20)⁻¹ := by
      rw [Real.rpow_neg h_t_pos_2.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h_pow_le_pow_48] at he
    have hp : 0 < T ^ 20 := by positivity
    calc e * T ^ 20 ≤ (T ^ 20)⁻¹ * T ^ 20 := mul_le_mul_of_nonneg_right he hp.le
      _ = 1 := inv_mul_cancel₀ hp.ne'
  have h_pow_le_17 : G ^ 20 * T ^ 400 ≤ Λ := by
    have h1 : G * T ^ 20 ≤ G / e := by
      rw [le_div_iff₀ h_exp_pos]
      nlinarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 20
    rw [mul_pow, ← pow_mul] at h2
    exact h2.trans hΛ
  have hδ : δ = 1 / (100 * c) := by rw [h_delta_pow_le_bound, hε]; field_simp
  have h_delta_2 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; linarith
  have delta_in_t : 1 / δ ≤ T := by rw [hδ, one_div_one_div, ← hc3]; nlinarith
  have h_one_le_g2t2 : 1 ≤ G ^ 2 * T ^ 2 := by
    have : 1 ≤ G ^ 2 := one_le_pow₀ wronskian_valuation_bounds_2
    have : 1 ≤ T ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  have hN1 : G ^ 2 * T ^ 2 ≤ N := by rw [h_det_nonzero]; exact Nat.le_ceil _
  have hN2 : (N : ℝ) ≤ 2 * (G ^ 2 * T ^ 2) := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ G ^ 2 * T ^ 2 by positivity)
    rw [← h_det_nonzero] at this
    linarith
  have h_pos_n : 0 < N := by
    rw [h_det_nonzero]; exact Nat.ceil_pos.2 (by positivity)
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hS1 : G ≤ S := by rw [hSd]; nlinarith
  have hS2 : S ≤ 21 * (G ^ 3 * T ^ 2) := by
    have a : G + 8 * δ ≤ 9 * G := by linarith
    have b : (N : ℝ) * (G + 8 * δ) ≤ 2 * (G ^ 2 * T ^ 2) * (9 * G) :=
      mul_le_mul hN2 a (by linarith) (by positivity)
    have c' : G ≤ G ^ 3 * T ^ 2 := by
      have : G * 1 ≤ G * (G ^ 2 * T ^ 2) := mul_le_mul_of_nonneg_left h_one_le_g2t2 norm_pos_x.le
      nlinarith
    rw [hSd]; nlinarith
  refine ⟨h_delta_2, h_pos_n, ?_, ?_⟩
  · have := ratio_bound_eight analytic_approx hcpos h_case wronskian_valuation_bounds_2 h_delta_2 delta_in_t valuation_bound_submodule_2 hN2 hS1 hS2 h_pow_le_17
    rw [hε]; linarith
  · have := simplified_parametric_inequality h_support_ge_100_2 hc3 norm_pos_x hN1
    rw [h_delta_pow_le_bound, hε]; exact this

end spectral_character_approximation.truncation_scaling_distortion_bounds
