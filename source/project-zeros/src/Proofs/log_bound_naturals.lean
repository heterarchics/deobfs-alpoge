module
public import Proofs.sieve_hypothesis_bundle

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.weighted_indicator_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant spectral_character_approximation.matrix_word_data

private theorem existence_auxiliary_integers {T S Θ h τ Y z U M q : ℝ} {n r' : ℕ}
    (hT : 100 ≤ T) (hS : 10 ≤ S) (hST : S ^ 2 ≤ T) (hr' : (r' : ℝ) ≤ S) (h_cast_nonneg_4 : 0 ≤ Θ) (hΘ : Θ ≤ S)
    (h_ratio_eq_lam : Real.log h ≤ S) (hh : 1 ≤ h) (hU : z + 20 * Real.log T + S ^ 2 ≤ U) (hz : 1 ≤ z)
    (zero_character_bounded_denominator : 0 ≤ q) (hq : Real.log q ≤ z) (hM1 : 1 ≤ M)
    (hM : Real.log M ≤ U - 20 * Real.log T - 2 * r') (hτ : h⁻¹ ≤ τ) (hY : n * Real.log Y ≤ Θ)
    (hn : 1 ≤ n) :
    ∃ Q₀ integral_fixed_point_structure : ℕ, 0 < Q₀ ∧ 0 < integral_fixed_point_structure ∧ M * T ^ 4 ≤ Q₀ ∧ 10 * Y ^ n * T ≤ τ * Q₀ ∧
      4 ^ r' * (r' + 1) * T ^ 10 * (Q₀ : ℝ) ≤ integral_fixed_point_structure ∧ q * T ^ 10 ≤ integral_fixed_point_structure ∧ Real.log integral_fixed_point_structure ≤ U := by
  obtain ⟨L, rfl⟩ : ∃ L, T = Real.exp L := ⟨Real.log T, (Real.exp_log (by linarith)).symm⟩
  obtain ⟨H, rfl⟩ : ∃ H, h = Real.exp H := ⟨Real.log h, (Real.exp_log (by linarith)).symm⟩
  obtain ⟨m, rfl⟩ : ∃ m, M = Real.exp m := ⟨Real.log M, (Real.exp_log (by linarith)).symm⟩
  simp only [Real.log_exp] at hU hM h_ratio_eq_lam
  have hL : 0 ≤ L := by
    by_contra hneg
    have := Real.exp_lt_exp.mpr (lt_of_not_ge hneg)
    rw [Real.exp_zero] at this
    linarith
  have hd_one_one : (11 : ℝ) ≤ Real.exp L := by linarith
  have h_log_pos_5 : (4 : ℝ) ≤ Real.exp L := by linarith
  have main_implication : 4 * S ≤ S ^ 2 := by nlinarith
  have h4 : (4 : ℝ) ^ r' ≤ Real.exp (2 * r') := by
    have e2 : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.add_one_le_exp (1 : ℝ)
      have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [e]; nlinarith
    calc (4 : ℝ) ^ r' ≤ Real.exp 2 ^ r' := pow_le_pow_left₀ (by norm_num) e2 r'
      _ = Real.exp (2 * r') := by rw [← Real.exp_nat_mul, mul_comm]
  have hr1 : (r' : ℝ) + 1 ≤ Real.exp L := by nlinarith
  have h_strict_witness : Y ^ n ≤ Real.exp Θ := by
    rcases eq_or_ne Y 0 with h0 | h0
    · rw [h0, zero_pow (by omega)]; exact (Real.exp_pos _).le
    · calc Y ^ n ≤ |Y| ^ n := by rw [← abs_pow]; exact le_abs_self _
        _ = Real.exp (n * Real.log Y) := by
          rw [Real.exp_nat_mul, ← Real.log_abs, Real.exp_log (abs_pos.mpr h0)]
        _ ≤ Real.exp Θ := Real.exp_le_exp.mpr hY
  have hqz : q ≤ Real.exp z := by
    rcases eq_or_lt_of_le zero_character_bounded_denominator with h0 | h0
    · rw [← h0]; exact (Real.exp_pos _).le
    · calc q = Real.exp (Real.log q) := (Real.exp_log h0).symm
        _ ≤ Real.exp z := Real.exp_le_exp.mpr hq
  have h_x_nonneg : (0 : ℝ) ≤ Real.exp m * Real.exp L ^ 4 + 10 * Real.exp Θ * Real.exp L * Real.exp H := by positivity
  have h_q_t_pow_bound : Real.exp m * Real.exp L ^ 4 + 10 * Real.exp Θ * Real.exp L * Real.exp H ≤
      (⌈Real.exp m * Real.exp L ^ 4 + 10 * Real.exp Θ * Real.exp L * Real.exp H⌉₊ : ℝ) := Nat.le_ceil _
  have ceil_exp_bound_2 : (⌈Real.exp m * Real.exp L ^ 4 + 10 * Real.exp Θ * Real.exp L * Real.exp H⌉₊ : ℝ) <
      Real.exp m * Real.exp L ^ 4 + 10 * Real.exp Θ * Real.exp L * Real.exp H + 1 := Nat.ceil_lt_add_one h_x_nonneg
  have pow_pow_pos : 0 < Real.exp m * Real.exp L ^ 4 := by positivity
  have h_pow_pos_3 : 0 < 10 * Real.exp Θ * Real.exp L * Real.exp H := by positivity
  set Q₀ : ℕ := ⌈Real.exp m * Real.exp L ^ 4 + 10 * Real.exp Θ * Real.exp L * Real.exp H⌉₊ with prod_monic
  have q0_pos : (0 : ℝ) < Q₀ := by linarith
  have hA : (0 : ℝ) < 4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 := by positivity
  have h_aeval_eq_4 : 4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * Q₀ ≤ 4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 *
      (Real.exp m * Real.exp L ^ 4 + 10 * Real.exp Θ * Real.exp L * Real.exp H + 1) :=
    mul_le_mul_of_nonneg_left ceil_exp_bound_2.le hA.le
  have h_q_exists_3 : 0 ≤ q * Real.exp L ^ 10 := by positivity
  have height_eq_one_when_in_ring : 4 * (4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * (Real.exp m * Real.exp L ^ 4)) ≤ Real.exp U := by
    calc 4 * (4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * (Real.exp m * Real.exp L ^ 4))
        ≤ Real.exp L * (Real.exp (2 * r') * Real.exp L * Real.exp L ^ 10 *
          (Real.exp (U - 20 * L - 2 * r') * Real.exp L ^ 4)) := by gcongr
      _ = Real.exp (U - 4 * L) := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ Real.exp U := Real.exp_le_exp.mpr (by linarith)
  have hb : 10 * Real.exp Θ * Real.exp L * Real.exp H + 1 ≤
      Real.exp L * (Real.exp Θ * Real.exp L * Real.exp H) := by
    have hp : 1 ≤ Real.exp Θ * Real.exp L * Real.exp H := by
      rw [← Real.exp_add, ← Real.exp_add]
      have hH : 0 ≤ H := by
        by_contra hneg
        have := Real.exp_lt_exp.mpr (lt_of_not_ge hneg)
        rw [Real.exp_zero] at this
        linarith
      exact Real.one_le_exp (by linarith)
    have := mul_le_mul_of_nonneg_right hd_one_one (le_trans zero_le_one hp)
    linarith
  have height_of_pair_u_one : 4 * (4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 *
      (10 * Real.exp Θ * Real.exp L * Real.exp H + 1)) ≤ Real.exp U := by
    calc 4 * (4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * (10 * Real.exp Θ * Real.exp L * Real.exp H + 1))
        ≤ Real.exp L * (Real.exp (2 * r') * Real.exp L * Real.exp L ^ 10 *
          (Real.exp L * (Real.exp Θ * Real.exp L * Real.exp H))) := by gcongr
      _ = Real.exp (2 * r' + Θ + H + 14 * L) := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ Real.exp U := Real.exp_le_exp.mpr (by linarith)
  have max_coefficient_norm : 4 * (q * Real.exp L ^ 10) ≤ Real.exp U := by
    calc 4 * (q * Real.exp L ^ 10) ≤ Real.exp L * (Real.exp z * Real.exp L ^ 10) := by gcongr
      _ = Real.exp (z + 11 * L) := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ Real.exp U := Real.exp_le_exp.mpr (by nlinarith)
  have galois_descent_main_group_action_analytic_chart_data : (4 : ℝ) ≤ Real.exp U := le_trans h_log_pos_5 (Real.exp_le_exp.mpr (by nlinarith))
  have h_analytic_2 : (0 : ℝ) ≤ 4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * Q₀ + q * Real.exp L ^ 10 := by positivity
  have nat_ceil_bound := Nat.le_ceil (4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * Q₀ + q * Real.exp L ^ 10)
  have h_ceil_lt_5 := Nat.ceil_lt_add_one h_analytic_2
  set integral_fixed_point_structure : ℕ := ⌈4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * Q₀ + q * Real.exp L ^ 10⌉₊ with bounded_section_degree
  have h_product_pos_2 : 0 < 4 ^ r' * ((r' : ℝ) + 1) * Real.exp L ^ 10 * Q₀ := mul_pos hA q0_pos
  have h_integral_pos : (0 : ℝ) < integral_fixed_point_structure := by linarith
  refine ⟨Q₀, integral_fixed_point_structure, by exact_mod_cast q0_pos, by exact_mod_cast h_integral_pos, by linarith, ?_, by linarith,
    by linarith, ?_⟩
  · calc 10 * Y ^ n * Real.exp L ≤ 10 * Real.exp Θ * Real.exp L := by gcongr
      _ = (Real.exp H)⁻¹ * (10 * Real.exp Θ * Real.exp L * Real.exp H) := by
        rw [inv_mul_eq_div, eq_div_iff (Real.exp_pos H).ne']
      _ ≤ τ * Q₀ := mul_le_mul hτ (by linarith) h_pow_pos_3.le (le_trans (by positivity) hτ)
  · rw [Real.log_le_iff_le_exp h_integral_pos]
    linarith

theorem exists_intermediate_moduli {c : ℕ} (hc : 4000 ≤ c) {Θ : ℝ} {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ}
    {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ} {z lo U h_real_value US zc δ δ₁ o e Λ : ℝ}
    (hN : large_params_struct h η β r k₀) (hR : main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc δ δ₁ o e Λ)
    {q M : ℕ} (hq : Real.log q ≤ z) (hz : 1 ≤ z) (hM1 : 1 ≤ M)
    (hM : Real.log M ≤ U - 20 * Real.log sc.T - 2 * ceiling_step_count β r) :
    ∃ Q₀ integral_fixed_point_structure : ℕ, 0 < Q₀ ∧ 0 < integral_fixed_point_structure ∧ (M : ℝ) * sc.T ^ 4 ≤ Q₀ ∧ 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₀ ∧
      4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * (Q₀ : ℝ) ≤ integral_fixed_point_structure ∧ (q : ℝ) * sc.T ^ 10 ≤ integral_fixed_point_structure ∧
      Real.log integral_fixed_point_structure ≤ U := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have h_s_ge_ten : (10 : ℝ) ≤ sc.T ^ (1 / 4000 : ℝ) := by
    have h1 : (10 : ℝ) ^ (4000 : ℕ) ≤ sc.T :=
      le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hR.env.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
    have h2 : ((10 : ℝ) ^ (4000 : ℕ)) ^ (1 / 4000 : ℝ) = 10 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    calc (10 : ℝ) = ((10 : ℝ) ^ (4000 : ℕ)) ^ (1 / 4000 : ℝ) := h2.symm
      _ ≤ sc.T ^ (1 / 4000 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hS2 : sc.T ^ (1 / 2000 : ℝ) = (sc.T ^ (1 / 4000 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hST : (sc.T ^ (1 / 4000 : ℝ)) ^ 2 ≤ sc.T := by
    rw [← hS2]
    calc sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_cast_nonneg_4 : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) hR.ceiling_step_bound
  have log_sum_height_bound : Θ ≤ sc.T ^ (1 / 4000 : ℝ) := by
    rcases le_or_gt Θ 1 with h1 | h1
    · linarith
    · have h2 : Θ ^ (4000 : ℕ) ≤ sc.T := le_trans (pow_le_pow_right₀ h1.le hc) hR.env.theta_power_bound_5
      have h3 : (Θ ^ (4000 : ℕ)) ^ (1 / 4000 : ℝ) = Θ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h_cast_nonneg_4]; norm_num
      calc Θ = (Θ ^ (4000 : ℕ)) ^ (1 / 4000 : ℝ) := h3.symm
        _ ≤ sc.T ^ (1 / 4000 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
  have hh : 1 ≤ h := le_trans (one_le_pow₀ analytic_approx) hR.env.t_upper_bound
  have hU : z + 20 * Real.log sc.T + (sc.T ^ (1 / 4000 : ℝ)) ^ 2 ≤ U := by
    rw [← hS2]; exact hR.U_at_least_100
  exact existence_auxiliary_integers sc.sc_T_lower_bound h_s_ge_ten hST (le_trans hR.ceiling_step_bound log_sum_height_bound) h_cast_nonneg_4 log_sum_height_bound hR.base_log_h_leq_log_hT hh hU hz
    (Nat.cast_nonneg _) hq (by exact_mod_cast hM1) hM hR.env.h_inv_le_tau hR.env.h_log_bound_137 sc.n_at_least_one

end spectral_character_approximation.main_sieve_estimate.weighted_indicator_approximation
