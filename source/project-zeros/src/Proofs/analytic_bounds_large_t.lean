module

public import Mathlib

@[expose] public section

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.sieve_iteration_core.analytic_bounds_large_parameters

theorem analytic_bounds_for_large_T {T h Θ N z D ε δ o U : ℝ} {n M c : ℕ} (hc : 20000 ≤ c) (hT : (100 : ℝ) ^ c ≤ T)
    (hΘ : 100 ≤ Θ) (h_scaled_bound_le_threshold : Θ ^ c ≤ T) (hh : T ^ c ≤ h) (hN1 : 1 ≤ N) (h_meet_step : N ≤ T ^ (1 / 2000 : ℝ))
    (hM : (M : ℝ) ≤ Θ) (log_bound_16 : Real.log T ≤ Θ) (hz : z ≤ Θ) (hn : (n : ℝ) ≤ 2 * T ^ (1 / (c : ℝ)))
    (hD : 0 ≤ D) (h_nonneg_product_15 : N * D ≤ h * T / 2) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4) (ho : 0 ≤ o)
    (ho' : o ≤ T ^ (-(6 / 10 : ℝ))) (hδ : 0 ≤ δ) (hU : T ^ (1 / 1000 : ℝ) / 10 ≤ U) :
    (0 ≤ o + T ^ (-(19 / 20 : ℝ)) ∧ o + T ^ (-(19 / 20 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧
        0 ≤ 2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) ∧ 2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ 1 ∧
        0 ≤ 2 * δ + T ^ (-((1 / 3 : ℝ) ^ 5)) ∧ N * D ≤ h * T) ∧
      (1 ≤ Θ ^ 5 * Real.sqrt N ∧ Θ ^ 5 * Real.sqrt N ≤ T ∧ 0 ≤ N * D + h ∧ N * D + h ≤ h * T ∧
        0 ≤ Real.sqrt N * (o + T ^ (-(19 / 20 : ℝ))) + 1 / T ∧
        Real.sqrt N * (o + T ^ (-(19 / 20 : ℝ))) + 1 / T ≤ ((2 * Θ) ^ 10)⁻¹ ∧
        0 ≤ 2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6)) ∧
        2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ 1) ∧
      2 * (Θ ^ 5 * Real.sqrt N) + (2 * Θ) ^ 11 * Real.sqrt ((M : ℝ) * N) * Real.log T ≤ T ∧ 1 ≤ h * T ∧
      (Real.sqrt N * (o + T ^ (-(19 / 20 : ℝ))) + 1 / T) + 2 / T + 2 * (1 / T) ≤
        Real.sqrt N * o + T ^ (-(9 / 10 : ℝ)) ∧
      z + 2 * n * Real.log 2 ≤ U - 20 * Real.log T ∧ 0 ≤ Real.log T := by
  have analytic_approx : 1 ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le one_pos analytic_approx
  obtain ⟨u, h_u_exists_2⟩ : ∃ u : ℝ, u = T ^ (1 / 20000 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := h_u_exists_2 ▸ Real.rpow_pos_of_pos valuation_subring_integral _
  have power_expansion_eq : ∀ (k : ℕ) (r : ℝ), r = k / 20000 → T ^ r = u ^ k := by
    intro k r hr
    rw [show r = (1 / 20000 : ℝ) * (k : ℝ) by rw [hr]; ring, Real.rpow_mul valuation_subring_integral.le, ← h_u_exists_2,
      Real.rpow_natCast]
  have power_inverse_formula : ∀ (k : ℕ) (r : ℝ), r = k / 20000 → T ^ (-r) = (u ^ k)⁻¹ := by
    intro k r hr
    rw [Real.rpow_neg valuation_subring_integral.le, power_expansion_eq k r hr]
  have h_mem_filter : T = u ^ 20000 := by
    have h := power_expansion_eq 20000 1 (by norm_num)
    rwa [Real.rpow_one] at h
  have h_pow_le_pow_56 : 100 ≤ u := by
    have h1 : (100 : ℝ) ^ 20000 ≤ u ^ 20000 := by
      rw [← h_mem_filter]
      exact le_trans (pow_le_pow_right₀ (by norm_num) hc) hT
    exact (pow_le_pow_iff_left₀ (by norm_num) hu0.le (by norm_num)).mp h1
  have hu1 : 1 ≤ u := by linarith
  have h_defect_lower_bound : 1 ≤ Θ := by linarith
  have hensel_iteration_witness : Θ ≤ u := by
    have h1 : Θ ^ 20000 ≤ u ^ 20000 := by
      rw [← h_mem_filter]
      exact le_trans (pow_le_pow_right₀ h_defect_lower_bound hc) h_scaled_bound_le_threshold
    exact (pow_le_pow_iff_left₀ (by linarith) hu0.le (by norm_num)).mp h1
  have h_nu_in_lattice : N ≤ u ^ 10 := by
    rw [power_expansion_eq 10 (1 / 2000) (by norm_num)] at h_meet_step
    exact h_meet_step
  have map_cast_mul : u ^ 20 / 10 ≤ U := by
    rw [power_expansion_eq 20 (1 / 1000) (by norm_num)] at hU
    exact hU
  have hcu : T ^ (1 / (c : ℝ)) ≤ u := by
    rw [h_u_exists_2]
    apply Real.rpow_le_rpow_of_exponent_le analytic_approx
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hc)
  have hn2 : (n : ℝ) ≤ 2 * u := le_trans hn (by linarith)
  have step_bound_2 : Real.sqrt N ≤ u ^ 5 := by
    calc Real.sqrt N ≤ Real.sqrt ((u ^ 5) ^ 2) :=
          Real.sqrt_le_sqrt (le_trans h_nu_in_lattice (le_of_eq (by ring)))
      _ = u ^ 5 := Real.sqrt_sq (pow_nonneg hu0.le 5)
  have sqrt_one_le : 1 ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt hN1
  have h_log_abs_norm : 0 ≤ Real.log T := Real.log_nonneg analytic_approx
  have hp : ∀ k : ℕ, 0 ≤ (u ^ k)⁻¹ := fun k => inv_nonneg.mpr (pow_nonneg hu0.le k)
  have reduce_polynomial_identity_to_S : ∀ a b : ℕ, a < b → (u ^ b)⁻¹ * 100 ≤ (u ^ a)⁻¹ := by
    intro a b hab
    obtain ⟨d, rfl⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
    have hd : 100 ≤ u ^ (d + 1) := le_trans h_pow_le_pow_56 (le_self_pow₀ hu1 (Nat.succ_ne_zero d))
    have moller_character_formula : 0 < u ^ (d + 1) := pow_pos hu0 _
    rw [pow_add, mul_inv]
    have h1 : (u ^ (d + 1))⁻¹ * 100 ≤ 1 := by
      rw [inv_mul_le_iff₀ moller_character_formula]
      linarith
    calc (u ^ a)⁻¹ * (u ^ (d + 1))⁻¹ * 100 = (u ^ a)⁻¹ * ((u ^ (d + 1))⁻¹ * 100) := by ring
      _ ≤ (u ^ a)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (hp a)
      _ = (u ^ a)⁻¹ := mul_one _
  have h_pow_inv_eq_2 : ∀ a b k : ℕ, a + b = k → u ^ a * (u ^ k)⁻¹ = (u ^ b)⁻¹ := by
    intro a b k h
    subst h
    rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hu0.ne'), one_mul]
  have h_j_bound_2 : ∀ r : ℝ, 1 / 20000 ≤ r → T ^ (-r) ≤ 1 / 100 := by
    intro r hr
    have h1 : 100 ≤ T ^ r :=
      le_trans h_pow_le_pow_56 (by rw [h_u_exists_2]; exact Real.rpow_le_rpow_of_exponent_le analytic_approx hr)
    rw [Real.rpow_neg valuation_subring_integral.le, one_div]
    exact inv_anti₀ (by norm_num) h1
  have finrank_pos_4 : ∀ r : ℝ, 0 ≤ T ^ r := fun r => Real.rpow_nonneg valuation_subring_integral.le r
  have h0 : 0 ≤ h := le_trans (pow_nonneg valuation_subring_integral.le c) hh
  have hu_basis : u ≤ T := by
    rw [h_mem_filter]
    exact le_self_pow₀ hu1 (by norm_num)
  have h_reindex_eq : 1 / T = (u ^ 20000)⁻¹ := by rw [h_mem_filter, one_div]
  have h_inner_product_bound_7 : Θ ^ 5 * Real.sqrt N ≤ u ^ 10 := by
    calc Θ ^ 5 * Real.sqrt N ≤ u ^ 5 * u ^ 5 :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) hensel_iteration_witness 5) step_bound_2 (Real.sqrt_nonneg _) (pow_nonneg hu0.le 5)
      _ = u ^ 10 := by ring
  have ten_le_theta_pow : u ^ 10 ≤ T := by
    rw [h_mem_filter]
    exact pow_le_pow_right₀ hu1 (by norm_num)
  have hu2 : 10000 ≤ u ^ 2 := by nlinarith
  rw [power_inverse_formula 12000 (6 / 10) (by norm_num)] at ho'
  rw [power_inverse_formula 19000 (19 / 20) (by norm_num), power_inverse_formula 10000 (1 / 2) (by norm_num),
    power_inverse_formula 18000 (9 / 10) (by norm_num)]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, h_log_abs_norm⟩
  · exact add_nonneg ho (hp _)
  · have := reduce_polynomial_identity_to_S 10000 12000 (by norm_num)
    have := reduce_polynomial_identity_to_S 10000 19000 (by norm_num)
    linarith [hp 19000, hp 12000]
  · exact add_nonneg (by linarith) (finrank_pos_4 _)
  · have := h_j_bound_2 ((1 / 3 : ℝ) ^ 5) (by norm_num)
    linarith
  · exact add_nonneg (by linarith) (finrank_pos_4 _)
  · nlinarith [mul_nonneg h0 valuation_subring_integral.le]
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_defect_lower_bound) sqrt_one_le
  · linarith
  · exact add_nonneg (mul_nonneg (by linarith) hD) h0
  · nlinarith [mul_nonneg h0 (sub_nonneg.mpr (le_trans (by norm_num : (2 : ℝ) ≤ 100) (le_trans h_pow_le_pow_56 hu_basis)))]
  · exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg ho (hp _))) (by rw [h_reindex_eq]; exact hp _)
  · have hsum : o + (u ^ 19000)⁻¹ ≤ 2 * (u ^ 12000)⁻¹ := by
      have := reduce_polynomial_identity_to_S 12000 19000 (by norm_num)
      linarith [hp 19000]
    have hs1 : Real.sqrt N * (o + (u ^ 19000)⁻¹) ≤ u ^ 5 * (2 * (u ^ 12000)⁻¹) :=
      mul_le_mul step_bound_2 hsum (add_nonneg ho (hp _)) (pow_nonneg hu0.le 5)
    have e1 := h_pow_inv_eq_2 5 11995 12000 (by norm_num)
    have hle : (2 * Θ) ^ 10 ≤ 1024 * u ^ 10 := by
      calc (2 * Θ) ^ 10 ≤ (2 * u) ^ 10 := pow_le_pow_left₀ (by linarith) (by linarith) 10
        _ = 1024 * u ^ 10 := by ring
    have h_theta_ge_ten : (1024 * u ^ 10)⁻¹ ≤ ((2 * Θ) ^ 10)⁻¹ := inv_anti₀ (pow_pos (by linarith) 10) hle
    have e2 : (1024 * u ^ 10)⁻¹ = 1024⁻¹ * (u ^ 10)⁻¹ := mul_inv _ _
    have s1 := reduce_polynomial_identity_to_S 10 11994 (by norm_num)
    have s2 := reduce_polynomial_identity_to_S 11994 11995 (by norm_num)
    have main_theorem_chain_2_main_implication_chains := reduce_polynomial_identity_to_S 10 19999 (by norm_num)
    have main_theorem_chain_3_main_implication_chains := reduce_polynomial_identity_to_S 19999 20000 (by norm_num)
    rw [h_reindex_eq]
    have eval_rename_sum_inr_eq_aeval_map : u ^ 5 * (2 * (u ^ 12000)⁻¹) = 2 * (u ^ 5 * (u ^ 12000)⁻¹) := by ring
    linarith [hp 11995, hp 20000, hp 10]
  · exact add_nonneg (add_nonneg (by linarith) (finrank_pos_4 _)) (finrank_pos_4 _)
  · have := h_j_bound_2 ((1 / 3 : ℝ) ^ 5) (by norm_num)
    have := h_j_bound_2 ((1 / 3 : ℝ) ^ 6) (by norm_num)
    linarith
  · have hA : (2 * Θ) ^ 11 ≤ 2048 * u ^ 11 := by
      calc (2 * Θ) ^ 11 ≤ (2 * u) ^ 11 := pow_le_pow_left₀ (by linarith) (by linarith) 11
        _ = 2048 * u ^ 11 := by ring
    have hM' : (M : ℝ) ≤ u := le_trans hM hensel_iteration_witness
    have hMN : (M : ℝ) * N ≤ (u ^ 6) ^ 2 := by
      calc (M : ℝ) * N ≤ u * u ^ 10 := mul_le_mul hM' h_nu_in_lattice (by linarith) hu0.le
        _ = u ^ 11 := by ring
        _ ≤ u ^ 12 := pow_le_pow_right₀ hu1 (by norm_num)
        _ = (u ^ 6) ^ 2 := by ring
    have hB : Real.sqrt ((M : ℝ) * N) ≤ u ^ 6 := by
      calc Real.sqrt ((M : ℝ) * N) ≤ Real.sqrt ((u ^ 6) ^ 2) := Real.sqrt_le_sqrt hMN
        _ = u ^ 6 := Real.sqrt_sq (pow_nonneg hu0.le 6)
    have hC : Real.log T ≤ u := le_trans log_bound_16 hensel_iteration_witness
    have h_support_finite_6 : (2 * Θ) ^ 11 * Real.sqrt ((M : ℝ) * N) * Real.log T ≤ 2048 * u ^ 11 * u ^ 6 * u :=
      mul_le_mul (mul_le_mul hA hB (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hu0.le 11)))
        hC h_log_abs_norm (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu0.le 11)) (pow_nonneg hu0.le 6))
    have h_div_rewrite_3 : 2048 * u ^ 11 * u ^ 6 * u = 2048 * u ^ 18 := by ring
    have pow_le_pow_13 : u ^ 10 ≤ u ^ 18 := pow_le_pow_right₀ hu1 (by norm_num)
    have h_pow_ineq_7 : 10000 * u ^ 18 ≤ u ^ 20 := by
      calc 10000 * u ^ 18 ≤ u ^ 2 * u ^ 18 := mul_le_mul_of_nonneg_right hu2 (pow_nonneg hu0.le _)
        _ = u ^ 20 := by ring
    have u_pow_le_t : u ^ 20 ≤ T := by
      rw [h_mem_filter]
      exact pow_le_pow_right₀ hu1 (by norm_num)
    linarith [pow_nonneg hu0.le 18]
  · exact one_le_mul_of_one_le_of_one_le (le_trans (one_le_pow₀ analytic_approx) hh) analytic_approx
  · have poly_sum_expr : Real.sqrt N * (u ^ 19000)⁻¹ ≤ u ^ 5 * (u ^ 19000)⁻¹ :=
      mul_le_mul_of_nonneg_right step_bound_2 (hp _)
    have e1 := h_pow_inv_eq_2 5 18995 19000 (by norm_num)
    have s1 := reduce_polynomial_identity_to_S 18000 18995 (by norm_num)
    have s2 := reduce_polynomial_identity_to_S 18000 20000 (by norm_num)
    have h_ramsey_bound : 2 / T = 2 * (u ^ 20000)⁻¹ := by rw [h_mem_filter]; ring
    have ex : Real.sqrt N * (o + (u ^ 19000)⁻¹) = Real.sqrt N * o + Real.sqrt N * (u ^ 19000)⁻¹ := by ring
    rw [h_reindex_eq, h_ramsey_bound, ex]
    linarith [hp 18995, hp 20000]
  · have h_locally_noetherian : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have log_two_nonneg_3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hnl : (n : ℝ) * Real.log 2 ≤ 2 * u * 1 := mul_le_mul hn2 h_locally_noetherian log_two_nonneg_3 (by linarith)
    have term_polhwa : 250 ≤ u ^ 19 := by
      have : u ^ 2 ≤ u ^ 19 := pow_le_pow_right₀ hu1 (by norm_num)
      linarith
    have u_lower_bound_2 : 250 * u ≤ u ^ 20 := by
      calc 250 * u ≤ u ^ 19 * u := mul_le_mul_of_nonneg_right term_polhwa hu0.le
        _ = u ^ 20 := by ring
    have hC : Real.log T ≤ u := le_trans log_bound_16 hensel_iteration_witness
    linarith

end spectral_character_approximation.sieve_construction_estimates.sieve_iteration_core.analytic_bounds_large_parameters
