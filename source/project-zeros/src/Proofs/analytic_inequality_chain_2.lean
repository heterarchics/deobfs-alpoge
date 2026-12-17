module

public import Mathlib

@[expose] public section

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.sieve_iteration_core.analytic_bounds_large_parameters

theorem main_inequality_chain_analytic_bounds_large_parameters {T h Θ N z D ε S C : ℝ} {n M c c₀ : ℕ} (hc : 20000 ≤ c) (hc₀ : 2 * c₀ + 1 ≤ c)
    (hT : (100 : ℝ) ^ c ≤ T) (hΘ : 100 ≤ Θ) (h_scaled_bound_le_threshold : Θ ^ c ≤ T) (hh : T ^ c ≤ h)
    (hN1 : 1 ≤ N) (h_meet_step : N ≤ T ^ (1 / 2000 : ℝ)) (hM1 : 1 ≤ (M : ℝ)) (hM : (M : ℝ) ≤ Θ)
    (coordinate_satisfies_H : Real.log 2 ≤ z) (hz : z ≤ Θ) (hn : (n : ℝ) ≤ 2 * T ^ (1 / (c : ℝ)))
    (supported_by_k_3 : c * Real.log (h * T) ≤ n) (hD : 0 ≤ D) (h_nonneg_product_15 : N * D ≤ h * T / 2) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4)
    (hS : 0 ≤ S) (hSM : S ≤ M * n) (hC : 70 ≤ C) :
    (N * D + h) - N * (h * S * (z - 5 * n * Real.log 2 - (2 * c₀ + 1) * Real.log (h * T))) +
        (M : ℝ) * N * h * (20 * (2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * n * z ^ 2 + 10 / z)
        ≤ (h * T) ^ 2 / 10 ^ 9 ∧
      (N * D + h) - N * (h * S * (z - 5 * n * Real.log 2 - (2 * c₀ + 1) * Real.log (h * T))) +
        (M : ℝ) * N * h * (20 * (2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * n * z ^ 2 + 10 / z) +
        T ^ 6 * Real.log ((h * T) ^ 2) ≤ N * D - N * h * S * z + C * h * M * N * (n ^ 2 + ε * n * z ^ 2 + 1) := by
  have hc0 : (20000 : ℝ) ≤ c := by exact_mod_cast hc
  have lam_ge_hundred : (100 : ℝ) ^ (20000 : ℕ) ≤ T := le_trans (pow_le_pow_right₀ (by norm_num) hc) hT
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) lam_ge_hundred
  have valuation_subring_integral : (0 : ℝ) < T := lt_of_lt_of_le zero_lt_one analytic_approx
  set s : ℝ := T ^ ((20000 : ℝ)⁻¹) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg valuation_subring_integral.le _
  have h_mul_le_26 : s ^ (20000 : ℕ) = T := by
    simpa only [Nat.cast_ofNat] using Real.rpow_inv_natCast_pow valuation_subring_integral.le (n := 20000) (by norm_num)
  have s_lt_r_bound : 100 ≤ s := by
    have e : ((100 : ℝ) ^ (20000 : ℕ)) ^ ((20000 : ℝ)⁻¹) = 100 := by
      simpa only [Nat.cast_ofNat] using Real.pow_rpow_inv_natCast (by norm_num : (0 : ℝ) ≤ 100) (n := 20000) (by norm_num)
    have := Real.rpow_le_rpow (by positivity) lam_ge_hundred (by norm_num : (0 : ℝ) ≤ (20000 : ℝ)⁻¹)
    rwa [e] at this
  clear lam_ge_hundred
  have hs1 : 1 ≤ s := by linarith
  have hcpos : (0 : ℝ) < c := by linarith
  have hu : T ^ (1 / (c : ℝ)) ≤ s :=
    Real.rpow_le_rpow_of_exponent_le analytic_approx (by rw [one_div]; exact inv_anti₀ (by norm_num) hc0)
  have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
  have h_tensor_nonzero : c ≠ 0 := by omega
  have h_split_surjective : Θ ≤ s := by
    have e := Real.pow_rpow_inv_natCast h_cast_nonneg_4 h_tensor_nonzero
    have h' := Real.rpow_le_rpow (pow_nonneg h_cast_nonneg_4 c) h_scaled_bound_le_threshold (inv_nonneg.2 hcpos.le)
    rw [e] at h'
    exact h'.trans (by rw [← one_div]; exact hu)
  have hn2 : (n : ℝ) ≤ 2 * s := hn.trans (by linarith)
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hMs : (M : ℝ) ≤ s := hM.trans h_split_surjective
  have norm_nonneg_z : 0 < z := lt_of_lt_of_le (Real.log_pos (by norm_num)) coordinate_satisfies_H
  have hzs : z ≤ s := hz.trans h_split_surjective
  have h_family_bound : N ≤ s ^ 10 := by
    have e : T ^ (1 / 2000 : ℝ) = s ^ (10 : ℕ) := by
      rw [hs, ← Real.rpow_mul_natCast valuation_subring_integral.le]; norm_num
    rw [e] at h_meet_step; exact h_meet_step
  have wr_first : s ^ 15 ≤ T := by rw [← h_mul_le_26]; exact pow_le_pow_right₀ hs1 (by norm_num)
  have h_t_lower_bound_7 : 114 * s ^ 14 ≤ T := by
    have iterate_height_bound : s ^ 16 ≤ T := by rw [← h_mul_le_26]; exact pow_le_pow_right₀ hs1 (by norm_num)
    have e : s ^ 16 = s ^ 2 * s ^ 14 := by ring
    have e2 : s ^ 2 = s * s := by ring
    have h2 : (100 : ℝ) * 100 ≤ s * s := mul_le_mul s_lt_r_bound s_lt_r_bound (by norm_num) hs0
    have := mul_le_mul_of_nonneg_right (show (10000 : ℝ) ≤ s ^ 2 by linarith) (pow_nonneg hs0 14)
    linarith [pow_nonneg hs0 14]
  have h_t_sq_ge_9 : (10 : ℝ) ^ 9 ≤ T := by
    have h5 : (100 : ℝ) ^ 5 ≤ s ^ 5 := pow_le_pow_left₀ (by norm_num) s_lt_r_bound 5
    have h_rank_bound : s ^ 5 ≤ T := by rw [← h_mul_le_26]; exact pow_le_pow_right₀ hs1 (by norm_num)
    norm_num at h5; linarith
  have h_bound_88 : 4 * s ≤ T := by
    have : s ^ 2 ≤ T := by rw [← h_mul_le_26]; exact pow_le_pow_right₀ hs1 (by norm_num)
    have e : s * s = s ^ 2 := by ring
    have := mul_le_mul_of_nonneg_right s_lt_r_bound hs0
    linarith
  have h_continuous_3 : (1 : ℝ) ≤ T ^ c := one_le_pow₀ analytic_approx
  have norm_le_one_2 : 1 ≤ h := h_continuous_3.trans hh
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := by linarith
  have aw_sq_bound : T ^ 7 ≤ h := (pow_le_pow_right₀ analytic_approx (by omega)).trans hh
  have one_le_ht : 1 ≤ h * T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
  have l_pos : 0 ≤ Real.log (h * T) := Real.log_nonneg one_le_ht
  have hc1 : (1 : ℝ) ≤ c := by linarith
  have struct_factor_bound_def : Real.log (h * T) ≤ n := le_trans (le_mul_of_one_le_left l_pos hc1) supported_by_k_3
  have h_deriv_bound_4 : ((2 * c₀ + 1 : ℕ) : ℝ) ≤ c := by exact_mod_cast hc₀
  push_cast at h_deriv_bound_4
  have h_pair_monotone : (2 * c₀ + 1 : ℝ) * Real.log (h * T) ≤ n :=
    le_trans (mul_le_mul_of_nonneg_right h_deriv_bound_4 l_pos) supported_by_k_3
  have h_log_two_nonneg : Real.log ((h * T) ^ 2) = 2 * Real.log (h * T) := by rw [Real.log_pow]; push_cast; ring
  have h_log_bound_139 : T ^ 6 * Real.log ((h * T) ^ 2) ≤ h := by
    rw [h_log_two_nonneg]
    have h1 : T ^ 6 * (2 * Real.log (h * T)) ≤ T ^ 6 * T := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    have h2 : T ^ 6 * T = T ^ 7 := by ring
    linarith
  have choice_q_H_pi_bound : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have order_preserved : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 5 * n * Real.log 2 + (2 * c₀ + 1) * Real.log (h * T) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    have : (0 : ℝ) ≤ 2 * c₀ + 1 := by positivity
    have := mul_nonneg this l_pos
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) quadratic_form_real_part_nonnegativity) (by linarith : (0 : ℝ) ≤ Real.log 2)
    rw [hP]; linarith
  have lam_pow_bound : P ≤ 5 * n := by
    have e : 5 * (n : ℝ) * Real.log 2 = (n : ℝ) * (5 * Real.log 2) := by ring
    have := mul_le_mul_of_nonneg_left (show 5 * Real.log 2 ≤ 4 by linarith) quadratic_form_real_part_nonnegativity
    rw [hP]; linarith
  have h_gauss_sum_ne_zero : 0 ≤ (M : ℝ) * N := by positivity
  have hB : N * h * S * P ≤ 5 * (M * N * h * n ^ 2) := by
    have e1 : S * P ≤ (M * n) * (5 * n) := mul_le_mul hSM lam_pow_bound hP0 (by positivity)
    have e2 : N * h * (S * P) ≤ N * h * ((M * n) * (5 * n)) := mul_le_mul_of_nonneg_left e1 (by positivity)
    ring_nf at e2 ⊢; linarith
  have h_e_sq_le_iterate : T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) :=
    Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_approx_bound_15 : T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ (s ^ 27)⁻¹ := by
    calc T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ T ^ ((20000 : ℝ)⁻¹ * (-27)) :=
          Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = (s ^ 27)⁻¹ := by rw [Real.rpow_mul valuation_subring_integral.le, ← hs, Real.rpow_neg hs0]; simp
  have h_scaled_lambda_le : 0 ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_nonneg valuation_subring_integral.le _
  have scaled_lambda_ge_one : 0 ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) := Real.rpow_nonneg valuation_subring_integral.le _
  have hnz : (n : ℝ) * z ^ 2 ≤ 2 * s ^ 3 := by
    have : z ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ norm_nonneg_z.le hzs 2
    have := mul_le_mul hn2 this (by positivity) (by positivity)
    have e : 2 * s * s ^ 2 = 2 * s ^ 3 := by ring
    linarith
  have h_gen_preserved : 0 ≤ (n : ℝ) * z ^ 2 := by positivity
  have h80 : 80 * s ^ 3 ≤ s ^ 27 := by
    have h_sq_le_pow4 : 100 ≤ s ^ 24 := le_trans s_lt_r_bound (le_self_pow₀ hs1 (by norm_num))
    have e : s ^ 27 = s ^ 3 * s ^ 24 := by ring
    have := mul_le_mul_of_nonneg_left h_sq_le_pow4 (pow_nonneg hs0 3)
    linarith [pow_nonneg hs0 3]
  have h_j_bound_2 : 20 * (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * (n * z ^ 2) ≤ 1 := by
    have h_s_pow_27_le_a_sq_s_pow_30 : 0 < s ^ 27 := by positivity
    have a1 : 20 * (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) ≤ 40 * (s ^ 27)⁻¹ := by linarith
    have a2 := mul_le_mul a1 hnz h_gen_preserved (by positivity)
    have a3 : 40 * (s ^ 27)⁻¹ * (2 * s ^ 3) = 80 * s ^ 3 / s ^ 27 := by field_simp; ring
    have a_le_t_minus_invR_times_J_with_Q : 80 * s ^ 3 / s ^ 27 ≤ 1 := (div_le_one h_s_pow_27_le_a_sq_s_pow_30).2 h80
    linarith
  have h_not_in_v : 10 / z ≤ 15 := by rw [div_le_iff₀ norm_nonneg_z]; linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 20 * (2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * n * z ^ 2 + 10 / z :=
    ⟨_, rfl⟩
  have hA' : A ≤ 40 * ε * (n * z ^ 2) + 16 := by
    have : A = 40 * ε * (n * z ^ 2) + 20 * (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * (n * z ^ 2) + 10 / z := by
      rw [hA]; ring
    linarith
  have hK0 : 0 ≤ (M : ℝ) * N * h := by positivity
  have hKA : (M : ℝ) * N * h * A ≤ (M : ℝ) * N * h * (40 * ε * (n * z ^ 2) + 16) := mul_le_mul_of_nonneg_left hA' hK0
  have h_ne_zero_2 : h ≤ (M : ℝ) * N * h := by
    have := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hM1 hN1) height_bound_with_discriminant_height_and_lattice_definitions.le
    linarith
  have exp_nilpotent_intertiner : (N * D + h) - N * (h * S * (z - 5 * n * Real.log 2 - (2 * c₀ + 1) * Real.log (h * T))) +
      (M : ℝ) * N * h * (20 * (2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * n * z ^ 2 + 10 / z) =
        N * D - N * h * S * z + h + N * h * S * P + (M : ℝ) * N * h * A := by
    rw [hP, hA]; ring
  constructor
  · rw [exp_nilpotent_intertiner]
    have opaque_X_property_from_group_data : 5 * (n : ℝ) ^ 2 + 10 * (n * z ^ 2) + 17 ≤ 57 * s ^ 3 := by
      have : (n : ℝ) ^ 2 ≤ 4 * s ^ 2 := by
        have := pow_le_pow_left₀ quadratic_form_real_part_nonnegativity hn2 2
        have e : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
        linarith
      have : s ^ 2 ≤ s ^ 3 := pow_le_pow_right₀ hs1 (by norm_num)
      have : (1 : ℝ) ≤ s ^ 3 := one_le_pow₀ hs1
      linarith
    have hMN : (M : ℝ) * N ≤ s * s ^ 10 := mul_le_mul hMs h_family_bound (by linarith) hs0
    have h_analytic_closure : 0 ≤ 5 * (n : ℝ) ^ 2 + 10 * (n * z ^ 2) + 17 := by positivity
    have H_product_rule : (M : ℝ) * N * (5 * n ^ 2 + 10 * (n * z ^ 2) + 17) ≤ (s * s ^ 10) * (57 * s ^ 3) :=
      mul_le_mul hMN opaque_X_property_from_group_data h_analytic_closure (by positivity)
    have h_dual_compatibility : (M : ℝ) * N * (5 * n ^ 2 + 10 * (n * z ^ 2) + 17) ≤ T / 2 := by
      have : (s * s ^ 10) * (57 * s ^ 3) = 57 * s ^ 14 := by ring
      linarith
    have h_product_nonneg_4 := mul_le_mul_of_nonneg_left h_dual_compatibility height_bound_with_discriminant_height_and_lattice_definitions.le
    have eps_bound : ε * (n * z ^ 2) ≤ 1 / 4 * (n * z ^ 2) := mul_le_mul_of_nonneg_right hε' h_gen_preserved
    have h_intro_43 : 0 ≤ N * h * S * z := by positivity
    have h_mem_t : h * T ≤ (h * T) ^ 2 / 10 ^ 9 := by
      rw [le_div_iff₀ (by norm_num), sq]
      exact mul_le_mul_of_nonneg_left (le_trans h_t_sq_ge_9 (le_mul_of_one_le_left valuation_subring_integral.le norm_le_one_2)) (by positivity)
    have h_algebra_map : (M : ℝ) * N * h * (ε * (n * z ^ 2)) ≤ (M : ℝ) * N * h * (1 / 4 * (n * z ^ 2)) :=
      mul_le_mul_of_nonneg_left eps_bound hK0
    ring_nf at h_nonneg_product_15 h_intro_43 hB hKA h_algebra_map h_ne_zero_2 h_product_nonneg_4 h_mem_t ⊢
    linarith
  · rw [exp_nilpotent_intertiner]
    have h_log_height_nonneg_4 : 0 ≤ (n : ℝ) ^ 2 + ε * n * z ^ 2 + 1 := by positivity
    have hCK : 70 * (h * M * N * (n ^ 2 + ε * n * z ^ 2 + 1)) ≤ C * (h * M * N * (n ^ 2 + ε * n * z ^ 2 + 1)) :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    have hK1 : (M : ℝ) * N * h * (n ^ 2) ≥ 0 := by positivity
    have hK2 : (M : ℝ) * N * h * (ε * (n * z ^ 2)) ≥ 0 := by positivity
    ring_nf at h_log_bound_139 hB hKA h_ne_zero_2 hCK hK1 hK2 hK0 ⊢
    linarith

end spectral_character_approximation.sieve_construction_estimates.sieve_iteration_core.analytic_bounds_large_parameters
