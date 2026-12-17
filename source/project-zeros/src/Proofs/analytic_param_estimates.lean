module

public import Mathlib

@[expose] public section

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.sieve_iteration_core.analytic_bounds_large_parameters

private theorem linear_inequality_auxiliary {x E e A B s C : ℝ} (hx : 0 ≤ x) (hE : 0 ≤ E) (hA : A ≤ s * B)
    (hB : 0 ≤ B) (hs : 0 ≤ s) (h_witness_2 : s * E ≤ e) (hC : 2 * s ≤ C) :
    (2 * x + E) * A ≤ (C * x + e) * B := by
  calc (2 * x + E) * A ≤ (2 * x + E) * (s * B) := mul_le_mul_of_nonneg_left hA (by positivity)
    _ = (2 * s * x + s * E) * B := by ring
    _ ≤ (C * x + e) * B :=
        mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_right hC hx]) hB

private theorem polynomial_growth_bound_analytic_bounds_large_parameters {T Θ N C : ℝ} {M : ℕ} (analytic_approx : 1 ≤ T) (hΘ : 100 ≤ Θ) (hN1 : 1 ≤ N)
    (hM : (M : ℝ) ≤ Θ) (log_bound_16 : Real.log T ≤ Θ) (hC : 15 ≤ C) :
    2 * (Θ ^ 5 * Real.sqrt N) + (2 * Θ) ^ 11 * Real.sqrt ((M : ℝ) * N) * Real.log T + 1 / T ≤
      Θ ^ C * N := by
  have valuation_subring_integral : 0 < T := by linarith
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := by linarith
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := by linarith
  have hsN : Real.sqrt N ≤ N := by
    calc Real.sqrt N ≤ Real.sqrt (N ^ 2) := Real.sqrt_le_sqrt (le_self_pow₀ hN1 (by norm_num))
      _ = N := Real.sqrt_sq valuation_bound_submodule_2
  have h_theta_n_nonneg : 0 ≤ Θ * N := mul_nonneg h_cast_nonneg_4 valuation_bound_submodule_2
  have h_inner_product_bound_7 : 1 ≤ Θ * N := by
    have h := mul_le_mul h_defect_lower_bound hN1 zero_le_one h_cast_nonneg_4
    linarith
  have sqrt_mn_bound : Real.sqrt ((M : ℝ) * N) ≤ Θ * N := by
    calc Real.sqrt ((M : ℝ) * N) ≤ Real.sqrt ((Θ * N) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_right hM valuation_bound_submodule_2,
            mul_le_mul_of_nonneg_left h_inner_product_bound_7 h_theta_n_nonneg])
      _ = Θ * N := Real.sqrt_sq h_theta_n_nonneg
  have h_log_nonneg_30 : 0 ≤ Real.log T := Real.log_nonneg analytic_approx
  have h_reindex_eq : 1 / T ≤ N := by
    rw [div_le_iff₀ valuation_subring_integral]
    have h := mul_le_mul hN1 analytic_approx zero_le_one valuation_bound_submodule_2
    linarith
  have h_exists : (0 : ℝ) ≤ (2 * Θ) ^ 11 := pow_nonneg (by linarith) 11
  have ha := mul_le_mul_of_nonneg_left hsN (pow_nonneg h_cast_nonneg_4 5)
  have hb : (2 * Θ) ^ 11 * Real.sqrt ((M : ℝ) * N) * Real.log T ≤ (2 * Θ) ^ 11 * (Θ * N) * Θ :=
    mul_le_mul (mul_le_mul_of_nonneg_left sqrt_mn_bound h_exists) log_bound_16 h_log_nonneg_30 (mul_nonneg h_exists h_theta_n_nonneg)
  have h_theta_pow_le_2 : Θ ^ 15 ≤ Θ ^ C := by
    have h := Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound hC
    rwa [show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  have primrec2_const_second : Θ ^ 5 ≤ Θ ^ 13 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
  have p0 : 1 ≤ Θ ^ 13 := one_le_pow₀ h_defect_lower_bound
  have p2 : 10000 ≤ Θ ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 2
    norm_num at h
    linarith
  have hPN : 0 ≤ Θ ^ 13 * N := mul_nonneg (zero_le_one.trans p0) valuation_bound_submodule_2
  have key : 2 * (Θ ^ 5 * N) + (2 * Θ) ^ 11 * (Θ * N) * Θ + N ≤ Θ ^ 15 * N := by
    have e1 : (2 * Θ) ^ 11 * (Θ * N) * Θ = 2048 * (Θ ^ 13 * N) := by ring
    have e2 : Θ ^ 15 * N = Θ ^ 2 * (Θ ^ 13 * N) := by ring
    rw [e1, e2]
    linarith [mul_le_mul_of_nonneg_right primrec2_const_second valuation_bound_submodule_2, mul_le_mul_of_nonneg_right p0 valuation_bound_submodule_2,
      mul_le_mul_of_nonneg_right p2 hPN]
  calc _ ≤ 2 * (Θ ^ 5 * N) + (2 * Θ) ^ 11 * (Θ * N) * Θ + N := by linarith
    _ ≤ Θ ^ 15 * N := key
    _ ≤ Θ ^ C * N := mul_le_mul_of_nonneg_right h_theta_pow_le_2 valuation_bound_submodule_2

private theorem power_decay_bound_analytic_bounds_large_parameters {T Θ : ℝ} {c : ℕ} (hc : 20000 ≤ c) (analytic_approx : 1 ≤ T) (hΘ : 100 ≤ Θ)
    (h_scaled_bound_le_threshold : Θ ^ c ≤ T) : (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) := by
  have valuation_subring_integral : 0 < T := by linarith
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := by linarith
  have hu : Θ ^ 20 ≤ T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 20) ^ 1000 ≤ (T ^ (1 / 1000 : ℝ)) ^ 1000 := by
      rw [← pow_mul, ← Real.rpow_natCast (T ^ (1 / 1000 : ℝ)), ← Real.rpow_mul valuation_subring_integral.le]
      have h3 : (1 / 1000 : ℝ) * ((1000 : ℕ) : ℝ) = 1 := by norm_num
      rw [h3, Real.rpow_one]
      exact (pow_le_pow_right₀ h_defect_lower_bound (by omega)).trans h_scaled_bound_le_threshold
    exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg valuation_subring_integral.le _) h1
  have h2 : (2 * Θ) ^ 10 ≤ Θ ^ 20 := by
    have blocks_eq : 2 * Θ ≤ Θ ^ 2 := by
      have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ Θ) h_cast_nonneg_4
      linarith
    calc (2 * Θ) ^ 10 ≤ (Θ ^ 2) ^ 10 := pow_le_pow_left₀ (by linarith) blocks_eq 10
      _ = Θ ^ 20 := by rw [← pow_mul]
  have exp_nilpotent_intertiner : (1 / 1000 : ℝ) + -(1 / 4 : ℝ) ≤ -((1 / 3 : ℝ) ^ 6) := by norm_num
  calc (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ)) ≤ T ^ (1 / 1000 : ℝ) * T ^ (-(1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right (h2.trans hu) (Real.rpow_nonneg valuation_subring_integral.le _)
    _ = T ^ ((1 / 1000 : ℝ) + -(1 / 4 : ℝ)) := (Real.rpow_add valuation_subring_integral _ _).symm
    _ ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) := Real.rpow_le_rpow_of_exponent_le analytic_approx exp_nilpotent_intertiner

private theorem sqrt_power_decay_bound {T power_bound_property : ℝ} {c : ℕ} (hT : (100 : ℝ) ^ c ≤ T)
    (h_alg_map_in_e : 1000 * Real.sqrt power_bound_property ≤ c) :
    3 * Real.sqrt power_bound_property * T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) := by
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have valuation_subring_integral : 0 < T := by linarith
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h_l_ge_100 : 6 * Real.log 2 ≤ Real.log 100 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 6) (by norm_num : (2 : ℝ) ^ 6 ≤ 100)
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have h_u_exists : (c : ℝ) * Real.log 100 ≤ Real.log T := by
    have h := Real.log_le_log (by positivity) hT
    rwa [Real.log_pow] at h
  have hw : 3 * Real.sqrt power_bound_property ≤ T ^ (26 / 19683 : ℝ) := by
    rw [Real.rpow_def_of_pos valuation_subring_integral]
    have h := Real.add_one_le_exp (Real.log T * (26 / 19683))
    linarith [mul_le_mul_of_nonneg_left h_l_ge_100 hc0,
      mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hc0]
  have exp_nilpotent_intertiner : -((1 / 3 : ℝ) ^ 9) = -((1 / 3 : ℝ) ^ 6) + 26 / 19683 := by norm_num
  rw [exp_nilpotent_intertiner, Real.rpow_add valuation_subring_integral, mul_comm (T ^ (-((1 / 3 : ℝ) ^ 6)))]
  exact mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg valuation_subring_integral.le _)

theorem combined_estimates {T Θ N ε δ C power_bound_property : ℝ} {M M₁ c : ℕ} (hc : 20000 ≤ c) (hT : (100 : ℝ) ^ c ≤ T)
    (hΘ : 100 ≤ Θ) (h_scaled_bound_le_threshold : Θ ^ c ≤ T) (hN1 : 1 ≤ N) (hM : (M : ℝ) ≤ Θ) (hM₁ : 1 ≤ (M₁ : ℝ))
    (hKc : 0 < power_bound_property) (kt_bound : (M : ℝ) ≤ power_bound_property * M₁) (log_bound_16 : Real.log T ≤ Θ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hC : 15 ≤ C) (hCK : 2 * Real.sqrt power_bound_property ≤ C) (h_alg_map_in_e : 1000 * Real.sqrt power_bound_property ≤ c) :
    2 * (Θ ^ 5 * Real.sqrt N) + (2 * Θ) ^ 11 * Real.sqrt ((M : ℝ) * N) * Real.log T + 1 / T ≤ Θ ^ C * N ∧
    ((2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) + (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ))) *
        Real.sqrt ((M : ℝ) * N) ≤ (C * ε + T ^ (-((1 / 3 : ℝ) ^ 9))) * Real.sqrt ((M₁ : ℝ) * N) ∧
    (2 * δ + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * Real.sqrt ((M : ℝ) * N) ≤
        (C * δ + T ^ (-((1 / 3 : ℝ) ^ 9))) * Real.sqrt ((M₁ : ℝ) * N) := by
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have valuation_subring_integral : 0 < T := by linarith
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := by linarith
  have hsK : 0 ≤ Real.sqrt power_bound_property := Real.sqrt_nonneg power_bound_property
  have hB0 : 0 ≤ Real.sqrt ((M₁ : ℝ) * N) := Real.sqrt_nonneg _
  have hA : Real.sqrt ((M : ℝ) * N) ≤ Real.sqrt power_bound_property * Real.sqrt ((M₁ : ℝ) * N) := by
    rw [← Real.sqrt_mul hKc.le]
    apply Real.sqrt_le_sqrt
    linarith [mul_le_mul_of_nonneg_right kt_bound valuation_bound_submodule_2]
  have rpow_nonneg_2 : 0 ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_nonneg valuation_subring_integral.le _
  have six_p_factorization : 0 ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) := Real.rpow_nonneg valuation_subring_integral.le _
  have h_mul_le_eps : T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) :=
    Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_log_height_nonneg_4 : 0 ≤ (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ)) :=
    mul_nonneg (pow_nonneg (by linarith) 10) (Real.rpow_nonneg valuation_subring_integral.le _)
  have hX := power_decay_bound_analytic_bounds_large_parameters hc analytic_approx hΘ h_scaled_bound_le_threshold
  have h_j_pow_eq_w_pow := sqrt_power_decay_bound hT h_alg_map_in_e
  refine ⟨polynomial_growth_bound_analytic_bounds_large_parameters analytic_approx hΘ hN1 hM log_bound_16 hC, ?_, ?_⟩
  · have hE : Real.sqrt power_bound_property * (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6)) +
        (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ))) ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) := by
      have h := mul_le_mul_of_nonneg_left (show T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6)) +
        (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ)) ≤ 3 * T ^ (-((1 / 3 : ℝ) ^ 6)) by linarith) hsK
      linarith
    calc _ = (2 * ε + (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6)) +
          (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ)))) * Real.sqrt ((M : ℝ) * N) := by ring
      _ ≤ _ := linear_inequality_auxiliary hε (by linarith) hA hB0 hsK hE hCK
  · have hE : Real.sqrt power_bound_property * (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) ≤
        T ^ (-((1 / 3 : ℝ) ^ 9)) := by
      have h := mul_le_mul_of_nonneg_left (show T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))
        ≤ 3 * T ^ (-((1 / 3 : ℝ) ^ 6)) by linarith) hsK
      linarith
    calc _ = (2 * δ + (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6)))) *
          Real.sqrt ((M : ℝ) * N) := by ring
      _ ≤ _ := linear_inequality_auxiliary hδ (by linarith) hA hB0 hsK hE hCK

end spectral_character_approximation.sieve_construction_estimates.sieve_iteration_core.analytic_bounds_large_parameters
