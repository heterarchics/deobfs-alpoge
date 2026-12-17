module

public import Proofs.spectral_frame_parameters

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.power_sum_inequalities

theorem log_polynomial_inequality_power_sum_inequalities {S ceiling_of_N T z L : ℝ} (k : ℕ) (hS : 100 ≤ S) (hN1 : 1 ≤ ceiling_of_N) (h_meet_step : ceiling_of_N ≤ T)
    (hT : Real.log T ≤ z) (hz : z ≤ S) (l_pos : 1 ≤ L) (hL : L ≤ 2 * S ^ 7) :
    2000 * (L * (2 * ceiling_of_N * S ^ k + 2)) * Real.log (2 * (L * (2 * ceiling_of_N * S ^ k + 2)) / (S ^ 10)⁻¹) ≤
      ceiling_of_N * S ^ (2 * k + 30) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_intro_var_32 : (1 : ℝ) ≤ S ^ k := one_le_pow₀ hS1
  have h_s_ge_ten : (1 : ℝ) ≤ S ^ 10 := one_le_pow₀ hS1
  have hA : L * (2 * ceiling_of_N * S ^ k + 2) ≤ 8 * ceiling_of_N * S ^ (k + 7) := by
    have h1 : 2 * ceiling_of_N * S ^ k + 2 ≤ 4 * ceiling_of_N * S ^ k := by nlinarith
    calc L * (2 * ceiling_of_N * S ^ k + 2) ≤ (2 * S ^ 7) * (4 * ceiling_of_N * S ^ k) := by gcongr
      _ = 8 * ceiling_of_N * S ^ (k + 7) := by ring
  have h_poly_coeff_nonneg : 1 ≤ L * (2 * ceiling_of_N * S ^ k + 2) := by
    have h2 : (1 : ℝ) ≤ 2 * ceiling_of_N * S ^ k + 2 := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ceiling_of_N) (by linarith : (0 : ℝ) ≤ S ^ k)]
    exact one_le_mul_of_one_le_of_one_le l_pos h2
  have hx : 2 * (L * (2 * ceiling_of_N * S ^ k + 2)) / (S ^ 10)⁻¹ ≤ 16 * ceiling_of_N * S ^ (k + 17) := by
    rw [div_inv_eq_mul]
    calc 2 * (L * (2 * ceiling_of_N * S ^ k + 2)) * S ^ 10 ≤ 2 * (8 * ceiling_of_N * S ^ (k + 7)) * S ^ 10 := by gcongr
      _ = 16 * ceiling_of_N * S ^ (k + 17) := by ring
  have hx1 : 1 ≤ 2 * (L * (2 * ceiling_of_N * S ^ k + 2)) / (S ^ 10)⁻¹ := by
    rw [div_inv_eq_mul]; nlinarith
  have h_log_nonneg_59 : 0 ≤ Real.log (2 * (L * (2 * ceiling_of_N * S ^ k + 2)) / (S ^ 10)⁻¹) := Real.log_nonneg hx1
  have nonvanishing_log_representation : Real.log (2 * (L * (2 * ceiling_of_N * S ^ k + 2)) / (S ^ 10)⁻¹) ≤ Real.log (16 * ceiling_of_N * S ^ (k + 17)) :=
    Real.log_le_log (by linarith) hx
  have h_log_two_nonneg : Real.log (16 * ceiling_of_N * S ^ (k + 17)) = Real.log 16 + Real.log ceiling_of_N + ((k : ℝ) + 17) * Real.log S := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring
  have log_sixteen_le_s : Real.log 16 ≤ S := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by linarith)
  have h_mem_cast : Real.log ceiling_of_N ≤ S := (Real.log_le_log (by linarith) h_meet_step).trans (hT.trans hz)
  have h_large_prime : Real.log S ≤ S := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_log_s_nonneg : 0 ≤ Real.log S := Real.log_nonneg hS1
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_height_bound_23 : Real.log (2 * (L * (2 * ceiling_of_N * S ^ k + 2)) / (S ^ 10)⁻¹) ≤ ((k : ℝ) + 19) * S := by
    have : ((k : ℝ) + 17) * Real.log S ≤ ((k : ℝ) + 17) * S := mul_le_mul_of_nonneg_left h_large_prime (by linarith)
    linarith
  have hk : ((k : ℝ) + 19) ≤ S ^ (k + 19) := by
    have h2 : ((k + 19 : ℕ) : ℝ) < 2 ^ (k + 19) := by exact_mod_cast Nat.lt_two_pow_self
    calc (k : ℝ) + 19 = ((k + 19 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ 2 ^ (k + 19) := h2.le
      _ ≤ S ^ (k + 19) := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have det_diophantine : (16000 : ℝ) ≤ S ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 3
    norm_num at this ⊢; linarith
  calc 2000 * (L * (2 * ceiling_of_N * S ^ k + 2)) * Real.log (2 * (L * (2 * ceiling_of_N * S ^ k + 2)) / (S ^ 10)⁻¹)
      ≤ 2000 * (8 * ceiling_of_N * S ^ (k + 7)) * (S ^ (k + 19) * S) := by
        gcongr
        exact h_height_bound_23.trans (mul_le_mul_of_nonneg_right hk (by linarith))
    _ = 16000 * (ceiling_of_N * S ^ (2 * k + 27)) := by ring
    _ ≤ S ^ 3 * (ceiling_of_N * S ^ (2 * k + 27)) := by gcongr
    _ = ceiling_of_N * S ^ (2 * k + 30) := by ring

theorem power_sum_inequality_power_sum_inequalities {S M ceiling_of_N β : ℝ} (frame_lower_bound h_entropy_bound_9 : ℕ) (h_height_bound_6 : 100 ≤ S) (valuation_bound_submodule_2 : 0 ≤ ceiling_of_N) (hNM : ceiling_of_N ≤ M)
    (one_le_exp_beta : 1 ≤ β) :
    2 * M * β * S ^ frame_lower_bound + 2 * ceiling_of_N * β * S ^ h_entropy_bound_9 + ceiling_of_N * S ^ (2 * h_entropy_bound_9 + 30) ≤
      2 * M * β * S ^ (frame_lower_bound + 2 * h_entropy_bound_9 + 33) := by
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have house_pow_le_pow_house : ∀ m, m + 1 ≤ frame_lower_bound + 2 * h_entropy_bound_9 + 33 → S ^ m * 100 ≤ S ^ (frame_lower_bound + 2 * h_entropy_bound_9 + 33) := fun m hm =>
    calc S ^ m * 100 ≤ S ^ m * S := mul_le_mul_of_nonneg_left h_height_bound_6 (pow_nonneg hS0.le m)
      _ = S ^ (m + 1) := (pow_succ S m).symm
      _ ≤ S ^ (frame_lower_bound + 2 * h_entropy_bound_9 + 33) := pow_le_pow_right₀ hS1 hm
  have beta_ne_zero : 0 < β := by linarith
  have omega1_relation : 0 ≤ M := valuation_bound_submodule_2.trans hNM
  have pair_weight_bound : 0 ≤ M * β := mul_nonneg omega1_relation beta_ne_zero.le
  have h_norm_not_dvd : 0 ≤ ceiling_of_N * β := mul_nonneg valuation_bound_submodule_2 beta_ne_zero.le
  have hP0 : 0 ≤ S ^ (frame_lower_bound + 2 * h_entropy_bound_9 + 33) := pow_nonneg hS0.le _
  have p1 := mul_le_mul_of_nonneg_left (house_pow_le_pow_house frame_lower_bound (by omega)) pair_weight_bound
  have p2 := mul_le_mul_of_nonneg_left (house_pow_le_pow_house h_entropy_bound_9 (by omega)) h_norm_not_dvd
  have two_pow_le_ack_three := mul_le_mul_of_nonneg_left (house_pow_le_pow_house (2 * h_entropy_bound_9 + 30) (by omega)) valuation_bound_submodule_2
  have pow_four_le_two_pow := mul_le_mul_of_nonneg_right hNM (mul_nonneg beta_ne_zero.le hP0)
  have ceiling_bound_2 : ceiling_of_N ≤ M * β := hNM.trans (le_mul_of_one_le_right omega1_relation one_le_exp_beta)
  have primrec2_const_second := mul_le_mul_of_nonneg_right ceiling_bound_2 hP0
  have hecke_Hv_satisfies_condition := mul_nonneg pair_weight_bound hP0
  linarith

theorem inverse_power_decay_inequality {Λ M β S : ℝ} (h_height_bound_6 : 100 ≤ S) (hE : 0 ≤ Λ * M * β) :
    Λ * M * β / S ^ 4 + 4 * (Λ * M * β / S ^ 4) + 48 * (Λ * M * β / S ^ 8) + 2 * (Λ * M * β / S ^ 5) ≤
      Λ * M * β / S ^ 3 := by
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have hu : 0 ≤ Λ * M * β / S ^ 3 := div_nonneg hE (pow_nonneg hS0.le 3)
  have log_height_division_bound : ∀ k : ℕ, 4 ≤ k → Λ * M * β / S ^ k ≤ Λ * M * β / S ^ 3 / 100 := fun k hk => by
    rw [div_div]
    apply div_le_div_of_nonneg_left hE (by positivity)
    calc S ^ 3 * 100 ≤ S ^ 3 * S := mul_le_mul_of_nonneg_left h_height_bound_6 (pow_nonneg hS0.le 3)
      _ = S ^ 4 := by ring
      _ ≤ S ^ k := pow_le_pow_right₀ hS1 hk
  linarith [log_height_division_bound 4 le_rfl, log_height_division_bound 5 (by norm_num), log_height_division_bound 8 (by norm_num)]

end spectral_character_approximation.power_sum_inequalities

end
