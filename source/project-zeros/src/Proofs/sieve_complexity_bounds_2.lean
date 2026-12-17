module

public import Proofs.sieve_weighted_measure

@[expose] public section

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.rational_approximation.sieve_complexity_error_bounds

theorem power_inverse_cancel_right {S : ℝ} (hS : 0 < S) (k : ℕ) : S ^ k * S⁻¹ ^ k = 1 := by
  rw [← mul_pow, mul_inv_cancel₀ hS.ne', one_pow]

theorem log_le_of_le {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : Real.log x ≤ y :=
  (Real.log_le_sub_one_of_pos hx).trans (by linarith)

theorem sieve_complexity_bounds {S G c d n₁ n₂ e Λ S₁ B₁ S₂ e₂ B₂ : ℝ} (hS : 100 ≤ S) (hG : 100 ≤ G) (hn₁ : 1 ≤ n₁)
    (hn₂ : 1 ≤ n₂) (hn : n₁ * n₂ ≤ S) (imag_lower_bound : c ≤ S) (moller_column_decomposition : 1 ≤ d) (hdc : d ≤ c) (he : 0 < e)
    (bilinear_form_action_on_e_j : e ≤ S⁻¹ ^ 14) (hΛ : (G / e) ^ 20 ≤ Λ) (h₁ : S₁ = n₁ * (G + 2))
    (hB₁ : B₁ = n₁ * G + c * n₁ * S₁ * Real.log (2 * S₁ / S⁻¹ ^ 4)) (h₂ : S₂ = n₂ * (2 * S₁ + 2))
    (he₂ : e₂ = 20 * n₁ * S⁻¹ ^ 4) (hB₂ : B₂ = n₂ * B₁ + c * n₂ * S₂ * Real.log (2 * S₂ / e₂)) :
    d * (8 * S₁ * n₁ ^ 3 * (n₁ * G + c * n₁ * S₁ * Real.log (2 * S₁ / S⁻¹ ^ 4))) / (S⁻¹ ^ 3) ^ 3 ≤ Λ ∧
      d * (8 * S₂ * n₂ ^ 3 * (n₂ * B₁ + c * n₂ * S₂ * Real.log (2 * S₂ / e₂))) / (S⁻¹ ^ 3) ^ 3 ≤ Λ ∧
      0 ≤ B₁ ∧ 1 ≤ 2 * S₁ ∧ 0 < e₂ ∧ e₂ ≤ 1 ∧ 2 * S₂ ≤ G ^ 2 * S ^ 20 ∧ B₂ ≤ G ^ 2 * S ^ 20 := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have h_min_spec : 0 < G := by linarith
  have hu0 : 0 < S⁻¹ := inv_pos.mpr hS0
  have hu1 : S⁻¹ ≤ 1 / 100 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
  have hpk := power_inverse_cancel_right hS0
  have h_integral_multiple : 0 < n₁ := by linarith
  have n2_pos : 0 < n₂ := by linarith
  have n1_le_s : n₁ ≤ S := le_trans (le_mul_of_one_le_right h_integral_multiple.le hn₂) hn
  have h_n2_le_s : n₂ ≤ S := le_trans (le_mul_of_one_le_left n2_pos.le hn₁) hn
  have hc0 : 0 < c := by linarith
  have moller_character_formula : 0 < d := by linarith
  have h_sum_in_span : d ≤ S := hdc.trans imag_lower_bound
  have h_s1_nonneg : 0 < S₁ := by rw [h₁]; positivity
  have one_le_s1 : 1 ≤ S₁ := by
    rw [h₁]
    calc (1 : ℝ) ≤ 1 * (G + 2) := by linarith
      _ ≤ n₁ * (G + 2) := by gcongr
  have h_s1_le_s : S₁ ≤ 2 * S * G := by
    have := mul_le_mul_of_nonneg_left hG hS0.le
    rw [h₁]
    calc n₁ * (G + 2) ≤ S * (G + 2) := by gcongr
      _ ≤ 2 * S * G := by linarith
  have alg_dep_matroid_closure : (1 : ℝ) ≤ S ^ 4 := one_le_pow₀ hS1
  have hq₁ : 2 * S₁ / S⁻¹ ^ 4 = 2 * S₁ * S ^ 4 := by
    rw [div_eq_iff (by positivity), mul_assoc (2 * S₁), hpk 4, mul_one]
  have l1_pos : 0 ≤ Real.log (2 * S₁ / S⁻¹ ^ 4) := Real.log_nonneg (by rw [hq₁]; exact one_le_mul_of_one_le_of_one_le (by linarith) alg_dep_matroid_closure)
  have hL₁ : Real.log (2 * S₁ / S⁻¹ ^ 4) ≤ 4 * S ^ 5 * G := by
    refine log_le_of_le (by positivity) ?_
    rw [hq₁]
    calc 2 * S₁ * S ^ 4 ≤ 2 * (2 * S * G) * S ^ 4 := by gcongr
      _ = 4 * S ^ 5 * G := by ring
  have h_b1_nonneg_2 : 0 ≤ B₁ := by
    rw [hB₁]; exact add_nonneg (by positivity) (mul_nonneg (by positivity) l1_pos)
  have h_basic_open_le_2 : B₁ ≤ 9 * S ^ 8 * G ^ 2 := by
    have t1 : c * n₁ * S₁ * Real.log (2 * S₁ / S⁻¹ ^ 4) ≤ S * S * (2 * S * G) * (4 * S ^ 5 * G) := by
      gcongr <;> first | assumption | positivity | linarith
    have t2 : n₁ * G ≤ S ^ 8 * G ^ 2 := by
      have a : S ≤ S ^ 8 := le_self_pow₀ hS1 (by norm_num)
      have b : G ≤ G ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
      calc n₁ * G ≤ S * G := by gcongr
        _ ≤ S ^ 8 * G ^ 2 := by gcongr
    have e : S * S * (2 * S * G) * (4 * S ^ 5 * G) = 8 * S ^ 8 * G ^ 2 := by ring
    rw [hB₁]; linarith
  have const_fn_bound : G * S ^ 14 ≤ G / e := by
    rw [le_div_iff₀ he]
    calc G * S ^ 14 * e ≤ G * S ^ 14 * S⁻¹ ^ 14 := by gcongr
      _ = G := by rw [mul_assoc, hpk 14, mul_one]
  have g_pow_fourteen_bound : 1 ≤ G * S ^ 14 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hS1)
  have card_le_three_2 : G ^ 3 * S ^ 42 ≤ Λ := by
    calc G ^ 3 * S ^ 42 = (G * S ^ 14) ^ 3 := by ring
      _ ≤ (G / e) ^ 3 := pow_le_pow_left₀ (by linarith) const_fn_bound 3
      _ ≤ (G / e) ^ 20 := pow_le_pow_right₀ (g_pow_fourteen_bound.trans const_fn_bound) (by norm_num)
      _ ≤ Λ := hΛ
  have hinv : (S⁻¹ ^ 3) ^ 3 = (S ^ 9)⁻¹ := by ring
  have log_height_division_bound : ∀ X : ℝ, X / (S⁻¹ ^ 3) ^ 3 = X * S ^ 9 := fun X => by rw [hinv, div_inv_eq_mul]
  have h_lower_bound_s_pow19 : (3888 : ℝ) ≤ S ^ 19 := by
    calc (3888 : ℝ) ≤ 100 ^ 19 := by norm_num
      _ ≤ S ^ 19 := pow_le_pow_left₀ (by norm_num) hS 19
  have h_det_norm_lower_bound : ∀ k : ℝ, 0 ≤ k → k ≤ 3888 → k * S ^ 23 * G ^ 3 ≤ Λ := fun k transition_matrix_existence hk => by
    have h1 : k * S ^ 23 * G ^ 3 ≤ S ^ 19 * S ^ 23 * G ^ 3 := by gcongr; linarith
    have h2 : S ^ 19 * S ^ 23 * G ^ 3 = G ^ 3 * S ^ 42 := by ring
    linarith
  have h_s2_pow6_nonneg : 0 < S₂ := by rw [h₂]; positivity
  have h_s2_ge_one : 1 ≤ S₂ := by
    rw [h₂]
    calc (1 : ℝ) ≤ 1 * (2 * S₁ + 2) := by linarith
      _ ≤ n₂ * (2 * S₁ + 2) := by gcongr
  have h_s2_le : S₂ ≤ 6 * S * G := by
    have a : 2 * S₁ + 2 ≤ 6 * n₁ * G := by
      have := mul_le_mul_of_nonneg_left hG h_integral_multiple.le
      have h_s1_bound : S₁ ≤ 2 * n₁ * G := by rw [h₁]; linarith
      linarith
    calc S₂ = n₂ * (2 * S₁ + 2) := h₂
      _ ≤ n₂ * (6 * n₁ * G) := by gcongr
      _ = 6 * (n₁ * n₂) * G := by ring
      _ ≤ 6 * S * G := by gcongr
  have eta_in_interval : S⁻¹ ^ 4 ≤ e₂ := by rw [he₂]; exact le_mul_of_one_le_left (by positivity) (by linarith)
  have h_height_degree_bounds : 0 < e₂ := (pow_pos hu0 4).trans_le eta_in_interval
  have k_log_ineq : e₂ ≤ 1 := by
    have a : S * S⁻¹ ^ 4 = S⁻¹ ^ 3 := by
      rw [show S * S⁻¹ ^ 4 = (S * S⁻¹) * S⁻¹ ^ 3 by ring, mul_inv_cancel₀ hS0.ne', one_mul]
    have b : S⁻¹ ^ 3 ≤ 1 / 1000000 := by
      calc S⁻¹ ^ 3 ≤ (1 / 100) ^ 3 := pow_le_pow_left₀ hu0.le hu1 3
        _ = 1 / 1000000 := by norm_num
    have c' : n₁ * S⁻¹ ^ 4 ≤ S * S⁻¹ ^ 4 := by gcongr
    rw [he₂]; linarith
  have hq₂ : 2 * S₂ / e₂ ≤ 2 * S₂ * S ^ 4 := by
    rw [div_le_iff₀ h_height_degree_bounds]
    calc 2 * S₂ = 2 * S₂ * S ^ 4 * S⁻¹ ^ 4 := by rw [mul_assoc (2 * S₂), hpk 4, mul_one]
      _ ≤ 2 * S₂ * S ^ 4 * e₂ := by gcongr
  have h_q2_ge_one : 1 ≤ 2 * S₂ / e₂ := by rw [le_div_iff₀ h_height_degree_bounds]; linarith
  have l2_pos : 0 ≤ Real.log (2 * S₂ / e₂) := Real.log_nonneg h_q2_ge_one
  have hL₂ : Real.log (2 * S₂ / e₂) ≤ 12 * S ^ 5 * G := by
    refine log_le_of_le (by positivity) (hq₂.trans ?_)
    calc 2 * S₂ * S ^ 4 ≤ 2 * (6 * S * G) * S ^ 4 := by gcongr
      _ = 12 * S ^ 5 * G := by ring
  have h_approx_seq : 0 ≤ B₂ := by
    rw [hB₂]; exact add_nonneg (by positivity) (mul_nonneg (by positivity) l2_pos)
  have h_b2_bound : B₂ ≤ 81 * S ^ 9 * G ^ 2 := by
    have t1 : c * n₂ * S₂ * Real.log (2 * S₂ / e₂) ≤ S * S * (6 * S * G) * (12 * S ^ 5 * G) := by
      gcongr <;> first | assumption | positivity | linarith
    have t2 : n₂ * B₁ ≤ S * (9 * S ^ 8 * G ^ 2) := by gcongr
    have bound_on_bind_one_pow_lie_lattice_entry_bounds : S ^ 8 * G ^ 2 ≤ S ^ 9 * G ^ 2 := by
      have : S ^ 8 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
      gcongr
    have e1 : S * S * (6 * S * G) * (12 * S ^ 5 * G) = 72 * S ^ 8 * G ^ 2 := by ring
    have e2 : S * (9 * S ^ 8 * G ^ 2) = 9 * S ^ 9 * G ^ 2 := by ring
    rw [hB₂]; linarith
  have s_pow_20_pos : (81 : ℝ) * S ^ 9 ≤ S ^ 20 := by
    have : (81 : ℝ) ≤ S ^ 11 := by
      calc (81 : ℝ) ≤ 100 ^ 11 := by norm_num
        _ ≤ S ^ 11 := pow_le_pow_left₀ (by norm_num) hS 11
    calc (81 : ℝ) * S ^ 9 ≤ S ^ 11 * S ^ 9 := by gcongr
      _ = S ^ 20 := by ring
  refine ⟨?_, ?_, h_b1_nonneg_2, by linarith, h_height_degree_bounds, k_log_ineq, ?_, ?_⟩
  · rw [← hB₁, log_height_division_bound]
    have p1 : 8 * S₁ * n₁ ^ 3 ≤ 8 * (2 * S * G) * S ^ 3 := by
      have h3 : n₁ ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by linarith) (by assumption) 3
      have := mul_le_mul (by assumption : S₁ ≤ 2 * S * G) h3 (by positivity) (by positivity)
      linarith
    have p2 : 8 * S₁ * n₁ ^ 3 * B₁ ≤ 8 * (2 * S * G) * S ^ 3 * (9 * S ^ 8 * G ^ 2) :=
      mul_le_mul p1 (by assumption) (by assumption) (by positivity)
    have : d * (8 * S₁ * n₁ ^ 3 * B₁) ≤ S * (8 * (2 * S * G) * S ^ 3 * (9 * S ^ 8 * G ^ 2)) :=
      mul_le_mul h_sum_in_span p2 (mul_nonneg (by positivity) (by assumption)) hS0.le
    have e : S * (8 * (2 * S * G) * S ^ 3 * (9 * S ^ 8 * G ^ 2)) * S ^ 9 = 144 * S ^ 22 * G ^ 3 := by ring
    have e' : (144 : ℝ) * S ^ 22 * G ^ 3 ≤ 144 * S ^ 23 * G ^ 3 := by
      have := pow_le_pow_right₀ hS1 (show 22 ≤ 23 by norm_num)
      gcongr
    have h_sub_ne_zero : d * (8 * S₁ * n₁ ^ 3 * B₁) * S ^ 9 ≤ S * (8 * (2 * S * G) * S ^ 3 * (9 * S ^ 8 * G ^ 2)) * S ^ 9 := by
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have := h_det_norm_lower_bound 144 (by norm_num) (by norm_num)
    linarith
  · rw [← hB₂, log_height_division_bound]
    have p1 : 8 * S₂ * n₂ ^ 3 ≤ 8 * (6 * S * G) * S ^ 3 := by
      have h3 : n₂ ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by linarith) (by assumption) 3
      have := mul_le_mul (by assumption : S₂ ≤ 6 * S * G) h3 (by positivity) (by positivity)
      linarith
    have p2 : 8 * S₂ * n₂ ^ 3 * B₂ ≤ 8 * (6 * S * G) * S ^ 3 * (81 * S ^ 9 * G ^ 2) :=
      mul_le_mul p1 (by assumption) (by assumption) (by positivity)
    have : d * (8 * S₂ * n₂ ^ 3 * B₂) ≤ S * (8 * (6 * S * G) * S ^ 3 * (81 * S ^ 9 * G ^ 2)) :=
      mul_le_mul h_sum_in_span p2 (mul_nonneg (by positivity) (by assumption)) hS0.le
    have e : S * (8 * (6 * S * G) * S ^ 3 * (81 * S ^ 9 * G ^ 2)) * S ^ 9 = 3888 * S ^ 23 * G ^ 3 := by ring
    have h_sub_ne_zero : d * (8 * S₂ * n₂ ^ 3 * B₂) * S ^ 9 ≤ S * (8 * (6 * S * G) * S ^ 3 * (81 * S ^ 9 * G ^ 2)) * S ^ 9 := by
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have := h_det_norm_lower_bound 3888 (by norm_num) le_rfl
    linarith
  · have : 12 * S * G ≤ G ^ 2 * S ^ 20 := by
      have a : 12 * S ≤ S ^ 20 := by
        have : S ≤ S ^ 19 := le_self_pow₀ hS1 (by norm_num)
        calc 12 * S ≤ S * S := by gcongr; linarith
          _ ≤ S ^ 19 * S := by gcongr
          _ = S ^ 20 := by ring
      have b : G ≤ G ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
      calc 12 * S * G ≤ S ^ 20 * G ^ 2 := by gcongr
        _ = G ^ 2 * S ^ 20 := by ring
    linarith
  · calc B₂ ≤ 81 * S ^ 9 * G ^ 2 := h_b2_bound
      _ ≤ S ^ 20 * G ^ 2 := by gcongr
      _ = G ^ 2 * S ^ 20 := by ring

theorem sieve_error_term_bounds {S e n₁ n₂ m : ℝ} (hS : 100 ≤ S) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hm0 : 0 ≤ m) (hm : m ≤ n₂)
    (hn : n₁ * n₂ ≤ S) (he0 : 0 ≤ e) (he : e ≤ S⁻¹ ^ 14) :
    (20 * n₂ * (20 * n₁ * S⁻¹ ^ 4) + S⁻¹ ^ 3) + m * (20 * n₁ * S⁻¹ ^ 4 + S⁻¹ ^ 3) + m * (n₁ * e) ≤ S⁻¹ ∧
      m * n₁ * e + m * S⁻¹ ^ 3 + S⁻¹ ^ 3 ≤ S⁻¹ ∧ 20 * n₂ * (20 * n₁ * S⁻¹ ^ 4) ≤ S⁻¹ := by
  have hS0 : 0 < S := by linarith
  have hu0 : 0 < S⁻¹ := inv_pos.mpr hS0
  have hu1 : S⁻¹ ≤ 1 / 100 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
  have cover_by_balls : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0.ne'
  have h_n2_le_s : n₂ ≤ S := le_trans (le_mul_of_one_le_left (by linarith) hn₁) hn
  have a1 : n₁ * n₂ * S⁻¹ ^ 4 ≤ S⁻¹ ^ 3 := by
    calc n₁ * n₂ * S⁻¹ ^ 4 ≤ S * S⁻¹ ^ 4 := by gcongr
      _ = S⁻¹ ^ 3 := by rw [show S * S⁻¹ ^ 4 = (S * S⁻¹) * S⁻¹ ^ 3 by ring, cover_by_balls, one_mul]
  have a2 : m * n₁ ≤ n₁ * n₂ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hm (by linarith)
  have a3 : m * n₁ * S⁻¹ ^ 4 ≤ S⁻¹ ^ 3 := (mul_le_mul_of_nonneg_right a2 (by positivity)).trans a1
  have a_le_t_minus_invR_times_J_with_Q : m * S⁻¹ ^ 3 ≤ S⁻¹ ^ 2 := by
    calc m * S⁻¹ ^ 3 ≤ S * S⁻¹ ^ 3 := by gcongr; linarith
      _ = S⁻¹ ^ 2 := by rw [show S * S⁻¹ ^ 3 = (S * S⁻¹) * S⁻¹ ^ 2 by ring, cover_by_balls, one_mul]
  have ackermann_bound_by_A : m * n₁ * e ≤ S⁻¹ ^ 3 := by
    have choice_2_aI1_n1_le_k0_2T : m * n₁ * e ≤ m * n₁ * S⁻¹ ^ 14 := mul_le_mul_of_nonneg_left he (by positivity)
    have choice_a_n1_bound : S⁻¹ ^ 14 ≤ S⁻¹ ^ 4 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have card_le_two_pow_T : m * n₁ * S⁻¹ ^ 14 ≤ m * n₁ * S⁻¹ ^ 4 := mul_le_mul_of_nonneg_left choice_a_n1_bound (by positivity)
    linarith
  have primrec_snd_unpair : S⁻¹ ^ 2 ≤ S⁻¹ / 100 := by
    have h2 : S⁻¹ ^ 2 = S⁻¹ * S⁻¹ := by ring
    have := mul_le_mul_of_nonneg_left hu1 hu0.le
    rw [h2]; linarith
  have witt_vector_generator_root_height_bounds_3_2 : S⁻¹ ^ 3 ≤ S⁻¹ / 10000 := by
    have h3 : S⁻¹ ^ 3 = S⁻¹ ^ 2 * S⁻¹ := by ring
    have := mul_le_mul_of_nonneg_right primrec_snd_unpair hu0.le
    rw [h3]; linarith
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.rational_approximation.sieve_complexity_error_bounds
