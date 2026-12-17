module
public import Proofs.torsion_isogeny_threshold
public import Proofs.log_power_eighth_root_bound

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module

theorem prime_lower_and_upper_bounds_from_predicate {c γ d : ℕ} (hd : 1 ≤ d) {κ a : ℝ} (hκ₁ : 1 ≤ κ) (hκ : κ < 6 / 5)
    (ha : 0 ≤ a) {p : ℕ} (hp : torsion_bound_threshold c γ d κ a < p) :
    144 * 480 * d + 1 < p ∧ 100 ≤ p ∧ ⌈8 / (1 - 5 * κ / 6)⌉₊ ^ 2 ≤ p ∧
      10 ^ 40 * (log p ^ 3 + 1) ≤ (1 - 5 * κ / 6) * (p : ℝ) ^ (1 / 4 : ℝ) := by
  unfold torsion_bound_threshold at hp
  set η : ℝ := 1 - 5 * κ / 6 with eta_def
  have h_cc_nonzero : 0 < η := by rw [eta_def]; linarith
  have eta_le_one_2 : η ≤ 1 / 6 := by rw [eta_def]; linarith
  have hinv : 6 ≤ 1 / η := by rw [le_div_iff₀ h_cc_nonzero]; linarith
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hcR : (1 : ℝ) ≤ (c : ℝ) + 1 := by have := (Nat.cast_nonneg c : (0 : ℝ) ≤ c); linarith
  have all_evals_vanish_4 : (1 : ℝ) ≤ (γ : ℝ) + 1 := by have := (Nat.cast_nonneg γ : (0 : ℝ) ≤ γ); linarith
  set W : ℝ := (d : ℝ) * ((γ : ℝ) + 1) * (1 + a) / η with h_weight_def
  set Y : ℝ := (1 + a) / η with h_y_def_3
  have div_as_mul : 1 / η ≤ Y := div_le_div_of_nonneg_right (by linarith) h_cc_nonzero.le
  have h_r_bound_le_qy : 1 ≤ Y := by linarith
  have h_t_prop : W = (d : ℝ) * ((γ : ℝ) + 1) * Y := by rw [h_weight_def, h_y_def_3]; ring
  have d_hyp : (d : ℝ) ≤ (d : ℝ) * ((γ : ℝ) + 1) := le_mul_of_one_le_right (by linarith) all_evals_vanish_4
  have h_one_le_d_gamma : (1 : ℝ) ≤ (d : ℝ) * ((γ : ℝ) + 1) := hdR.trans d_hyp
  have zero_le_w_mul_d : (d : ℝ) ≤ W := by
    rw [h_t_prop]
    exact d_hyp.trans (le_mul_of_one_le_right (by linarith) h_r_bound_le_qy)
  have hWY : Y ≤ W := by
    rw [h_t_prop]
    exact le_mul_of_one_le_left (by linarith) h_one_le_d_gamma
  have implies_sum_bounds : (1 : ℝ) ≤ W := hdR.trans zero_le_w_mul_d
  have h_w_prime_times_w : W ≤ W ^ 2 := le_self_pow₀ implies_sum_bounds (by norm_num)
  set X : ℝ := 10 ^ 50 * ((c : ℝ) + 1) * W ^ 2 with hx_def
  have h_deriv_continuous_2 : 10 ^ 50 * (d : ℝ) ≤ X := by
    calc 10 ^ 50 * (d : ℝ) = 10 ^ 50 * 1 * (d : ℝ) := by ring
      _ ≤ X := by rw [hx_def]; gcongr; exact zero_le_w_mul_d.trans h_w_prime_times_w
  have h_x_lower_bound_2 : 10 ^ 50 * (1 / η) ^ 2 ≤ X := by
    calc 10 ^ 50 * (1 / η) ^ 2 = 10 ^ 50 * 1 * (1 / η) ^ 2 := by ring
      _ ≤ X := by rw [hx_def]; gcongr; exact div_as_mul.trans hWY
  clear_value X W Y
  have hX1 : 1 ≤ X := by linarith
  have h_pow_bound_10 : X < p := lt_of_le_of_lt (le_self_pow₀ hX1 (by omega : 8 * (γ + 1) ≠ 0)) hp
  have hp1 : (1 : ℝ) ≤ p := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : ((144 * 480 * d + 1 : ℕ) : ℝ) < p := by push_cast; linarith
    exact_mod_cast h
  · have h : ((100 : ℕ) : ℝ) < p := by push_cast; linarith
    exact_mod_cast h.le
  · have hM : (⌈8 / η⌉₊ : ℝ) < 8 / η + 1 := Nat.ceil_lt_add_one (by positivity)
    have h_iterate_mono : 8 / η + 1 ≤ 9 * (1 / η) := by
      have : 8 / η = 8 * (1 / η) := by ring
      rw [this]; linarith
    have hM2 : ((⌈8 / η⌉₊ ^ 2 : ℕ) : ℝ) < p := by
      push_cast
      calc (⌈8 / η⌉₊ : ℝ) ^ 2 ≤ (9 * (1 / η)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hM.le.trans h_iterate_mono) 2
        _ = 81 * (1 / η) ^ 2 := by ring
        _ ≤ 10 ^ 50 * (1 / η) ^ 2 := by gcongr; norm_num
        _ ≤ X := h_x_lower_bound_2
        _ < p := h_pow_bound_10
    exact_mod_cast hM2.le
  · set q : ℝ := (p : ℝ) ^ (1 / 8 : ℝ) with h_def_q
    have z_sub_x_ne_zero : X ^ (8 : ℝ) ≤ p := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, rpow_natCast]
      exact le_trans (pow_le_pow_right₀ hX1 (by omega : 8 ≤ 8 * (γ + 1))) hp.le
    have hq : X ≤ q := by
      calc X = (X ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := by
            rw [← rpow_mul (by linarith)]; norm_num
        _ ≤ q := rpow_le_rpow (by positivity) z_sub_x_ne_zero (by norm_num)
    have integral_valued_implies_bounded_denominator : 1 ≤ q := hX1.trans hq
    have norm_inv_two_rat_le_one : (p : ℝ) ^ (1 / 4 : ℝ) = q ^ 2 := by
      rw [h_def_q, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
    have h_poly_ineq_2 : ((p : ℝ) ^ (1 / 24 : ℝ)) ^ 3 = q := by
      rw [h_def_q, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
    have nonvanishing_log_representation : log p ≤ (p : ℝ) ^ (1 / 24 : ℝ) / (1 / 24) :=
      log_le_rpow_div (by positivity) (by norm_num)
    have h_constants_bound : log p ^ 3 ≤ 24 ^ 3 * q := by
      calc log p ^ 3 ≤ ((p : ℝ) ^ (1 / 24 : ℝ) / (1 / 24)) ^ 3 :=
            pow_le_pow_left₀ (log_nonneg hp1) nonvanishing_log_representation 3
        _ = 24 ^ 3 * q := by rw [div_pow, h_poly_ineq_2]; ring
    have h_intro_50 : 10 ^ 50 ≤ η * q := by
      calc (10 : ℝ) ^ 50 ≤ 10 ^ 50 * (1 / η) := by linarith
        _ = η * (10 ^ 50 * (1 / η) ^ 2) := by field_simp
        _ ≤ η * X := mul_le_mul_of_nonneg_left h_x_lower_bound_2 h_cc_nonzero.le
        _ ≤ η * q := mul_le_mul_of_nonneg_left hq h_cc_nonzero.le
    rw [norm_inv_two_rat_le_one]
    calc 10 ^ 40 * (log p ^ 3 + 1) ≤ 10 ^ 40 * (24 ^ 3 * q + q) := by linarith
      _ ≤ 10 ^ 50 * q := by linarith
      _ ≤ η * q * q := mul_le_mul_of_nonneg_right h_intro_50 (by linarith)
      _ = η * q ^ 2 := by ring

end valuation_height_bounds_3
