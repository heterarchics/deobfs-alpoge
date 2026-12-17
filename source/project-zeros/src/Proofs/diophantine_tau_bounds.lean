module
public import Proofs.entropy_error_term_bounds

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.diophantine_approximation_bounds_4

theorem at_power {S t u c r : ℝ} {k Y P d H : ℕ} (hS : 100 ≤ S) (hu : S⁻¹ = u) (hc : c ^ 10 ≤ S)
    (hc1 : 100 ≤ c) (moller_column_decomposition : 1 ≤ d) (ht : S ^ (300 * d) ≤ t) (hk : S ^ (300 * d) ≤ (k : ℝ))
    (hY : ((k : ℝ) * t) ^ (300 * d) ≤ Y) (h_diag : Y < P) (sc_inv_t_pow_a : r = (Y : ℝ) ^ ((d : ℝ)⁻¹))
    (d_n_times_sum_squared_plus_one : H = ⌊r * u ^ 200⌋₊) :
    (1 ≤ H ∧ k ≤ H ∧ 2 * H ^ d + k + 1 ≤ P ∧ 3 * c ^ 2 * (H : ℝ) ≤ r ∧
      (2 * c ^ 3 * (H : ℝ)) ^ d < P ∧ 2 * c * r ≤ (Y : ℝ) ^ 2) ∧
      (1 : ℝ) ≤ H ∧ (k : ℝ) ^ 4 * S ^ 800 ≤ 2 * H ∧ r * u ^ 200 ≤ 2 * H ∧ 0 ≤ r ∧ S ^ 1000 ≤ Y := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have moller_character_formula : (1 : ℝ) ≤ d := by exact_mod_cast moller_column_decomposition
  have h_det_ne_zero_4 : d ≠ 0 := by omega
  have hSd : S ^ 300 ≤ S ^ (300 * d) := pow_le_pow_right₀ hS1 (by omega)
  have ht' : S ^ 300 ≤ t := hSd.trans ht
  have hk' : S ^ 300 ≤ (k : ℝ) := hSd.trans hk
  have main_implication : S ≤ S ^ 300 := le_self_pow₀ hS1 (by norm_num)
  have from_membership : (1 : ℝ) ≤ k := by linarith
  have height_eq_one_when_in_ring : 1 ≤ t := by linarith
  have iterate_lower_bound : (1 : ℝ) ≤ k * t := one_le_mul_of_one_le_of_one_le from_membership height_eq_one_when_in_ring
  have h_r_bound_le_qy : (1 : ℝ) ≤ Y := le_trans (one_le_pow₀ iterate_lower_bound) hY
  have cover_by_balls : S * u = 1 := by rw [← hu]; exact mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 < u := by rw [← hu]; exact inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_right hS hu0.le]
  have F_a_relation : ∀ a b : ℕ, S ^ (b + a) * u ^ a = S ^ b := fun a b => by
    rw [pow_add, mul_assoc, ← mul_pow, cover_by_balls, one_pow, mul_one]
  have boundary_chain_succ : ∀ b : ℕ, S * u ^ (b + 1) = u ^ b := fun b => by
    rw [pow_add, pow_one, mul_comm (u ^ b), ← mul_assoc, cover_by_balls, one_mul]
  have bound_monotone_exponent : ∀ m m' : ℕ, m ≤ m' → u ^ m' ≤ u ^ m := fun m m' h =>
    pow_le_pow_of_le_one hu0.le (by linarith) h
  have hc0 : 0 ≤ c := by linarith
  have imag_lower_bound : c ≤ S := (le_self_pow₀ (by linarith) (by norm_num : 10 ≠ 0)).trans hc
  have norm_inv_two_complex_le_one : c ^ 2 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 10)).trans hc
  have h_kt_pos : (0 : ℝ) ≤ k * t := by linarith
  have theorem_implies : S ^ 600 ≤ (k : ℝ) * t := by
    have e : S ^ 600 = S ^ 300 * S ^ 300 := by rw [← pow_add]
    rw [e]; exact mul_le_mul hk' ht' (by positivity) (by positivity)
  have cube_power_bound : ((k : ℝ) * t) ^ 300 ≤ r := by
    have e : (((k : ℝ) * t) ^ 300) ^ d ≤ Y := by rw [← pow_mul]; exact hY
    rw [sc_inv_t_pow_a]
    calc ((k : ℝ) * t) ^ 300 = ((((k : ℝ) * t) ^ 300) ^ d) ^ ((d : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (pow_nonneg h_kt_pos _) h_det_ne_zero_4).symm
      _ ≤ (Y : ℝ) ^ ((d : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg (pow_nonneg h_kt_pos _) _) e (by positivity)
  have h_div_mul_cancel : r ≤ Y := by
    rw [sc_inv_t_pow_a]
    calc (Y : ℝ) ^ ((d : ℝ)⁻¹) ≤ (Y : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h_r_bound_le_qy (inv_le_one_of_one_le₀ moller_character_formula)
      _ = Y := Real.rpow_one _
  have hrd : r ^ d = Y := by rw [sc_inv_t_pow_a]; exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) h_det_ne_zero_4
  have hr0 : 0 ≤ r := by rw [sc_inv_t_pow_a]; positivity
  have hrk : (k : ℝ) ^ 4 * S ^ 1000 ≤ r := by
    have e1 : (k : ℝ) ^ 4 ≤ ((k : ℝ) * t) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) height_eq_one_when_in_ring) 4
    have e2 : S ^ 1000 ≤ ((k : ℝ) * t) ^ 296 :=
      calc S ^ 1000 ≤ S ^ (600 * 296) := pow_le_pow_right₀ hS1 (by norm_num)
        _ = (S ^ 600) ^ 296 := pow_mul S 600 296
        _ ≤ ((k : ℝ) * t) ^ 296 := pow_le_pow_left₀ (by positivity) theorem_implies 296
    calc (k : ℝ) ^ 4 * S ^ 1000 ≤ ((k : ℝ) * t) ^ 4 * ((k : ℝ) * t) ^ 296 :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = ((k : ℝ) * t) ^ 300 := by rw [← pow_add]
      _ ≤ r := cube_power_bound
  have tk_plus_one_le : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ from_membership (by norm_num)
  have h_one_le_pow_34 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ from_membership
  have h_le_pow : S ≤ S ^ 1000 := le_self_pow₀ hS1 (by norm_num)
  have h_root_mono : S ^ 1000 ≤ r := le_trans (le_mul_of_one_le_left (by positivity) h_one_le_pow_34) hrk
  have h_power_le_y : S ^ 1000 ≤ Y := h_root_mono.trans h_div_mul_cancel
  have log_height_nonneg : (0 : ℝ) < Y := by linarith
  have h_commutator_mem : 100 * (k : ℝ) ≤ Y := by
    have := mul_le_mul tk_plus_one_le (show (100 : ℝ) ≤ S ^ 1000 by linarith) (by norm_num) (by positivity)
    linarith
  have hh : (k : ℝ) ^ 4 * S ^ 800 ≤ r * u ^ 200 := by
    have e2 : S ^ 1000 * u ^ 200 = S ^ 800 := F_a_relation 200 800
    calc (k : ℝ) ^ 4 * S ^ 800 = (k : ℝ) ^ 4 * S ^ 1000 * u ^ 200 := by rw [mul_assoc, e2]
      _ ≤ r * u ^ 200 := mul_le_mul_of_nonneg_right hrk (pow_nonneg hu0.le 200)
  have pow_lower_bound : (100 : ℝ) ≤ S ^ 800 := le_trans hS (le_self_pow₀ hS1 (by norm_num))
  have h_k4_le_k4 : (k : ℝ) ^ 4 * 100 ≤ (k : ℝ) ^ 4 * S ^ 800 :=
    mul_le_mul_of_nonneg_left pow_lower_bound (by positivity)
  have h_infimum : (100 : ℝ) ≤ r * u ^ 200 := by linarith
  have hH : (H : ℝ) ≤ r * u ^ 200 := by
    rw [d_n_times_sum_squared_plus_one]; exact Nat.floor_le (mul_nonneg hr0 (pow_nonneg hu0.le _))
  have h_apply_3 : r * u ^ 200 < (H : ℝ) + 1 := by rw [d_n_times_sum_squared_plus_one]; exact Nat.lt_floor_add_one _
  have one_le_h : (1 : ℝ) ≤ H := by linarith
  have l_maps_to_zero : (k : ℝ) ^ 4 * S ^ 800 ≤ 2 * H := by linarith
  have h_diff_on_ball_2 : (H : ℝ) ^ d ≤ Y * u ^ 200 :=
    calc (H : ℝ) ^ d ≤ (r * u ^ 200) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hH d
      _ = r ^ d * u ^ (200 * d) := by rw [mul_pow, ← pow_mul]
      _ = Y * u ^ (200 * d) := by rw [hrd]
      _ ≤ Y * u ^ 200 := mul_le_mul_of_nonneg_left (bound_monotone_exponent 200 (200 * d) (by omega)) log_height_nonneg.le
  have h_pow_bound_23 : u ^ 200 ≤ 1 / 100 := by
    have := bound_monotone_exponent 1 200 (by norm_num); rw [pow_one] at this; linarith
  have choice_2_aI1_n1_le_k0_2T : 1 ≤ H := by exact_mod_cast one_le_h
  have choice_a_n1_bound : k ≤ H := by rw [d_n_times_sum_squared_plus_one]; apply Nat.le_floor; linarith
  have card_le_two_pow_T : 2 * H ^ d + k + 1 ≤ P := by
    have h_y_plus_one : Y + 1 ≤ P := h_diag
    have y_plus_one_le_p : (Y : ℝ) + 1 ≤ P := by exact_mod_cast h_y_plus_one
    have e1 := mul_le_mul_of_nonneg_left h_pow_bound_23 log_height_nonneg.le
    exact_mod_cast (show 2 * (H : ℝ) ^ d + k + 1 ≤ P by linarith)
  have choice_complex_product_le : 3 * c ^ 2 * (H : ℝ) ≤ r := by
    have e1 : c ^ 2 * (H : ℝ) ≤ S * (r * u ^ 200) := mul_le_mul norm_inv_two_complex_le_one hH (Nat.cast_nonneg _) hS0.le
    have e : S * u ^ 200 = u ^ 199 := boundary_chain_succ 199
    have e2 : S * (r * u ^ 200) = r * u ^ 199 := by rw [← e]; ring
    have eval_rename_sum_inr_eq_aeval_map : u ^ 199 ≤ 1 / 100 := by
      have := bound_monotone_exponent 1 199 (by norm_num); rw [pow_one] at this; linarith
    have bounded_rational_projection_from_linear_map := mul_le_mul_of_nonneg_left eval_rename_sum_inr_eq_aeval_map hr0
    linarith
  have le_two_pow_T : 2 * c * r ≤ (Y : ℝ) ^ 2 := by
    have h_iter_le : 2 * S ≤ S ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hS0.le
    have hS2 : S ^ 2 ≤ S ^ 1000 := pow_le_pow_right₀ hS1 (by norm_num)
    have c_lt_two_pow : 2 * c ≤ Y := by linarith
    calc 2 * c * r ≤ (Y : ℝ) * Y := mul_le_mul c_lt_two_pow h_div_mul_cancel hr0 log_height_nonneg.le
      _ = (Y : ℝ) ^ 2 := (sq _).symm
  have poly_struct_invariance : (2 * c ^ 3 * (H : ℝ)) ^ d < P := by
    have hc3 : c ^ 3 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num : 3 ≤ 10)).trans hc
    have e0 : 0 ≤ 2 * c ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hc0 3)
    have e1 : 2 * c ^ 3 * (H : ℝ) ≤ 2 * c ^ 3 * (r * u ^ 200) := mul_le_mul_of_nonneg_left hH e0
    have e2 : 2 * c ^ 3 * (r * u ^ 200) = 2 * c ^ 3 * u ^ 200 * r := by ring
    have e : S * u ^ 200 = u ^ 199 := boundary_chain_succ 199
    have eval_rename_sum_inr_eq_aeval_map : 2 * c ^ 3 * u ^ 200 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hc3 (pow_nonneg hu0.le 200)
      have := bound_monotone_exponent 1 199 (by norm_num); rw [pow_one] at this; linarith
    have bounded_rational_projection_from_linear_map : 0 ≤ 2 * c ^ 3 * u ^ 200 := mul_nonneg e0 (pow_nonneg hu0.le _)
    calc (2 * c ^ 3 * (H : ℝ)) ^ d ≤ (2 * c ^ 3 * u ^ 200 * r) ^ d :=
          pow_le_pow_left₀ (mul_nonneg e0 (Nat.cast_nonneg _)) (e1.trans e2.le) d
      _ = (2 * c ^ 3 * u ^ 200) ^ d * r ^ d := mul_pow _ _ _
      _ ≤ 1 * r ^ d := mul_le_mul_of_nonneg_right (pow_le_one₀ bounded_rational_projection_from_linear_map eval_rename_sum_inr_eq_aeval_map) (pow_nonneg hr0 _)
      _ = Y := by rw [one_mul, hrd]
      _ < P := by exact_mod_cast h_diag
  exact ⟨⟨choice_2_aI1_n1_le_k0_2T, choice_a_n1_bound, card_le_two_pow_T, choice_complex_product_le, poly_struct_invariance, le_two_pow_T⟩, one_le_h, l_maps_to_zero, by linarith, hr0, h_power_le_y⟩

theorem tau_eta_upper_bounds {S u c τ η x₀ x₁ l : ℝ} {d : ℕ} (hS : 100 ≤ S) (hu : S⁻¹ = u) (hc : c ^ 10 ≤ S)
    (hc1 : 100 ≤ c) (hd : (d : ℝ) ≤ c) (h_val_bound_8 : 0 ≤ x₀) (h0 : x₀ ≤ u ^ 1000) (eval_sum_result : 0 ≤ x₁)
    (h1 : x₁ ≤ u ^ 1000) (hl : l ≤ S / 2) (h_ring_witness : τ = 4 * x₀ + 4 * d * (8 * c ^ 7 * u ^ 200 + x₁))
    (eη : η = 2 * Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * (2 * l + 2))) :
    0 ≤ τ ∧ τ ≤ u ^ 190 ∧ η ≤ 4 * u ^ 73 := by
  have hS0 : 0 < S := by linarith
  have cover_by_balls : S * u = 1 := by rw [← hu]; exact mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 < u := by rw [← hu]; exact inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_right hS hu0.le]
  have key : ∀ a b : ℕ, S ^ a * u ^ (b + a) = u ^ b := fun a b => by
    rw [pow_add, mul_comm (u ^ b), ← mul_assoc, ← mul_pow, cover_by_balls, one_pow, one_mul]
  have boundary_chain_succ : ∀ b : ℕ, S * u ^ (b + 1) = u ^ b := fun b => by
    have := key 1 b; rwa [pow_one] at this
  have bound_monotone_exponent : ∀ m m' : ℕ, m ≤ m' → u ^ m' ≤ u ^ m := fun m m' h =>
    pow_le_pow_of_le_one hu0.le (by linarith) h
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ m e : ℕ, u ^ (m + e) ≤ u ^ m * (1 / 100) ^ e := fun m e => by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 e) (pow_nonneg hu0.le m)
  have hc0 : 0 ≤ c := by linarith
  have imag_lower_bound : c ≤ S := (le_self_pow₀ (by linarith) (by norm_num : 10 ≠ 0)).trans hc
  have h_cost_monotone : c ^ 7 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num : 7 ≤ 10)).trans hc
  have h_sum_in_span : (d : ℝ) ≤ S := hd.trans imag_lower_bound
  have h_log_height_nonneg_4 : 0 ≤ 8 * c ^ 7 * u ^ 200 + x₁ :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hc0 7)) (pow_nonneg hu0.le 200)) eval_sum_result
  have g_nonzero_tau : 0 ≤ τ := by
    rw [h_ring_witness]; exact add_nonneg (by linarith) (mul_nonneg (by positivity) h_log_height_nonneg_4)
  have hτ : τ ≤ 40 * u ^ 198 := by
    rw [h_ring_witness]
    have e1 : c ^ 7 * u ^ 200 ≤ S * u ^ 200 := mul_le_mul_of_nonneg_right h_cost_monotone (pow_nonneg hu0.le _)
    have hX : 8 * c ^ 7 * u ^ 200 + x₁ ≤ 8 * S * u ^ 200 + u ^ 1000 := by linarith
    have h4 := mul_le_mul (show 4 * (d : ℝ) ≤ 4 * S by linarith) hX h_log_height_nonneg_4 (by linarith)
    have e2 : 4 * S * (8 * S * u ^ 200 + u ^ 1000) = 32 * (S ^ 2 * u ^ 200) + 4 * (S * u ^ 1000) := by
      ring
    have eval_rename_sum_inr_eq_aeval_map : S ^ 2 * u ^ 200 = u ^ 198 := key 2 198
    have bounded_rational_projection_from_linear_map : S * u ^ 1000 = u ^ 999 := boundary_chain_succ 999
    have bounded_height_and_index_main_implication := bound_monotone_exponent 198 999 (by norm_num)
    have nonzero_weight_existence_main_implication_chains_2 := bound_monotone_exponent 198 1000 (by norm_num)
    linarith
  have h_tau_bound_10 : τ ≤ u ^ 196 := by
    have e : u ^ 198 ≤ u ^ 196 * (1 / 100) ^ 2 := aeval_homogeneous_scaling_span_integrality_transcendence 196 2; have := pow_pos hu0 196
    linarith
  have tau_le_pow : τ ≤ u ^ 190 := by
    have e : u ^ 198 ≤ u ^ 190 * (1 / 100) ^ 8 := aeval_homogeneous_scaling_span_integrality_transcendence 190 8; have := pow_pos hu0 190
    linarith
  have hrp : τ ^ ((3 : ℝ) / 4) ≤ u ^ 147 := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (u ^ 196) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow g_nonzero_tau h_tau_bound_10 (by norm_num)
      _ = u ^ 147 := by
          rw [show u ^ 196 = (u ^ 49) ^ 4 by ring, ← Real.rpow_natCast (u ^ 49) 4,
            ← Real.rpow_mul (by positivity)]
          norm_num
          ring
  refine ⟨g_nonzero_tau, tau_le_pow, ?_⟩
  rw [eη]
  have hs : Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * (2 * l + 2)) ≤ 2 * u ^ 73 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by have := pow_pos hu0 73; linarith, ?_⟩
    have e1 : τ * (2 * l + 2) ≤ u ^ 196 * (S + 2) :=
      calc _ ≤ τ * (S + 2) := mul_le_mul_of_nonneg_left (by linarith) g_nonzero_tau
        _ ≤ u ^ 196 * (S + 2) := mul_le_mul_of_nonneg_right h_tau_bound_10 (by linarith)
    have e2 : S * u ^ 196 = u ^ 195 := boundary_chain_succ 195
    have eval_rename_sum_inr_eq_aeval_map := bound_monotone_exponent 148 195 (by norm_num)
    have bounded_rational_projection_from_linear_map := bound_monotone_exponent 148 196 (by norm_num)
    have bounded_height_and_index_main_implication : u ^ 148 ≤ u ^ 147 * (1 / 100) ^ 1 := aeval_homogeneous_scaling_span_integrality_transcendence 147 1
    have nonzero_weight_existence_main_implication_chains_2 := bound_monotone_exponent 146 147 (by norm_num)
    have h_weight : (2 * u ^ 73) ^ 2 = 4 * u ^ 146 := by ring
    rw [h_weight]
    linarith
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation.diophantine_approximation_bounds_4
