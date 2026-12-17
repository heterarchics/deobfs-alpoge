module
public import Proofs.step_count_height_bounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.bounded_index_compression.logarithmic_bound_chain

open spectral_character_approximation.main_sieve_estimate

theorem log_lower_bound_5000 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) : (5000 : ℝ) ≤ Real.log T := by
  have eval_sum_result : (1 : ℝ) ≤ Real.log 10 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact (Real.exp_one_lt_d9.trans (by norm_num)).le
  have h1 := Real.log_le_log (by positivity) hT
  rw [Real.log_pow] at h1
  have h2 : (5000 : ℝ) * 1 ≤ ((5000 : ℕ) : ℝ) * Real.log 10 := by
    push_cast; exact mul_le_mul_of_nonneg_left eval_sum_result (by norm_num)
  linarith

theorem power_le_two_pow_N {T : ℝ} (hT : 0 < T) (nonvanishing_log_representation : 0 ≤ Real.log T) {a n N : ℕ}
    (h : ((2 * a : ℕ) : ℝ) * Real.log T ≤ n) (hN : n ≤ N) : T ^ a ≤ (2 : ℝ) ^ N := by
  have linear_le_tower : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have e1 : T ^ a = Real.exp (a * Real.log T) := by
    rw [← Real.exp_log (pow_pos hT a), Real.log_pow]
  have e2 : (2 : ℝ) ^ N = Real.exp (N * Real.log 2) := by
    rw [← Real.exp_log (pow_pos two_pos N), Real.log_pow]
  rw [e1, e2]
  apply Real.exp_le_exp.mpr
  have hN' : (n : ℝ) ≤ N := Nat.cast_le.mpr hN
  have h3 : (N : ℝ) * (1 / 2) ≤ N * Real.log 2 := mul_le_mul_of_nonneg_left linear_le_tower (Nat.cast_nonneg _)
  push_cast at h
  linarith

theorem plus_one_le_logarithmic_bound_chain {n : ℕ} {witt_vector_root_data : ℝ} (hn : (n : ℝ) * 5000 ≤ witt_vector_root_data) (h_diff_in_ideal_2 : 100 ≤ witt_vector_root_data) :
    (ceiling_step_count (1 / 20) n : ℝ) + 1 ≤ witt_vector_root_data := by
  have h1 : (ceiling_step_count (1 / 20) n : ℝ) < 60 * (n : ℝ) / (1 / 20) + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : 60 * (n : ℝ) / (1 / 20) = 1200 * n := by ring
  linarith

theorem card_le_theta_sq {Φ : Type} [Fintype Φ] {n : ℕ} {Θ : ℝ}
    (hM : (Fintype.card (Φ × Fin (n + 1)) : ℝ) ≤ Θ) (hr : (ceiling_step_count (1 / 20) n : ℝ) + 1 ≤ Θ) :
    (Fintype.card (integral_section_main Φ (1 / 20) n) : ℝ) ≤ Θ ^ 2 := by
  show (Fintype.card ((Φ × Fin (n + 1)) × Fin (ceiling_step_count (1 / 20) n + 1)) : ℝ) ≤ Θ ^ 2
  simp only [Fintype.card_prod, Fintype.card_fin] at hM ⊢
  push_cast at hM ⊢
  rw [pow_two]
  exact mul_le_mul hM hr (by positivity) (le_trans (by positivity) hM)

theorem times_eta_le_log2_plus_eta {η : ℝ} (hη : 0 < η) : ((log_two_over_eta_ceil η : ℤ) : ℝ) * η ≤ Real.log 2 + η := by
  have h1 := Int.ceil_lt_add_one (Real.log 2 / η)
  unfold log_two_over_eta_ceil
  have h2 : ((⌈Real.log 2 / η⌉ : ℤ) : ℝ) * η < (Real.log 2 / η + 1) * η := mul_lt_mul_of_pos_right h1 hη
  rw [add_mul, div_mul_cancel₀ _ hη.ne'] at h2
  linarith

theorem exp_eta_le_five_half {η : ℝ} (hη : 0 < η) (eta_bound : η ≤ 1 / 10000) : Real.exp (((log_two_over_eta_ceil η : ℤ) : ℝ) * η) ≤ 5 / 2 := by
  have h_exp_eta_le : Real.exp η ≤ 5 / 4 := by
    have h1 : η ≤ Real.log (5 / 4) := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
      norm_num at this
      linarith
    calc Real.exp η ≤ Real.exp (Real.log (5 / 4)) := Real.exp_le_exp.mpr h1
      _ = 5 / 4 := Real.exp_log (by norm_num)
  calc _ ≤ Real.exp (Real.log 2 + η) := Real.exp_le_exp.mpr (times_eta_le_log2_plus_eta hη)
    _ = 2 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ 5 / 2 := by linarith

theorem floor_eta_le_theta_plus_one {η Θ : ℝ} (hη : 0 < η) (h_inv_eta_le_theta : η⁻¹ ≤ Θ) : ((log_two_over_eta_ceil η : ℤ) : ℝ) ≤ Θ + 1 := by
  have h1 := Int.ceil_lt_add_one (Real.log 2 / η)
  have hl : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have h2 : Real.log 2 / η ≤ Θ := by
    rw [div_eq_mul_inv]
    calc Real.log 2 * η⁻¹ ≤ 1 * Θ := mul_le_mul hl h_inv_eta_le_theta (inv_nonneg.mpr hη.le) (by norm_num)
      _ = Θ := one_mul Θ
  unfold log_two_over_eta_ceil
  linarith

theorem neg_k0_le_theta_sq {η Θ : ℝ} {k₀ : ℤ} (hη : 0 < η) (h_inv_eta_le_theta : η⁻¹ ≤ Θ) (hk : k₀ ≤ 0)
    (hX : Real.exp (-(k₀ * η)) ≤ Θ) : -(k₀ : ℝ) ≤ Θ ^ 2 := by
  have hk' : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hk
  have h0 : (0 : ℝ) ≤ -((k₀ : ℝ) * η) := by nlinarith
  have h1 : -((k₀ : ℝ) * η) ≤ Θ := by
    have h3 := Real.log_le_sub_one_of_pos (Real.exp_pos (-((k₀ : ℝ) * η)))
    rw [Real.log_exp] at h3
    linarith
  have h2 : -(k₀ : ℝ) = -((k₀ : ℝ) * η) * η⁻¹ := by field_simp
  rw [h2, pow_two]
  exact mul_le_mul h1 h_inv_eta_le_theta (inv_nonneg.mpr hη.le) (le_trans h0 h1)

theorem ceiling_eta_minus_k0_le_T {η Θ T : ℝ} {k₀ : ℤ} (hη : 0 < η) (h_inv_eta_le_theta : η⁻¹ ≤ Θ) (hk : k₀ ≤ 0)
    (hX : Real.exp (-(k₀ * η)) ≤ Θ) (hΘ : 3 ≤ Θ) (hT : Θ ^ 3 ≤ T) : ((log_two_over_eta_ceil η - k₀ : ℤ) : ℝ) ≤ T := by
  have h1 := floor_eta_le_theta_plus_one hη h_inv_eta_le_theta
  have h2 := neg_k0_le_theta_sq hη h_inv_eta_le_theta hk hX
  push_cast
  nlinarith

theorem nat_ceil_bounds_for_3X {X : ℝ} (hX : 1 ≤ X) {q₀ : ℕ} (hlo : ⌈3 * X⌉₊ < q₀) (hhi : q₀ ≤ 2 * ⌈3 * X⌉₊) :
    3 * X < q₀ ∧ (q₀ : ℝ) ≤ 8 * X := by
  refine ⟨lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hlo), ?_⟩
  have h1 : (q₀ : ℝ) ≤ 2 * (⌈3 * X⌉₊ : ℕ) := by exact_mod_cast hhi
  have h2 : ((⌈3 * X⌉₊ : ℕ) : ℝ) < 3 * X + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith

theorem exp_ceiling_eta_minus_k0_le_q0 {η T : ℝ} {k₀ : ℤ} {q₀ : ℕ} (hη : 0 < η) (eta_bound : η ≤ 1 / 10000)
    (hq : 3 * Real.exp (-(k₀ * η)) < q₀) (hT : 10 ≤ T) :
    Real.exp ((((log_two_over_eta_ceil η : ℤ) : ℝ) - k₀) * η) ≤ q₀ * (1 - 1 / T) := by
  have e1 : Real.exp ((((log_two_over_eta_ceil η : ℤ) : ℝ) - k₀) * η) =
      Real.exp (((log_two_over_eta_ceil η : ℤ) : ℝ) * η) * Real.exp (-(k₀ * η)) := by
    rw [← Real.exp_add]; ring_nf
  have t_plus_s1_ne : 1 / T ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hT
  have hX := Real.exp_pos (-(k₀ * η))
  rw [e1]
  calc Real.exp (((log_two_over_eta_ceil η : ℤ) : ℝ) * η) * Real.exp (-(k₀ * η)) ≤ 5 / 2 * Real.exp (-(k₀ * η)) :=
        mul_le_mul_of_nonneg_right (exp_eta_le_five_half hη eta_bound) hX.le
    _ ≤ 3 * Real.exp (-(k₀ * η)) * (1 - 1 / 10) := by nlinarith
    _ ≤ q₀ * (1 - 1 / T) := mul_le_mul hq.le (by linarith) (by norm_num) (by positivity)

theorem inverse_exp_k0_eta_le_tau {h T τ η : ℝ} {k₀ : ℤ} (hh : 0 < h) (hτ : T * h⁻¹ ≤ τ) (hX : Real.exp (-(k₀ * η)) ≤ T) :
    (h * Real.exp (k₀ * η))⁻¹ ≤ τ := by
  rw [mul_inv, ← Real.exp_neg]
  calc h⁻¹ * Real.exp (-(k₀ * η)) ≤ h⁻¹ * T := mul_le_mul_of_nonneg_left hX (inv_nonneg.mpr hh.le)
    _ = T * h⁻¹ := mul_comm _ _
    _ ≤ τ := hτ

theorem U_minus_3Theta2_plus_30logT_le_T4 {U Θ T t : ℝ} (hU : U ≤ t / 2) (htT : t ^ 2 ≤ T) (ht : 400 ≤ t) (nonvanishing_log_representation : Real.log T ≤ t)
    (hΘ : 0 ≤ Θ) : U - 3 * Θ ^ 2 + 30 * Real.log T ≤ T / 4 := by
  nlinarith

theorem linear_bound_with_c_times_w {n : ℕ} {c box_nat h_lattice_le_t : ℝ} (hc : c * h_lattice_le_t ≤ n) (hn : (2 : ℝ) ≤ n) (hY : 1 ≤ box_nat) :
    ((n : ℝ) + 2) * box_nat + c * h_lattice_le_t ≤ 3 * n * box_nat := by
  nlinarith


theorem linear_log_cubic_bound {e T : ℝ} {a C : ℕ} (he : e ≤ (T ^ C)⁻¹) (hC : a ≤ C) (hT : 1 ≤ T) : e ≤ (T ^ a)⁻¹ :=
  he.trans (inv_anti₀ (pow_pos (by linarith) a) (pow_le_pow_right₀ hT hC))

theorem sqrt_le_upper_bound {n t : ℝ} (hn : 1 ≤ n) (ht : n ≤ t) : Real.sqrt n ≤ t := by
  have : Real.sqrt n ≤ n := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  linarith

theorem pow_two_mul_mono {T : ℝ} {a e N E : ℕ} (h : T ^ a ≤ (2 : ℝ) ^ N) (hE : e + N = E) :
    ((2 ^ e : ℕ) : ℝ) * T ^ a ≤ ((2 ^ E : ℕ) : ℝ) := by
  rw [← hE]
  push_cast
  rw [pow_add]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem log_two_pow (E : ℕ) : Real.log ((2 ^ E : ℕ) : ℝ) = E * Real.log 2 := by
  push_cast
  rw [Real.log_pow]

theorem n_log_q0_plus_cw_le_log_two_pow_E {n e E q₀ : ℕ} {X c h_lattice_le_t : ℝ} (hq₀ : 0 < q₀) (hq : (q₀ : ℝ) ≤ 8 * X) (hc : c * h_lattice_le_t ≤ n)
    (hX : (n : ℝ) * Real.log (8 * X) + n ≤ e * Real.log 2) (hE : e ≤ E) :
    (n : ℝ) * Real.log q₀ + c * h_lattice_le_t ≤ Real.log ((2 ^ E : ℕ) : ℝ) := by
  rw [log_two_pow]
  have h1 : Real.log q₀ ≤ Real.log (8 * X) := Real.log_le_log (by exact_mod_cast hq₀) hq
  have h2 : (n : ℝ) * Real.log q₀ ≤ n * Real.log (8 * X) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have h3 : (e : ℝ) * Real.log 2 ≤ E * Real.log 2 :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hE) (Real.log_nonneg (by norm_num))
  linarith

theorem n_lq_plus_cw_le_3nY {n : ℕ} {lq c h_lattice_le_t box_nat : ℝ} (hq : lq ≤ box_nat) (hc : c * h_lattice_le_t ≤ n) (hY : 1 ≤ box_nat) :
    (n : ℝ) * lq + c * h_lattice_le_t ≤ 3 * n * box_nat := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h1 : (n : ℝ) * lq ≤ n * box_nat := mul_le_mul_of_nonneg_left hq hn
  have h2 : (n : ℝ) * 1 ≤ n * box_nat := mul_le_mul_of_nonneg_left hY hn
  nlinarith

theorem a_plus_b_le_U_minus_3Theta2 {a b U Θ : ℝ} (ha : a ≤ 3 * Θ) (hb : b ≤ 3 * Θ) (hU : Θ ^ 8 / 16 ≤ U)
    (z_sub_x_ne_zero : 10 ^ 6 * Θ ^ 2 ≤ Θ ^ 8) (h2 : 100 * Θ ≤ Θ ^ 2) : a + b ≤ U - 3 * Θ ^ 2 := by
  nlinarith

theorem U_minus_3Theta2_plus_30logT_le_t {U Θ T t : ℝ} (hU : U ≤ t / 2) (nonvanishing_log_representation : Real.log T ≤ Θ) (ht : 60 * Θ ≤ t) (hΘ : 0 ≤ Θ) :
    U - 3 * Θ ^ 2 + 30 * Real.log T ≤ t := by
  nlinarith

theorem we_bound_product_inequalities {W E : ℕ} {Θ : ℝ} (hW : (W : ℝ) ≤ Θ ^ 2) (hE : (E : ℝ) * Real.log 2 ≤ Θ) (hΘ : 100 ≤ Θ) :
    (1 : ℝ) ≤ (W : ℝ) * E + 1 ∧ (W : ℝ) * E + 1 ≤ Θ ^ 4 ∧
      (W : ℝ) * (E * Real.log 2) ≤ ((W : ℝ) * E + 1) ^ 2 := by
  have linear_le_tower : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h_log_two_2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have h_w_nonneg_2 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have h_e_eq_zero : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have implies_euclidean_plane : (E : ℝ) ≤ 2 * Θ := by nlinarith
  have h_w_le_lift : (W : ℝ) * E ≤ Θ ^ 2 * (2 * Θ) := mul_le_mul hW implies_euclidean_plane h_e_eq_zero (by positivity)
  refine ⟨by nlinarith, ?_, ?_⟩
  · have bounded_rational_projection_from_linear_map : Θ ^ 4 = Θ * Θ ^ 3 := by ring
    have h3 : (1 : ℝ) ≤ Θ ^ 3 := one_le_pow₀ (by linarith)
    have lam_ge_hundred : 100 * Θ ^ 3 ≤ Θ * Θ ^ 3  := mul_le_mul_of_nonneg_right hΘ (by positivity)
    have eval_rename_sum_inr_eq_aeval_map : Θ ^ 2 * (2 * Θ) = 2 * Θ ^ 3 := by ring
    rw [bounded_rational_projection_from_linear_map]
    linarith
  · have h1 : (W : ℝ) * (E * Real.log 2) ≤ W * E := by
      have := mul_le_mul_of_nonneg_left h_log_two_2 h_e_eq_zero
      nlinarith
    nlinarith

theorem sqrt_power_bound {θ s T Θ : ℝ} (h_siegel_exists : 0 ≤ θ) (hθ : θ ≤ 1) (hs1 : 1 ≤ s) (hs : s ≤ Θ ^ 4) (hT : 1 ≤ T)
    (nonvanishing_log_representation : Real.log T ≤ Θ) (hΘ : 100 ≤ Θ) :
    (Θ ^ 2) ^ 6 + 20 * (θ + 1) * s * (1 + Real.log (s / T⁻¹)) + 3 ≤ Θ ^ 13 := by
  have h_log_card_bound_5 : Real.log (s / T⁻¹) ≤ s - 1 + Θ := by
    rw [div_inv_eq_mul, Real.log_mul (by linarith) (by linarith : (0 : ℝ) < T).ne']
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < s)
    linarith
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h4 : Θ ≤ Θ ^ 4 := le_self_pow₀ h_defect_lower_bound (by norm_num)
  have hb : 1 + Real.log (s / T⁻¹) ≤ 2 * Θ ^ 4 := by linarith
  have corollary_Q : 0 ≤ 1 + Real.log (s / T⁻¹) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ s / T⁻¹ by
      rw [div_inv_eq_mul]; exact one_le_mul_of_one_le_of_one_le hs1 hT)
    linarith
  have h_pow_le_pow_48 : 20 * (θ + 1) * s * (1 + Real.log (s / T⁻¹)) ≤ 40 * Θ ^ 4 * (2 * Θ ^ 4) := by
    have e1 : 20 * (θ + 1) * s ≤ 40 * Θ ^ 4 := by nlinarith
    exact mul_le_mul e1 hb corollary_Q (by positivity)
  have z_sub_x_ne_zero : Θ ^ 8 ≤ Θ ^ 12 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
  have h0 : (1 : ℝ) ≤ Θ ^ 8 := one_le_pow₀ h_defect_lower_bound
  have dot_product_expand : Θ ^ 13 = Θ * Θ ^ 12 := by ring
  have h_off_diag_zero_2 : (Θ ^ 2) ^ 6 = Θ ^ 12 := by ring
  have opaque_ten_hypothesis_implication_chain : 40 * Θ ^ 4 * (2 * Θ ^ 4) = 80 * Θ ^ 8 := by ring
  rw [dot_product_expand, h_off_diag_zero_2]
  nlinarith

theorem polynomial_bound_with_theta_times {θ s T Θ : ℝ} (h_siegel_exists : 0 ≤ θ) (hθ : θ ≤ 1) (hs1 : 1 ≤ s) (hs : s ≤ Θ ^ 4) (hT : 1 ≤ T)
    (nonvanishing_log_representation : Real.log T ≤ Θ) (hΘ : 100 ≤ Θ) :
    (Θ ^ 2) ^ 6 + 20 * θ * s * (1 + Real.log (s / T⁻¹)) + 1 ≤ Θ ^ 13 := by
  have hr := sqrt_power_bound h_siegel_exists hθ hs1 hs hT nonvanishing_log_representation hΘ
  have corollary_Q : 0 ≤ 1 + Real.log (s / T⁻¹) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ s / T⁻¹ by
      rw [div_inv_eq_mul]; exact one_le_mul_of_one_le_of_one_le hs1 hT)
    linarith
  have : 0 ≤ s * (1 + Real.log (s / T⁻¹)) := mul_nonneg (by linarith) corollary_Q
  nlinarith

theorem linear_bound_via_upper_estimate {a U Θ : ℝ} (ha : a ≤ 50 * Θ) (hU : Θ ^ 8 / 16 ≤ U) (z_sub_x_ne_zero : 10 ^ 6 * Θ ^ 2 ≤ Θ ^ 8)
    (h2 : 100 * Θ ≤ Θ ^ 2) : a ≤ U - 3 * Θ ^ 2 := by
  nlinarith

theorem exists_natural_with_log_bounds {A lo U : ℝ} (hA : 1 ≤ A) (hAU : Real.log A ≤ U - 1) (hlo : lo ≤ U - 1) :
    ∃ Q : ℕ, 0 < Q ∧ A ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ U := by
  have hM1 : 1 ≤ max A (Real.exp lo) := hA.trans (le_max_left _ _)
  have m_pos_2 : 0 < max A (Real.exp lo) := by linarith
  refine ⟨⌈max A (Real.exp lo)⌉₊, Nat.ceil_pos.mpr m_pos_2, (le_max_left _ _).trans (Nat.le_ceil _), ?_, ?_⟩
  · have hle : Real.exp lo ≤ (⌈max A (Real.exp lo)⌉₊ : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
    calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos lo) hle
  · have norm_inv_two_complex_le_one : (⌈max A (Real.exp lo)⌉₊ : ℝ) ≤ 2 * max A (Real.exp lo) := by
      have := Nat.ceil_lt_add_one m_pos_2.le; linarith
    have hcpos : (0 : ℝ) < (⌈max A (Real.exp lo)⌉₊ : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr m_pos_2)
    have h_log_nonneg_16 : Real.log (max A (Real.exp lo)) ≤ U - 1 := by
      rcases le_total A (Real.exp lo) with hh | hh
      · rw [max_eq_right hh, Real.log_exp]; exact hlo
      · rw [max_eq_left hh]; exact hAU
    have linear_le_tower : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    calc Real.log (⌈max A (Real.exp lo)⌉₊ : ℝ) ≤ Real.log (2 * max A (Real.exp lo)) := Real.log_le_log hcpos norm_inv_two_complex_le_one
      _ = Real.log 2 + Real.log (max A (Real.exp lo)) := Real.log_mul (by norm_num) m_pos_2.ne'
      _ ≤ U := by linarith

theorem energy_nonnegativity {ν M E : ℝ} (hM : 1 ≤ M) (h : ν ^ 2 ≤ M * E) : 0 ≤ E := by
  nlinarith [sq_nonneg ν]

theorem ceiling_power_bound_logarithmic_bound_chain {C Θ : ℝ} (hΘ : 2 ≤ Θ) : C ≤ Θ ^ ⌈C⌉₊ := by
  have h1 : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  have h2 : (⌈C⌉₊ : ℝ) ≤ 2 ^ ⌈C⌉₊ := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h3 : (2 : ℝ) ^ ⌈C⌉₊ ≤ Θ ^ ⌈C⌉₊ := pow_le_pow_left₀ (by norm_num) hΘ _
  linarith

theorem combined_bound_with_inverse_T {R o θ s T Θ : ℝ} (hR : R ≤ (Θ ^ 2) ^ 6) (ho : o ≤ Θ ^ 2 + 1) (h_siegel_exists : 0 ≤ θ) (hθ : θ ≤ 1)
    (hs1 : 1 ≤ s) (hs : s ≤ Θ ^ 4) (hT : 1 ≤ T) (nonvanishing_log_representation : Real.log T ≤ Θ) (hΘ : 100 ≤ Θ) (h_t_bound_7 : Θ ^ 28 ≤ T) :
    R + 20 * θ * s * (1 + Real.log (s / T⁻¹)) + 1 + (o + (2 * θ + 3) * T⁻¹) ≤ T ^ (1 / 2 : ℝ) := by
  have hr := sqrt_power_bound h_siegel_exists hθ hs1 hs hT nonvanishing_log_representation hΘ
  have corollary_Q : 0 ≤ 1 + Real.log (s / T⁻¹) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ s / T⁻¹ by
      rw [div_inv_eq_mul]; exact one_le_mul_of_one_le_of_one_le hs1 hT)
    linarith
  have h1 : 20 * θ * s * (1 + Real.log (s / T⁻¹)) ≤ 20 * (θ + 1) * s * (1 + Real.log (s / T⁻¹)) := by
    have : 0 ≤ s * (1 + Real.log (s / T⁻¹)) := mul_nonneg (by linarith) corollary_Q
    nlinarith
  have hTi : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h2 : Θ ^ 2 ≤ Θ ^ 13 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
  have h13 : 2 * Θ ^ 13 ≤ Θ ^ 14 := by
    have e : Θ ^ 14 = Θ * Θ ^ 13 := by ring
    rw [e]; nlinarith [one_le_pow₀ (n := 13) h_defect_lower_bound]
  have hsq : Θ ^ 14 ≤ T ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by positivity) (by linarith)]
    calc (Θ ^ 14) ^ 2 = Θ ^ 28 := by ring
      _ ≤ T := h_t_bound_7
  have h_last_5 : (2 * θ + 3) * T⁻¹ ≤ 5 := by
    have : (2 * θ + 3) * T⁻¹ ≤ 5 * 1 := mul_le_mul (by linarith) hTi (inv_nonneg.mpr (by linarith)) (by norm_num)
    linarith
  have h_ten_le_pow13 : (10 : ℝ) ≤ Θ ^ 13 := le_trans (by linarith) (le_self_pow₀ h_defect_lower_bound (by norm_num : (13 : ℕ) ≠ 0))
  nlinarith

end spectral_character_approximation.main_sieve_estimate.bounded_index_compression.logarithmic_bound_chain

end
