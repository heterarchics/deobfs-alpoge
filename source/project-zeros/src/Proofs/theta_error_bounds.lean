module
public import Proofs.log_theta_power_bounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.bounded_index_compression.polynomial_theta_error_bounds

theorem poly_bound_theta_40 {Θ P M n : ℝ} (hΘ : 100 ≤ Θ) (hP0 : 0 ≤ P) (hP : P ≤ Θ) (omega1_relation : 0 ≤ M) (hM : M ≤ Θ) (quadratic_form_real_part_nonnegativity : 0 ≤ n)
    (hn : n ≤ Θ) : P * 2 * (M * (1200 * n + 1)) ≤ Θ ^ 40 := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have e1 : P * 2 * (M * (1200 * n + 1)) ≤ Θ * 2 * (Θ * (1201 * Θ)) := by
    gcongr; linarith
  have e2 : Θ * 2 * (Θ * (1201 * Θ)) ≤ Θ ^ 5 := by
    have : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
    have h3 : 0 ≤ Θ ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this h3]
  exact e1.trans (e2.trans (pow_le_pow_right₀ h1 (by norm_num)))

theorem D1_lt_d {C h M n D r_real Θ : ℝ} (hΘ : 100 ≤ Θ) (spectrum_map_comp : 1 ≤ C) (hc_le_n : C * 10 ^ 7 ≤ n) (hn : n ≤ Θ) (omega1_relation : 0 ≤ M)
    (hM : M ≤ Θ) (hh : 0 ≤ h) (hD0 : 0 ≤ D) (hD : D ≤ h * Θ) (h_arg_2 : 0 ≤ r_real) (nu_map_le_sub : r_real ≤ Θ) :
    (1200 * n + 1) * D + C * h * (M * (1200 * n + 1)) * (1202 * n) * (r_real + 1) ≤ h * Θ ^ 40 := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have quadratic_form_real_part_nonnegativity : 0 ≤ n := by nlinarith
  have e1 : (1200 * n + 1) * D ≤ (1201 * Θ) * (h * Θ) := mul_le_mul (by linarith) hD (by positivity) (by positivity)
  have e2 : C * h * (M * (1200 * n + 1)) * (1202 * n) * (r_real + 1) ≤
      (Θ / 10 ^ 7) * h * (Θ * (1201 * Θ)) * (1202 * Θ) * (2 * Θ) := by
    have hC : C ≤ Θ / 10 ^ 7 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have valuation_compat_3 : 0 ≤ C := by linarith
    gcongr <;> linarith
  have eval_rename_sum_inr_eq_aeval_map : (1201 * Θ) * (h * Θ) + (Θ / 10 ^ 7) * h * (Θ * (1201 * Θ)) * (1202 * Θ) * (2 * Θ) ≤ h * Θ ^ 40 := by
    have : (1201 * Θ) * Θ + (Θ / 10 ^ 7) * (Θ * (1201 * Θ)) * (1202 * Θ) * (2 * Θ) ≤ Θ ^ 5 := by
      have : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
      have h3 : 0 ≤ Θ ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this h3]
    have h5 : Θ ^ 5 ≤ Θ ^ 40 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left (this.trans h5) hh]
  linarith

theorem theta_error_decay_bound {T Θ o : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ) (h_scaled_bound_le_threshold : Θ ^ (10 ^ 6 : ℕ) ≤ T ^ (1 / 10 ^ 5 : ℝ))
    (h_o_nonneg : 0 ≤ o) (ho : o ≤ T ^ (-(3 / 5 : ℝ))) :
    Θ ^ 2 * o + 2 * T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) := by
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (by positivity) hT
  have g1 := scaled_theta_const_times_T_neg_b_le_T_neg_a hT hΘ h_scaled_bound_le_threshold (a := 1 / 2) (b := 3 / 5) (by norm_num)
  have g2 := scaled_theta_const_times_T_neg_b_le_T_neg_a hT hΘ h_scaled_bound_le_threshold (a := 1 / 2) (b := 9 / 10) (by norm_num)
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have mf_height_exponent_bound : Θ ^ 2 ≤ Θ ^ 1000 := pow_le_pow_right₀ h1 (by norm_num)
  have a0 := Real.rpow_nonneg valuation_subring_integral.le (-(3 / 5 : ℝ))
  have index_three := Real.rpow_nonneg valuation_subring_integral.le (-(9 / 10 : ℝ))
  have h_cast_nonneg_4 : 0 ≤ Θ ^ 1000 := by positivity
  have e1 : Θ ^ 2 * o ≤ Θ ^ 1000 * T ^ (-(3 / 5 : ℝ)) := mul_le_mul mf_height_exponent_bound ho h_o_nonneg h_cast_nonneg_4
  have e2 : 1 ≤ Θ ^ 1000 := one_le_pow₀ h1
  nlinarith [mul_le_mul_of_nonneg_right e2 index_three]

theorem sqrt_nX_bound {n X P : ℝ} (hP : 1 ≤ P) (h : P * Real.sqrt (n * X) * 10 ^ 12 ≤ 1) :
    Real.sqrt (400 * n * X) ≤ 1 := by
  have e : Real.sqrt (400 * n * X) = 20 * Real.sqrt (n * X) := by
    rw [show (400 : ℝ) * n * X = 20 ^ 2 * (n * X) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [e]
  have := Real.sqrt_nonneg (n * X)
  nlinarith

theorem product_bound_theta_110 {Θ M n P q : ℝ} (hΘ : 100 ≤ Θ) (omega1_relation : 0 ≤ M) (hM : M ≤ Θ) (quadratic_form_real_part_nonnegativity : 0 ≤ n) (hn : n ≤ Θ) (hP0 : 0 ≤ P)
    (hP : P ≤ Θ) (zero_character_bounded_denominator : 0 ≤ q) (hq : q ≤ Θ) : M * (1200 * n + 1) * P * q * 10 ^ 100 ≤ Θ ^ 110 := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have e1 : M * (1200 * n + 1) * P * q ≤ Θ * (1201 * Θ) * Θ * Θ := by gcongr; linarith
  have e2 : (10 : ℝ) ^ 104 ≤ Θ ^ 106 := by
    calc (10 : ℝ) ^ 104 = 100 ^ 52 := by norm_num
      _ ≤ Θ ^ 52 := by gcongr
      _ ≤ Θ ^ 106 := pow_le_pow_right₀ h1 (by norm_num)
  have eval_rename_sum_inr_eq_aeval_map : Θ * (1201 * Θ) * Θ * Θ * 10 ^ 100 ≤ Θ ^ 110 := by
    have : Θ * (1201 * Θ) * Θ * Θ * 10 ^ 100 = 1201 * 10 ^ 100 * Θ ^ 4 := by ring
    rw [this, show Θ ^ 110 = Θ ^ 106 * Θ ^ 4 by ring]
    have h4 : 0 ≤ Θ ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right e2 h4]
  nlinarith

theorem shifted_product_bound {P X h Θ t : ℝ} (hΘ : 100 ≤ Θ) (hP0 : 0 ≤ P) (hP : P ≤ Θ) (h_log_height_nonneg_4 : 0 ≤ X) (hX : X ≤ h * Θ ^ 40)
    (hh : 1 ≤ h) (ht : Θ ^ 41 * 10 ^ 200 ≤ t) : P * (X + h) * 10 ^ 150 ≤ h * t := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have e1 : X + h ≤ 2 * h * Θ ^ 40 := by nlinarith [one_le_pow₀ h1 (n := 40)]
  have e2 : P * (X + h) ≤ Θ * (2 * h * Θ ^ 40) := mul_le_mul hP e1 (by linarith) (by linarith)
  have eval_rename_sum_inr_eq_aeval_map : Θ * (2 * h * Θ ^ 40) * 10 ^ 150 ≤ h * t := by
    have : Θ * (2 * h * Θ ^ 40) * 10 ^ 150 = h * (Θ ^ 41 * (2 * 10 ^ 150)) := by ring
    rw [this]
    have h0 : (0 : ℝ) ≤ Θ ^ 41 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show Θ ^ 41 * (2 * 10 ^ 150) ≤ t by nlinarith) (by linarith : (0:ℝ) ≤ h)]
  nlinarith

theorem product_decay_bound_polynomial_theta_error_bounds {N X T : ℝ} (analytic_approx : 1 ≤ T) (valuation_bound_submodule_2 : 0 ≤ N) (hN : N ≤ T ^ (1 / 2000 : ℝ)) (h_log_height_nonneg_4 : 0 ≤ X)
    (hX : X ≤ T ^ (1 / 10 ^ 5 : ℝ)) : N * X ≤ T ^ (1 / 1000 : ℝ) := by
  have h0 : (0 : ℝ) < T := by linarith
  have e : T ^ (1 / 1000 : ℝ) = T ^ (1 / 2000 : ℝ) * T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add h0]; norm_num
  have hX' : X ≤ T ^ (1 / 2000 : ℝ) := hX.trans (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num))
  rw [e]; exact mul_le_mul hN hX' h_log_height_nonneg_4 (Real.rpow_nonneg h0.le _)

theorem combined_error_bound_polynomial_theta_error_bounds {N X h T is_pow_of_succ : ℝ} (analytic_approx : 1 ≤ T) (valuation_bound_submodule_2 : 0 ≤ N) (hN : N ≤ T) (h_log_height_nonneg_4 : 0 ≤ X)
    (hX : X * T * 10 ^ 20 ≤ h * T ^ 2) (h_rank_nonneg : 0 ≤ is_pow_of_succ) (hlg : T ^ 8 * is_pow_of_succ * 10 ^ 12 ≤ h * T ^ 2) :
    N * (X + T ^ 6 * is_pow_of_succ) + T ^ 5 * is_pow_of_succ ≤ h * T ^ 2 / 10 ^ 10 := by
  have h5 : T ^ 5 ≤ T ^ 8 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have h7 : T ^ 7 ≤ T ^ 8 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have e1 : N * X ≤ T * X := mul_le_mul_of_nonneg_right hN h_log_height_nonneg_4
  have e2 : N * (T ^ 6 * is_pow_of_succ) ≤ T ^ 7 * is_pow_of_succ := by
    have : N * (T ^ 6 * is_pow_of_succ) ≤ T * (T ^ 6 * is_pow_of_succ) := mul_le_mul_of_nonneg_right hN (by positivity)
    nlinarith
  have eval_rename_sum_inr_eq_aeval_map : T ^ 7 * is_pow_of_succ ≤ T ^ 8 * is_pow_of_succ := mul_le_mul_of_nonneg_right h7 h_rank_nonneg
  have bounded_rational_projection_from_linear_map : T ^ 5 * is_pow_of_succ ≤ T ^ 8 * is_pow_of_succ := mul_le_mul_of_nonneg_right h5 h_rank_nonneg
  nlinarith

theorem sqrt_le_x_plus_one {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ≤ x + 1 := by
  nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]

theorem le_sqrt_of_le_one {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : η ≤ Real.sqrt η := by
  rw [Real.le_sqrt h0 h0]; nlinarith

theorem norm_from_origin {N L n ε o h_lattice_le_t T Θ : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ)
    (hps : Θ ^ 1000 * 10 ^ 100 ≤ T ^ (1 / 10 ^ 5 : ℝ)) (htT : T ^ (1 / 1000 : ℝ) * 10 ^ 100 ≤ T) (hN1 : 1 ≤ N)
    (hN : N ≤ T ^ (1 / 2000 : ℝ)) (l_pos : 0 ≤ L) (hL : L ≤ Θ ^ 4) (quadratic_form_real_part_nonnegativity : 0 ≤ n) (hn : n + 1 ≤ Θ) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 2) (h_o_nonneg : 0 ≤ o) (ho : o ≤ 1) (h_lt_ne_zero : 0 ≤ h_lattice_le_t) (h_u_exists : h_lattice_le_t ≤ Θ) :
    10 * Real.sqrt N * (ε * Real.sqrt L + Real.sqrt (L * (n + 1)) + o + 1) * h_lattice_le_t ≤ T / 2 := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h4 : (1 : ℝ) ≤ Θ ^ 4 := one_le_pow₀ h1
  have h5 : (1 : ℝ) ≤ Θ ^ 5 := one_le_pow₀ h1
  have gram_det : L * (n + 1) ≤ Θ ^ 5 := by
    rw [show Θ ^ 5 = Θ ^ 4 * Θ by ring]; exact mul_le_mul hL hn (by linarith) (by positivity)
  have scaled_partial_sum_probabilistic_independence_bounds_3 : Real.sqrt N ≤ 2 * N := by linarith [sqrt_le_x_plus_one (by linarith : (0 : ℝ) ≤ N)]
  have antisymmetric_bilinear_form : Real.sqrt L ≤ 2 * Θ ^ 4 := by linarith [sqrt_le_x_plus_one l_pos]
  have h_sqrt_bound_24 : Real.sqrt (L * (n + 1)) ≤ 2 * Θ ^ 5 := by
    linarith [sqrt_le_x_plus_one (by positivity : (0 : ℝ) ≤ L * (n + 1))]
  have hA : ε * Real.sqrt L + Real.sqrt (L * (n + 1)) + o + 1 ≤ 8 * Θ ^ 5 := by
    have : ε * Real.sqrt L ≤ 2 * (2 * Θ ^ 4) := mul_le_mul hε antisymmetric_bilinear_form (Real.sqrt_nonneg _) (by norm_num)
    have : Θ ^ 4 ≤ Θ ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
    linarith
  have h_poly_coeff_nonneg : 0 ≤ ε * Real.sqrt L + Real.sqrt (L * (n + 1)) + o + 1 := by positivity
  have e1 : 10 * Real.sqrt N * (ε * Real.sqrt L + Real.sqrt (L * (n + 1)) + o + 1) * h_lattice_le_t ≤
      10 * (2 * N) * (8 * Θ ^ 5) * Θ := by
    gcongr
  have e2 : 10 * (2 * N) * (8 * Θ ^ 5) * Θ ≤ N * T ^ (1 / 10 ^ 5 : ℝ) := by
    have : 160 * Θ ^ 6 ≤ Θ ^ 1000 * 10 ^ 100 := by
      have : Θ ^ 6 ≤ Θ ^ 1000 := pow_le_pow_right₀ h1 (by norm_num)
      nlinarith [one_le_pow₀ h1 (n := 6)]
    have : 10 * (2 * N) * (8 * Θ ^ 5) * Θ = N * (160 * Θ ^ 6) := by ring
    rw [this]; gcongr; linarith
  have log_lower_bound : (0 : ℝ) ≤ T := le_trans zero_le_one analytic_approx
  have eval_rename_sum_inr_eq_aeval_map := product_decay_bound_polynomial_theta_error_bounds (N := N) (X := T ^ (1 / 10 ^ 5 : ℝ)) analytic_approx (le_trans zero_le_one hN1) hN (Real.rpow_nonneg log_lower_bound _) le_rfl
  have height_of_finite_family_nonneg : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg log_lower_bound _
  calc _ ≤ _ := e1
    _ ≤ _ := e2
    _ ≤ T ^ (1 / 1000 : ℝ) := eval_rename_sum_inr_eq_aeval_map
    _ ≤ T / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      have : T ^ (1 / 1000 : ℝ) * 2 ≤ T ^ (1 / 1000 : ℝ) * 10 ^ 100 := mul_le_mul_of_nonneg_left (by norm_num) height_of_finite_family_nonneg
      exact this.trans htT

theorem linear_bound_small_product {n X P η r one_le_I_one : ℝ} (hP : 1 ≤ P) (h_cc_nonzero : 0 ≤ η) (h_eta_eq : η ≤ Real.sqrt (n * X))
    (hs : P * Real.sqrt (n * X) * 10 ^ 12 ≤ 1) (hr0 : 0 ≤ r) (hr : r * 10 ^ 12 ≤ 1) (ho : one_le_I_one ≤ 1) :
    800 * (P * (Real.sqrt (400 * n * X) + η) + r) + one_le_I_one ≤ 2 := by
  have e : Real.sqrt (400 * n * X) = 20 * Real.sqrt (n * X) := by
    rw [show (400 : ℝ) * n * X = 20 ^ 2 * (n * X) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [e]
  have structure_equiv : P * η ≤ P * Real.sqrt (n * X) := mul_le_mul_of_nonneg_left h_eta_eq (by linarith)
  nlinarith

theorem dominated_by_K_times_linear {n X P η r one_le_I_one K : ℝ} (hK : 10 ^ 12 ≤ K) (hP : 1 ≤ P) (h_cc_nonzero : 0 ≤ η)
    (h_eta_eq : η ≤ Real.sqrt (n * X)) (hr0 : 0 ≤ r) (h_o_nonneg : 0 ≤ one_le_I_one) (neg_low_s : one_le_I_one ≤ r) :
    800 * (P * (Real.sqrt (400 * n * X) + η) + r) + one_le_I_one + 2 * one_le_I_one ≤ K * (P * Real.sqrt (n * X) + r) := by
  have e : Real.sqrt (400 * n * X) = 20 * Real.sqrt (n * X) := by
    rw [show (400 : ℝ) * n * X = 20 ^ 2 * (n * X) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [e]
  have hs0 := Real.sqrt_nonneg (n * X)
  have structure_equiv : P * η ≤ P * Real.sqrt (n * X) := mul_le_mul_of_nonneg_left h_eta_eq (by linarith)
  have hPs : 0 ≤ P * Real.sqrt (n * X) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hK (add_nonneg hPs hr0)]

theorem dominated_by_K_P_times_delta_sqrt {P δ η one_le_I_one K : ℝ} (hK : 10 ^ 12 ≤ K) (hP : 1 ≤ P) (h_delta_nonneg_3 : 0 ≤ δ) (h_cc_nonzero : 0 ≤ η) (eta_le_one : η ≤ 1)
    (h_o_nonneg : 0 ≤ one_le_I_one) (ho : one_le_I_one ≤ Real.sqrt η) :
    800 * (P * 2 * (δ + 2 * Real.sqrt η + η)) + one_le_I_one + 2 * one_le_I_one ≤ K * P * (δ + Real.sqrt η) := by
  have hη := le_sqrt_of_le_one h_cc_nonzero eta_le_one
  have hs0 := Real.sqrt_nonneg η
  have h_divides_2 : 0 ≤ P * (δ + Real.sqrt η) := by positivity
  have : K * P * (δ + Real.sqrt η) = K * (P * (δ + Real.sqrt η)) := by ring
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_right hK h_divides_2, mul_le_mul_of_nonneg_left hη (by linarith : (0:ℝ) ≤ P)]

theorem o_le_eta_from_product_bound {o Θ η : ℝ} (hη : 0 < η) (h_inv_eta_le_theta : η⁻¹ ≤ Θ) (h_o_nonneg : 0 ≤ o) (h : o * (Θ * 10 ^ 10) ≤ 1) : o ≤ η := by
  have h1 : 1 ≤ Θ * η := by
    have := mul_le_mul_of_nonneg_right h_inv_eta_le_theta hη.le
    rwa [inv_mul_cancel₀ hη.ne'] at this
  nlinarith [mul_le_mul_of_nonneg_left h1 h_o_nonneg]

theorem o_le_sqrt_n_over_P {o Θ n P : ℝ} (hΘ : 1 ≤ Θ) (hn : 1 ≤ n) (hP0 : 0 < P) (hP : P ≤ Θ) (h_o_nonneg : 0 ≤ o)
    (h : o * (Θ * 10 ^ 10) ≤ 1) : o ≤ Real.sqrt (n / P) := by
  rw [Real.le_sqrt h_o_nonneg (by positivity)]
  have h_o_theta_le_one : o * Θ ≤ 1 := by nlinarith
  have h_eq_image : o ≤ 1 := by nlinarith
  rw [le_div_iff₀ hP0]
  nlinarith [mul_le_mul_of_nonneg_left hP h_o_nonneg]

theorem zeta_sum_tail_bound {T Θ E : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ) (h_scaled_bound_le_threshold : Θ ^ (10 ^ 6 : ℕ) ≤ T ^ (1 / 10 ^ 5 : ℝ))
    (h_e_eq_zero : 0 ≤ E) (hE : E ≤ T ^ (-(1 / 2 : ℝ))) : Θ ^ 40 * E + T ^ (-(9 / 10 : ℝ)) + 2 * T⁻¹ ≤ 1 := by
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (by positivity) hT
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have g := scaled_theta_const_times_T_neg_b_le_T_neg_a hT hΘ h_scaled_bound_le_threshold (a := 0) (b := 1 / 2) (by norm_num)
  rw [neg_zero, Real.rpow_zero] at g
  have g2 := scaled_theta_const_times_T_neg_b_le_T_neg_a hT hΘ h_scaled_bound_le_threshold (a := 0) (b := 9 / 10) (by norm_num)
  rw [neg_zero, Real.rpow_zero] at g2
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have h_bound_86 : Θ ^ 40 ≤ Θ ^ 1000 := pow_le_pow_right₀ h1 (by norm_num)
  have hp : (1 : ℝ) ≤ Θ ^ 1000 := one_le_pow₀ h1
  have a0 := Real.rpow_nonneg valuation_subring_integral.le (-(1 / 2 : ℝ))
  have index_three := Real.rpow_nonneg valuation_subring_integral.le (-(9 / 10 : ℝ))
  have hTi : T⁻¹ ≤ 1 / 10 := by
    rw [inv_le_comm₀ valuation_subring_integral (by norm_num)]
    have : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    norm_num; exact le_trans this hT
  have e1 : Θ ^ 40 * E ≤ Θ ^ 1000 * T ^ (-(1 / 2 : ℝ)) := mul_le_mul h_bound_86 hE h_e_eq_zero (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hp a0, mul_le_mul_of_nonneg_right hp index_three]

theorem sqrt_N_weighted_inequality {T Θ o N : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ)
    (h_scaled_bound_le_threshold : Θ ^ (10 ^ 6 : ℕ) ≤ T ^ (1 / 10 ^ 5 : ℝ)) (hN1 : 1 ≤ N) (h_o_nonneg : 0 ≤ o) :
    Real.sqrt N * (Θ ^ 40 * (Θ ^ 2 * o + 2 * T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ)) + 2 * T⁻¹) + 1 / T +
      5 * T⁻¹ ≤ Real.sqrt N * Θ ^ 200 * (o + T ^ (-(9 / 10 : ℝ))) := by
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (by positivity) hT
  have g := scaled_theta_const_times_T_neg_b_le_T_neg_a hT hΘ h_scaled_bound_le_threshold (a := 9 / 10) (b := 1) (by norm_num)
  rw [Real.rpow_neg_one] at g
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have hs : 1 ≤ Real.sqrt N := by rw [Real.one_le_sqrt]; exact hN1
  have hp : (1 : ℝ) ≤ Θ ^ 1000 := one_le_pow₀ h1
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : 0 ≤ T⁻¹ := inv_nonneg.mpr valuation_subring_integral.le
  have hTi : T⁻¹ * 10 ^ 100 ≤ T ^ (-(9 / 10 : ℝ)) := by nlinarith [mul_le_mul_of_nonneg_right hp kernel_preservation_bounded_height_polynomials_and_eigenform_exi]
  have index_three := Real.rpow_nonneg valuation_subring_integral.le (-(9 / 10 : ℝ))
  have h42 : Θ ^ 42 ≤ Θ ^ 200 := pow_le_pow_right₀ h1 (by norm_num)
  have h_bound_86 : 2 * Θ ^ 40 + 2 ≤ Θ ^ 200 := by
    have : Θ ^ 40 * 100 ≤ Θ ^ 41 := by rw [show Θ ^ 41 = Θ ^ 40 * Θ by ring]; gcongr
    have : Θ ^ 41 ≤ Θ ^ 200 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith [one_le_pow₀ h1 (n := 40)]
  rw [one_div]
  have hs0 : 0 ≤ Real.sqrt N := by linarith
  have h_inr_inl_eval : Θ ^ 40 * (Θ ^ 2 * o) ≤ Θ ^ 200 * o := by
    rw [show Θ ^ 40 * (Θ ^ 2 * o) = Θ ^ 42 * o by ring]; exact mul_le_mul_of_nonneg_right h42 h_o_nonneg
  have eA := mul_le_mul_of_nonneg_left h_inr_inl_eval hs0
  nlinarith [mul_le_mul_of_nonneg_left hTi hs0, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_bound_86 index_three) hs0]

theorem power_bound_by_N {Θ T N : ℝ} (hΘ : 100 ≤ Θ) (analytic_approx : 1 ≤ T) (hN : Θ ^ 1000 ≤ N) : ((Θ ^ 40) ^ 4 + T⁻¹) ^ 2 ≤ N := by
  have h1 : (1 : ℝ) ≤ Θ := by linarith
  have hi : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ analytic_approx
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : 0 ≤ T⁻¹ := inv_nonneg.mpr (by linarith)
  have hp : (1 : ℝ) ≤ Θ ^ 160 := one_le_pow₀ h1
  have e1 : (Θ ^ 40) ^ 4 + T⁻¹ ≤ 2 * Θ ^ 160 := by rw [← pow_mul]; linarith
  have e2 : (2 * Θ ^ 160) ^ 2 ≤ Θ ^ 1000 := by
    have : (2 * Θ ^ 160) ^ 2 = 4 * Θ ^ 320 := by ring
    rw [this, show Θ ^ 1000 = Θ ^ 320 * Θ ^ 680 by ring]
    have : (4 : ℝ) ≤ Θ ^ 680 := le_trans (by linarith) (le_self_pow₀ h1 (by norm_num))
    nlinarith [one_le_pow₀ h1 (n := 320)]
  calc _ ≤ (2 * Θ ^ 160) ^ 2 := by gcongr
    _ ≤ N := e2.trans hN

end spectral_character_approximation.main_sieve_estimate.bounded_index_compression.polynomial_theta_error_bounds
