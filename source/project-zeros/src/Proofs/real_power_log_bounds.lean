module

public import Proofs.ceil_logb_power_bounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.counting_estimate_sieve

open spectral_character_approximation spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

theorem real_pow_add_seven_le_exp {x a c : ℝ} (hx : 1 ≤ x) (h : a + 7 ≤ c) : x ^ a * x ^ 7 ≤ x ^ c := by
  have hx0 : 0 < x := by linarith
  have e : x ^ a * x ^ 7 = x ^ (a + 7) := by
    rw [Real.rpow_add hx0]
    congr 1
    exact_mod_cast (Real.rpow_natCast x 7).symm
  rw [e]
  exact Real.rpow_le_rpow_of_exponent_le hx h

theorem real_pow_mul_hundred {x c : ℝ} (hx : 0 ≤ x) : x ^ (100 * c) = (x ^ c) ^ 100 := by
  rw [mul_comm, Real.rpow_mul hx]
  exact_mod_cast Real.rpow_natCast (x ^ c) 100

theorem bound_B_n_sq_le_x_sq {x B n : ℝ} (hx : 1 ≤ x) (hB : 0 ≤ B) (quadratic_form_real_part_nonnegativity : 0 ≤ n) (hn : n ≤ x ^ (9 / 10 : ℝ))
    (hxB : (B + 1) ^ 5 ≤ x) : B * n ^ 2 ≤ x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have h1 : n ^ 2 ≤ x ^ (9 / 5 : ℝ) := by
    have h := pow_le_pow_left₀ quadratic_form_real_part_nonnegativity hn 2
    rw [← Real.rpow_mul_natCast hx0.le] at h
    norm_num at h
    exact h
  have h2 : B + 1 ≤ x ^ (1 / 5 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hxB (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast_mul (by positivity)] at h
    norm_num at h
    exact h
  have h3 : x ^ (1 / 5 : ℝ) * x ^ (9 / 5 : ℝ) = x ^ 2 := by
    rw [← Real.rpow_add hx0]
    norm_num
  have h4 : 0 ≤ x ^ (9 / 5 : ℝ) := by positivity
  rw [← h3]
  calc B * n ^ 2 ≤ B * x ^ (9 / 5 : ℝ) := mul_le_mul_of_nonneg_left h1 hB
    _ ≤ x ^ (1 / 5 : ℝ) * x ^ (9 / 5 : ℝ) := mul_le_mul_of_nonneg_right (by linarith) h4

theorem nonneg_log_inequality {K h W lq x n c₁ β₀ C δ' : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (hn : 1 ≤ n)
    (hx : 1 ≤ x) (hβ₀ : 0 < β₀) (h_weakly_holomorphic : β₀ ≤ 1 / 100) (hW : K * (c₁ ^ 2 * n / (4 * β₀)) ≤ W)
    (hlq : x ^ 2 ≤ lq) (h_delta_prime_bound : 0 ≤ δ') (key : |C| * n ^ 2 ≤ 25 * c₁ ^ 2 * x ^ 2) :
    0 ≤ h * W * lq + K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x) := by
  have log_nonneg_21 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h_log_nonneg_60 : 0 ≤ Real.log n := Real.log_nonneg hn
  have log_le_log_height : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)]
  have linear_bound_sq : 25 * (c₁ ^ 2 * n) ≤ c₁ ^ 2 * n / (4 * β₀) := by
    rw [le_div_iff₀ (by positivity)]
    have : 0 ≤ c₁ ^ 2 * n := by positivity
    nlinarith
  have a1 : K * (25 * (c₁ ^ 2 * n)) ≤ W := le_trans (mul_le_mul_of_nonneg_left linear_bound_sq hK) hW
  have a2 : 0 ≤ K * (25 * (c₁ ^ 2 * n)) := by positivity
  have t1 : h * (K * (25 * (c₁ ^ 2 * n))) * x ^ 2 ≤ h * W * lq := by
    have h_w_nonneg_2 : 0 ≤ W := le_trans a2 a1
    calc h * (K * (25 * (c₁ ^ 2 * n))) * x ^ 2 ≤ h * W * x ^ 2 := by gcongr
      _ ≤ h * W * lq := by gcongr
  have hb : -(|C| * Real.log n) ≤ C * Real.log n + δ' * Real.log x := by
    have e1 := neg_abs_le C
    have e2 : -|C| * Real.log n ≤ C * Real.log n := mul_le_mul_of_nonneg_right e1 h_log_nonneg_60
    have eval_rename_sum_inr_eq_aeval_map := mul_nonneg h_delta_prime_bound log_nonneg_21
    linarith
  have hc : |C| * n * Real.log n ≤ 25 * c₁ ^ 2 * x ^ 2 := by
    have : |C| * n * Real.log n ≤ |C| * n * n := by
      apply mul_le_mul_of_nonneg_left log_le_log_height
      have := abs_nonneg C
      positivity
    have e : |C| * n * n = |C| * n ^ 2 := by ring
    linarith
  have q_bracket_bound : K * h * n ^ 2 * (-(|C| * Real.log n)) ≤ K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have pm_identity : K * h * n * (|C| * n * Real.log n) ≤ K * h * n * (25 * c₁ ^ 2 * x ^ 2) :=
    mul_le_mul_of_nonneg_left hc (by positivity)
  have e1 : K * h * n ^ 2 * (-(|C| * Real.log n)) = -(K * h * n * (|C| * n * Real.log n)) := by ring
  have e2 : h * (K * (25 * (c₁ ^ 2 * n))) * x ^ 2 = K * h * n * (25 * c₁ ^ 2 * x ^ 2) := by ring
  linarith

theorem weighted_polynomial_bound {K P h W lq x n valuation_comap_is_equiv_valuation_power_discriminant_bounds C δ δ' : ℝ} (hK : 0 ≤ K) (hKP : K ≤ P) (hh : 0 ≤ h)
    (hn : 1 ≤ n) (hnx : n ≤ x) (h_w_nonneg_2 : 0 ≤ W) (hW : W ≤ K * n) (h_log_pos_6 : 0 ≤ lq)
    (hlq : lq ≤ 2 * x ^ 2 + valuation_comap_is_equiv_valuation_power_discriminant_bounds * n + Real.log x ^ 3) (preservation : 0 ≤ valuation_comap_is_equiv_valuation_power_discriminant_bounds) (delta_nonneg : 0 ≤ δ') (h_delta_prime_bound : δ' ≤ δ) :
    h * W * lq + K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x) ≤
      h * (P * x ^ 4) * (3 + valuation_comap_is_equiv_valuation_power_discriminant_bounds + |C| + δ) := by
  have hx1 : 1 ≤ x := le_trans hn hnx
  have hx0 : 0 < x := by linarith
  have log_nonneg_21 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_height_bound_23 : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have h_log_nonneg_60 : 0 ≤ Real.log n := Real.log_nonneg hn
  have log_le_log_height : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)]
  have h_l_eq_q : lq ≤ (3 + valuation_comap_is_equiv_valuation_power_discriminant_bounds) * x ^ 3 := by
    have a1 : Real.log x ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ log_nonneg_21 h_height_bound_23 3
    have a2 : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ hx1 (by norm_num)
    have a3 : x ≤ x ^ 3 := le_self_pow₀ hx1 (by norm_num)
    have a_le_t_minus_invR_times_J_with_Q : valuation_comap_is_equiv_valuation_power_discriminant_bounds * n ≤ valuation_comap_is_equiv_valuation_power_discriminant_bounds * x ^ 3 := mul_le_mul_of_nonneg_left (le_trans hnx a3) preservation
    have e : (3 + valuation_comap_is_equiv_valuation_power_discriminant_bounds) * x ^ 3 = 3 * x ^ 3 + valuation_comap_is_equiv_valuation_power_discriminant_bounds * x ^ 3 := by ring
    linarith
  have h_intro_param_2 : W ≤ P * x := le_trans hW (mul_le_mul hKP hnx (by linarith) (by linarith))
  have t1 : h * W * lq ≤ h * (P * x) * ((3 + valuation_comap_is_equiv_valuation_power_discriminant_bounds) * x ^ 3) := by
    have : W * lq ≤ (P * x) * ((3 + valuation_comap_is_equiv_valuation_power_discriminant_bounds) * x ^ 3) := mul_le_mul h_intro_param_2 h_l_eq_q h_log_pos_6 (by nlinarith)
    have e1 : h * W * lq = h * (W * lq) := by ring
    have e2 : h * (P * x) * ((3 + valuation_comap_is_equiv_valuation_power_discriminant_bounds) * x ^ 3) = h * ((P * x) * ((3 + valuation_comap_is_equiv_valuation_power_discriminant_bounds) * x ^ 3)) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left this hh
  have hb : C * Real.log n + δ' * Real.log x ≤ (|C| + δ) * x := by
    have a1 : C * Real.log n ≤ |C| * x := by
      have choice_2_aI1_n1_le_k0_2T : C * Real.log n ≤ |C| * Real.log n := mul_le_mul_of_nonneg_right (le_abs_self C) h_log_nonneg_60
      have choice_a_n1_bound : |C| * Real.log n ≤ |C| * x :=
        mul_le_mul_of_nonneg_left (le_trans log_le_log_height hnx) (abs_nonneg C)
      linarith
    have a2 : δ' * Real.log x ≤ δ * x := mul_le_mul h_delta_prime_bound h_height_bound_23 log_nonneg_21 (le_trans delta_nonneg h_delta_prime_bound)
    have e : (|C| + δ) * x = |C| * x + δ * x := by ring
    linarith
  have is_min_on_point : K * n ^ 2 ≤ P * x ^ 2 :=
    mul_le_mul hKP (pow_le_pow_left₀ (by linarith) hnx 2) (by positivity) (by linarith)
  have hc_quotient : 0 ≤ (|C| + δ) * x := by
    have := abs_nonneg C
    have := le_trans delta_nonneg h_delta_prime_bound
    positivity
  have t2 : K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x) ≤ P * h * x ^ 2 * ((|C| + δ) * x) := by
    have a1 : K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x) ≤ K * h * n ^ 2 * ((|C| + δ) * x) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    have a2 : K * n ^ 2 * ((|C| + δ) * x) ≤ P * x ^ 2 * ((|C| + δ) * x) :=
      mul_le_mul_of_nonneg_right is_min_on_point hc_quotient
    have a3 : h * (K * n ^ 2 * ((|C| + δ) * x)) ≤ h * (P * x ^ 2 * ((|C| + δ) * x)) :=
      mul_le_mul_of_nonneg_left a2 hh
    have e1 : K * h * n ^ 2 * ((|C| + δ) * x) = h * (K * n ^ 2 * ((|C| + δ) * x)) := by ring
    have e2 : P * h * x ^ 2 * ((|C| + δ) * x) = h * (P * x ^ 2 * ((|C| + δ) * x)) := by ring
    linarith
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : P * h * x ^ 2 * ((|C| + δ) * x) ≤ P * h * x ^ 4 * (|C| + δ) := by
    have h_reduce_poly : x ^ 3 ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
    have hP0 : 0 ≤ P := le_trans hK hKP
    have h_finrank_bound_3 : 0 ≤ |C| + δ := by
      have := abs_nonneg C
      have := le_trans delta_nonneg h_delta_prime_bound
      positivity
    have e1 : P * h * x ^ 2 * ((|C| + δ) * x) = (P * h * (|C| + δ)) * x ^ 3 := by ring
    have e2 : P * h * x ^ 4 * (|C| + δ) = (P * h * (|C| + δ)) * x ^ 4 := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h_reduce_poly (by positivity)
  have e : h * (P * x ^ 4) * (3 + valuation_comap_is_equiv_valuation_power_discriminant_bounds + |C| + δ) =
      h * (P * x) * ((3 + valuation_comap_is_equiv_valuation_power_discriminant_bounds) * x ^ 3) + P * h * x ^ 4 * (|C| + δ) := by ring
  linarith

theorem prime_scaled_bound_bounds {N n M : ℕ} (hK : 1 ≤ ((N * n * M : ℕ) : ℝ)) :
    0 < (prime_scaled_bound N n M : ℝ) ∧ (prime_scaled_bound N n M : ℝ) ≤ 1 ∧ 1 / (prime_scaled_bound N n M : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := by
  have ha : (prime_scaled_bound N n M : ℝ) = ((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    unfold prime_scaled_bound
    exact Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [ha]
  refine ⟨Real.rpow_pos_of_pos (by linarith) _, Real.rpow_le_one_of_one_le_of_nonpos hK (by norm_num), ?_⟩
  rw [Real.rpow_neg (by linarith), one_div, inv_inv]
  have h := Real.rpow_le_rpow_of_exponent_le hK (by norm_num : (1 / 2 : ℝ) ≤ 1)
  rwa [Real.rpow_one] at h

theorem triangular_expression_upper_bound (d n : ℕ) : (d_times_triangular_expression d n : ℝ) ≤ 3000 * d * n ^ 2 := by
  have h1 : eval_S n * (eval_S n + 1) / 2 + (eval_S n + 1) * n ≤ 3000 * n ^ 2 := by
    unfold eval_S
    have := Nat.div_le_self (50 * n * (50 * n + 1)) 2
    have := Nat.le_self_pow (two_ne_zero) n
    nlinarith
  have h2 : d_times_triangular_expression d n ≤ d * (3000 * n ^ 2) := Nat.mul_le_mul_left d h1
  have h3 : (d_times_triangular_expression d n : ℝ) ≤ ((d * (3000 * n ^ 2) : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h3
  exact h3.trans (le_of_eq (by ring))

theorem ceil_log_linear_upper_bound {A x : ℝ} (hA : 0 ≤ A) (hx : 1 ≤ x) : (choose_gal_lift A x : ℝ) ≤ (4 * A + 25) * x := by
  have g1 := log_upper_bound hA hx
  have g2 : Real.logb 2 x ≤ 2 * x := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    have h1 := Real.log_two_gt_d9
    have h2 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < x)
    nlinarith
  have eta2_over_eta3_cubed : (2 * A + 7) * Real.logb 2 x ≤ (2 * A + 7) * (2 * x) :=
    mul_le_mul_of_nonneg_left g2 (by linarith)
  nlinarith

theorem exponential_over_linear_bound {A x S : ℝ} {n : ℕ} (hA : 0 ≤ A) (hx : 1 ≤ x) (hS : x ^ (2 * A + 7) ≤ S)
    (h_s_lower_bound : 32 ≤ S) (hn : 1 ≤ (n : ℝ)) : (2 : ℝ) ^ choose_gal_lift A x / (64 * n) ≤ S ^ 2 := by
  have g1 := upper_bound_power hA hx
  rw [div_le_iff₀ (by positivity)]
  have h1 : (2 : ℝ) ^ choose_gal_lift A x ≤ 2 ^ 11 * S := by linarith
  have h2 : 2 ^ 11 * S ≤ 64 * S ^ 2 := by nlinarith
  have h3 : 64 * S ^ 2 ≤ S ^ 2 * (64 * n) := by nlinarith [sq_nonneg S]
  linarith

theorem composite_sieve_inequality_bound {d n : ℕ} {a galois_descent_criterion_number_theoretic_transfer S h ν integral_valuation_lift eL x P modular_form_fourier_parity A : ℝ} (hd : 1 ≤ (d : ℝ))
    (hn : 1 ≤ (n : ℝ)) (hnx : (n : ℝ) ≤ x) (hx : 1 ≤ x) (hxS : x ≤ S) (hPx : P * x ^ 7 ≤ S)
    (hP : 1 ≤ P) (ha0 : 0 < a) (imaginary_part_inequality : a ≤ 1) (h_val_inv_bound : 1 / a ≤ P) (h_witness_72 : 0 ≤ galois_descent_criterion_number_theoretic_transfer)
    (h_diff_on_aeval : galois_descent_criterion_number_theoretic_transfer ≤ h * (P * x ^ 4) * modular_form_fourier_parity) (fourier_parity : 0 ≤ modular_form_fourier_parity) (hh : 1 ≤ h) (h_nonneg_12 : 0 ≤ ν)
    (hν : ν ^ 2 ≤ 2000 * d * n ^ 4) (el_nonneg : 0 ≤ eL) (h_el_le_one : eL ≤ 1) (hA : 0 ≤ A)
    (hE : 3000 * d * modular_form_fourier_parity + |integral_valuation_lift| * (4000 * d + 50) + 2 * |integral_valuation_lift| + 3 + (4 * A + 25) ≤ x) :
    complex_error_bound d n a galois_descent_criterion_number_theoretic_transfer S h ν integral_valuation_lift eL + choose_gal_lift A x * S ^ 46 ≤ h * S ^ 48 := by
  have hS1 : 1 ≤ S := le_trans hx hxS
  have hS0 : 0 ≤ S := by linarith
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := by linarith
  have hP0 : 0 ≤ P := by linarith
  have poly_le_s : P * x ^ 6 ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by norm_num)) hP0) hPx
  have poly_bound_4 : P * x ^ 4 ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by norm_num)) hP0) hPx
  have h_weighted_homog_sum : P ≤ S := le_trans (le_mul_of_one_le_right hP0 (one_le_pow₀ hx)) hPx
  have h_pow_nonneg_12 : 0 ≤ S ^ 47 := by positivity
  have p1 : (d_times_triangular_expression d n : ℝ) * (a * galois_descent_criterion_number_theoretic_transfer) ≤ 3000 * d * modular_form_fourier_parity * h * S ^ 47 := by
    have a1 : a * galois_descent_criterion_number_theoretic_transfer ≤ galois_descent_criterion_number_theoretic_transfer := mul_le_of_le_one_left h_witness_72 imaginary_part_inequality
    have a2 : 0 ≤ a * galois_descent_criterion_number_theoretic_transfer := mul_nonneg ha0.le h_witness_72
    have a0 : (d_times_triangular_expression d n : ℝ) ≤ 3000 * d * x ^ 2 := by
      have choice_2_aI1_n1_le_k0_2T := triangular_expression_upper_bound d n
      have choice_a_n1_bound : (n : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) hnx 2
      have card_le_two_pow_T : 3000 * (d : ℝ) * n ^ 2 ≤ 3000 * d * x ^ 2 :=
        mul_le_mul_of_nonneg_left choice_a_n1_bound (by positivity)
      linarith
    have a3 : (d_times_triangular_expression d n : ℝ) * (a * galois_descent_criterion_number_theoretic_transfer) ≤ 3000 * d * x ^ 2 * (h * (P * x ^ 4) * modular_form_fourier_parity) :=
      mul_le_mul a0 (le_trans a1 h_diff_on_aeval) a2 (by positivity)
    have a_le_t_minus_invR_times_J_with_Q : P * x ^ 6 ≤ S ^ 47 := le_trans poly_le_s (le_self_pow₀ hS1 (by norm_num))
    have ackermann_bound_by_A : 3000 * d * x ^ 2 * (h * (P * x ^ 4) * modular_form_fourier_parity) = (3000 * d * modular_form_fourier_parity * h) * (P * x ^ 6) := by ring
    have iterate_ack_four_le_ack_six : (3000 * d * modular_form_fourier_parity * h) * (P * x ^ 6) ≤ (3000 * d * modular_form_fourier_parity * h) * S ^ 47 :=
      mul_le_mul_of_nonneg_left a_le_t_minus_invR_times_J_with_Q (by positivity)
    linarith
  have p2 : S ^ 30 + S ^ 31 + S ^ 40 ≤ 3 * (h * S ^ 47) := by
    have choice_2_aI1_n1_le_k0_2T : S ^ 30 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have choice_a_n1_bound : S ^ 31 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have card_le_two_pow_T : S ^ 40 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have choice_complex_product_le : S ^ 47 ≤ h * S ^ 47 := le_mul_of_one_le_left h_pow_nonneg_12 hh
    linarith
  have hq : (ν + 3 * eL + 2) ^ 2 ≤ (4000 * d + 50) * x ^ 4 := by
    have c1 : (n : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by linarith) hnx 4
    have c2 : 1 ≤ x ^ 4 := one_le_pow₀ hx
    have matrix_divisibility_implies_subspace_preservation : (ν + 3 * eL + 2) ^ 2 ≤ (ν + 5) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have four_element_fin_vector : (ν + 5) ^ 2 ≤ 2 * ν ^ 2 + 50 := by nlinarith [sq_nonneg (ν - 5)]
    have linear_bound_coefficient : 2000 * (d : ℝ) * n ^ 4 ≤ 2000 * d * x ^ 4 := mul_le_mul_of_nonneg_left c1 (by positivity)
    have e : (4000 * (d : ℝ) + 50) * x ^ 4 = 2 * (2000 * d * x ^ 4) + 50 * x ^ 4 := by ring
    linarith
  have hy1 : 1 ≤ 2 * h * S ^ 5 / a := by
    rw [le_div_iff₀ ha0]
    have : 1 ≤ S ^ 5 := one_le_pow₀ hS1
    have : 1 ≤ h * S ^ 5 := one_le_mul_of_one_le_of_one_le hh this
    linarith
  have b_pos_x : 0 ≤ h / a * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / a) := by
    have := Real.log_nonneg hy1
    positivity
  have h_factor_nonzero : h / a ≤ h * P := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h_val_inv_bound height_bound_with_discriminant_height_and_lattice_definitions
  have commutator_in_r : h / a * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / a) ≤
      (4000 * d + 50) * (h * S ^ 47) + 2 * (h * S ^ 47) := by
    have c2 : h / a * (ν + 3 * eL + 2) ^ 2 ≤ h * P * ((4000 * d + 50) * x ^ 4) :=
      mul_le_mul h_factor_nonzero hq (by positivity) (by positivity)
    have matrix_divisibility_implies_subspace_preservation : P * x ^ 4 ≤ S ^ 47 := le_trans poly_bound_4 (le_self_pow₀ hS1 (by norm_num))
    have avg_point_eq : h * P * ((4000 * d + 50) * x ^ 4) ≤ (4000 * d + 50) * (h * S ^ 47) := by
      have e : h * P * ((4000 * d + 50) * x ^ 4) = ((4000 * d + 50) * h) * (P * x ^ 4) := by ring
      have e' : (4000 * (d : ℝ) + 50) * (h * S ^ 47) = ((4000 * d + 50) * h) * S ^ 47 := by ring
      rw [e, e']
      exact mul_le_mul_of_nonneg_left matrix_divisibility_implies_subspace_preservation (by positivity)
    have four_element_fin_vector : Real.log (2 * h * S ^ 5 / a) ≤ 2 * h * S ^ 5 * P := by
      have l1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 * h * S ^ 5 / a)
      have e : 2 * h * S ^ 5 / a = 2 * h * S ^ 5 * (1 / a) := by ring
      have choice_q_H_pi_bound : 2 * h * S ^ 5 * (1 / a) ≤ 2 * h * S ^ 5 * P :=
        mul_le_mul_of_nonneg_left h_val_inv_bound (by positivity)
      linarith
    have linear_bound_coefficient : S ^ 5 * Real.log (2 * h * S ^ 5 / a) ≤ S ^ 5 * (2 * h * S ^ 5 * P) :=
      mul_le_mul_of_nonneg_left four_element_fin_vector (by positivity)
    have main_result_9 : S ^ 10 * P ≤ S ^ 47 := by
      have l1 : S ^ 10 * P ≤ S ^ 10 * S := mul_le_mul_of_nonneg_left h_weighted_homog_sum (by positivity)
      have e : S ^ 10 * S = S ^ 11 := by ring
      have choice_q_H_pi_bound : S ^ 11 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
      linarith
    have main_classification_result : S ^ 5 * (2 * h * S ^ 5 * P) = (2 * h) * (S ^ 10 * P) := by ring
    have secondary_classification_result : (2 * h) * (S ^ 10 * P) ≤ (2 * h) * S ^ 47 := mul_le_mul_of_nonneg_left main_result_9 (by positivity)
    have e2 : 2 * (h * S ^ 47) = (2 * h) * S ^ 47 := by ring
    linarith
  have two_pow_le_ack_three : integral_valuation_lift * (h / a * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / a)) ≤
      |integral_valuation_lift| * ((4000 * d + 50) * (h * S ^ 47) + 2 * (h * S ^ 47)) :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self integral_valuation_lift) b_pos_x)
      (mul_le_mul_of_nonneg_left commutator_in_r (abs_nonneg _))
  have pow_four_le_two_pow : (choose_gal_lift A x : ℝ) * S ^ 46 ≤ (4 * A + 25) * (h * S ^ 47) := by
    have eta2_over_eta3_cubed := ceil_log_linear_upper_bound hA hx
    have analytic_zeta_polynomial_dependence_result : x * S ^ 46 ≤ h * S ^ 47 := by
      have l1 : x * S ^ 46 ≤ S * S ^ 46 := mul_le_mul_of_nonneg_right hxS (by positivity)
      have e : S * S ^ 46 = S ^ 47 := by ring
      have choice_q_H_pi_bound : S ^ 47 ≤ h * S ^ 47 := le_mul_of_one_le_left h_pow_nonneg_12 hh
      linarith
    have l1 : (choose_gal_lift A x : ℝ) * S ^ 46 ≤ (4 * A + 25) * x * S ^ 46 :=
      mul_le_mul_of_nonneg_right eta2_over_eta3_cubed (by positivity)
    have e : (4 * A + 25) * x * S ^ 46 = (4 * A + 25) * (x * S ^ 46) := by ring
    have choice_q_H_pi_bound : (4 * A + 25) * (x * S ^ 46) ≤ (4 * A + 25) * (h * S ^ 47) :=
      mul_le_mul_of_nonneg_left analytic_zeta_polynomial_dependence_result (by linarith)
    linarith
  have teichmuller_lift_one_teichmuller_lift_aggregation : complex_error_bound d n a galois_descent_criterion_number_theoretic_transfer S h ν integral_valuation_lift eL = d_times_triangular_expression d n * (a * galois_descent_criterion_number_theoretic_transfer) + S ^ 30 + S ^ 31 +
      integral_valuation_lift * (h / a * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / a)) + S ^ 40 := rfl
  have C_times_plus_T_pow : 3000 * d * modular_form_fourier_parity * h * S ^ 47 + 3 * (h * S ^ 47) +
      |integral_valuation_lift| * ((4000 * d + 50) * (h * S ^ 47) + 2 * (h * S ^ 47)) + (4 * A + 25) * (h * S ^ 47) =
      (3000 * d * modular_form_fourier_parity + |integral_valuation_lift| * (4000 * d + 50) + 2 * |integral_valuation_lift| + 3 + (4 * A + 25)) * (h * S ^ 47) := by ring
  have l1 : (3000 * d * modular_form_fourier_parity + |integral_valuation_lift| * (4000 * d + 50) + 2 * |integral_valuation_lift| + 3 + (4 * A + 25)) * (h * S ^ 47) ≤
      S * (h * S ^ 47) := mul_le_mul_of_nonneg_right (le_trans hE hxS) (by positivity)
  have e2 : S * (h * S ^ 47) = h * S ^ 48 := by ring
  rw [teichmuller_lift_one_teichmuller_lift_aggregation]
  linarith

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.counting_estimate_sieve
