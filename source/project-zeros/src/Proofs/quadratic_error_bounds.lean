module

public import Mathlib

@[expose] public section

namespace spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results.analytic_error_bounds

theorem sqrt_ge_x_on_unit_interval {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ≤ Real.sqrt x := by
  have hs : Real.sqrt x ≤ 1 := by
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_one] at this
  nlinarith [Real.mul_self_sqrt h0, Real.sqrt_nonneg x]

theorem sqrt_le_x_for_large_x {x : ℝ} (h : 1 ≤ x) : Real.sqrt x ≤ x := by
  calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = x := Real.sqrt_sq (by linarith)

theorem energy_difference_inequality {k : ℕ} (hk : 1 ≤ k) {t P P' E₁ E₂ η' main_quantity : ℝ} (ht : 0 ≤ t) (hP' : 0 ≤ P')
    (h_closed_ball_prop : P' ≤ P) (h_approx_condition : 0 ≤ E₁) (h_prob_indep_bound_5 : 0 ≤ E₂) (hη : 0 ≤ η') (ideal_restriction_norm_bound : k * t * (P' - E₂) ≤ η')
    (log_height_bound_7 : main_quantity ≤ (k * (t * (P + E₁)) - η') * η' + (k * (t * (P + E₁)) - η') ^ 2 / (2 * k)) :
    main_quantity ≤ (k * t) ^ 2 * (P ^ 2 - P' ^ 2) / 2 + (k * t) ^ 2 * (P * (E₁ + E₂) + E₁ ^ 2 / 2) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hP : 0 ≤ P := hP'.trans h_closed_ball_prop
  have h_last_bound_3 : 0 ≤ (k : ℝ) * t := by positivity
  have h_aeval_zero_2 : (k : ℝ) * (t * (P + E₁)) = k * t * (P + E₁) := by ring
  rw [h_aeval_zero_2] at log_height_bound_7
  have h_log_height_nonneg_4 : 0 ≤ (k : ℝ) * t * (P + E₁) := by positivity
  rcases le_or_gt ((k : ℝ) * t * (P + E₁)) η' with h | h
  · have h1 : ((k : ℝ) * t * (P + E₁) - η') * η' + ((k : ℝ) * t * (P + E₁) - η') ^ 2 / (2 * k) ≤ 0 := by
      have e : ((k : ℝ) * t * (P + E₁) - η') * η' + ((k : ℝ) * t * (P + E₁) - η') ^ 2 / (2 * k) =
          ((k : ℝ) * t * (P + E₁) - η') * ((2 * k - 1) * η' + k * t * (P + E₁)) / (2 * k) := by
        field_simp
        ring
      rw [e]
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      apply mul_nonpos_of_nonpos_of_nonneg (by linarith)
      have : 0 ≤ (2 * (k : ℝ) - 1) * η' := mul_nonneg (by linarith) hη
      linarith
    have h2 : 0 ≤ ((k : ℝ) * t) ^ 2 * (P ^ 2 - P' ^ 2) / 2 := by
      have : 0 ≤ P ^ 2 - P' ^ 2 := by nlinarith
      positivity
    have h3 : 0 ≤ ((k : ℝ) * t) ^ 2 * (P * (E₁ + E₂) + E₁ ^ 2 / 2) := by positivity
    linarith
  · have h1 : ((k : ℝ) * t * (P + E₁) - η') ^ 2 / (2 * k) ≤ ((k : ℝ) * t * (P + E₁) - η') ^ 2 / 2 := by
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
    have h3 : ((k : ℝ) * t) ^ 2 * (P' ^ 2 - 2 * P * E₂) ≤ η' ^ 2 := by
      rcases le_or_gt E₂ P' with h4 | h4
      · have h5 : 0 ≤ (k : ℝ) * t * (P' - E₂) := mul_nonneg h_last_bound_3 (by linarith)
        have reduction_coordinate_height_dichotomy : ((k : ℝ) * t * (P' - E₂)) ^ 2 ≤ η' ^ 2 := pow_le_pow_left₀ h5 ideal_restriction_norm_bound 2
        have h7 : P' ^ 2 - 2 * P * E₂ ≤ (P' - E₂) ^ 2 := by nlinarith
        have z_sub_x_ne_zero := mul_le_mul_of_nonneg_left h7 (sq_nonneg ((k : ℝ) * t))
        nlinarith
      · have h7 : P' ^ 2 - 2 * P * E₂ ≤ 0 := by nlinarith
        have z_sub_x_ne_zero := mul_le_mul_of_nonneg_left h7 (sq_nonneg ((k : ℝ) * t))
        nlinarith [sq_nonneg η']
    have h_sub_ne_zero : ((k : ℝ) * t * (P + E₁)) ^ 2 = ((k : ℝ) * t) ^ 2 * (P + E₁) ^ 2 := by ring
    nlinarith

theorem sqrt_difference_bound {S S' : ℝ} (im_lower_bound_relaxation : 3 / 4 * Real.sqrt S ≤ Real.sqrt S') :
    Real.sqrt S ^ 2 - Real.sqrt S' ^ 2 ≤ max 0 (S - S') := by
  rcases le_or_gt 0 S' with hS' | hS'
  · rcases le_or_gt 0 S with hS | hS
    · rw [Real.sq_sqrt hS, Real.sq_sqrt hS']
      exact le_max_right _ _
    · rw [Real.sqrt_eq_zero'.2 hS.le, Real.sq_sqrt hS']
      calc (0 : ℝ) ^ 2 - S' ≤ 0 := by nlinarith
        _ ≤ max 0 (S - S') := le_max_left _ _
  · have h0 : Real.sqrt S' = 0 := Real.sqrt_eq_zero'.2 hS'.le
    have h1 : Real.sqrt S = 0 := le_antisymm (by linarith) (Real.sqrt_nonneg _)
    calc Real.sqrt S ^ 2 - Real.sqrt S' ^ 2 = 0 := by rw [h0, h1]; ring
      _ ≤ max 0 (S - S') := le_max_left _ _

theorem sqrt_error_bound_with_Q {k : ℕ} (hk : 1 ≤ k) {t S S' E₁ E₂ η' main_quantity Q : ℝ} (ht : 0 ≤ t) (h_approx_condition : 0 ≤ E₁)
    (h_prob_indep_bound_5 : 0 ≤ E₂) (hη : 0 ≤ η') (ideal_restriction_norm_bound : k * t * (Real.sqrt S' - E₂) ≤ η')
    (log_height_bound_7 : main_quantity ≤ (k * (t * (Real.sqrt S + E₁)) - η') * η' + (k * (t * (Real.sqrt S + E₁)) - η') ^ 2 / (2 * k))
    (im_lower_bound_relaxation : 3 / 4 * Real.sqrt S ≤ Real.sqrt S') (hle : Real.sqrt S' ≤ Real.sqrt S)
    (gram_det_result : k * t * (S - S') / 2 ≤ Q) (hQ : 0 ≤ Q) :
    main_quantity ≤ k * t * Q + (k * t) ^ 2 * (Real.sqrt S * (E₁ + E₂) + E₁ ^ 2 / 2) := by
  have h1 := energy_difference_inequality hk ht (Real.sqrt_nonneg _) hle h_approx_condition h_prob_indep_bound_5 hη ideal_restriction_norm_bound log_height_bound_7
  have h2 := sqrt_difference_bound im_lower_bound_relaxation
  have hl : 0 ≤ (k : ℝ) * t := by positivity
  have h4 : (k : ℝ) * t * max 0 (S - S') / 2 ≤ Q := by
    rcases le_total (S - S') 0 with h | h
    · rw [max_eq_left h]; simpa using hQ
    · rw [max_eq_right h]; exact gram_det_result
  have h3 : ((k : ℝ) * t) ^ 2 * (Real.sqrt S ^ 2 - Real.sqrt S' ^ 2) / 2 ≤ k * t * Q := by
    calc ((k : ℝ) * t) ^ 2 * (Real.sqrt S ^ 2 - Real.sqrt S' ^ 2) / 2
        ≤ ((k : ℝ) * t) ^ 2 * max 0 (S - S') / 2 := by gcongr
      _ = k * t * ((k * t) * max 0 (S - S') / 2) := by ring
      _ ≤ k * t * Q := by gcongr
  linarith

theorem algebraic_rearrangement_analytic_error_bounds {q M k' T h ϖ t s : ℝ} (hk' : k' ≠ 0) (hT : T ≠ 0) :
    q * M * (k' * h * t * ϖ + h ^ 2 + M * k' ^ 2 * s ^ 3 + k' ^ 2 * t ^ 2 / T) / k' =
      q * M * (t * h * ϖ + h ^ 2 / k' + (M * k' * s ^ 3 + k' * t ^ 2 / T)) := by
  field_simp
  ring

theorem h_sq_over_k_bound {u k' h : ℝ} (hu : 0 < u) (h_k_ge_one : u ^ 30 / 4 ≤ k') :
    h ^ 2 / k' ≤ (2 * h / u ^ 15) ^ 2 := by
  have h_k'_pos : 0 < k' := lt_of_lt_of_le (by positivity) h_k_ge_one
  calc h ^ 2 / k' ≤ h ^ 2 / (u ^ 30 / 4) := div_le_div_of_nonneg_left (sq_nonneg h) (by positivity) h_k_ge_one
    _ = (2 * h / u ^ 15) ^ 2 := by field_simp; ring

theorem mixed_term_bound {u M k' T t s : ℝ} (hu1 : 1 ≤ u) (h_mul_vec_zero : M ≤ u ^ 3) (h_k'_pos : 0 ≤ k')
    (h_one_le_kp2 : k' ≤ u ^ 30) (hT : T = u ^ 3000) (height_one_spectrum_of_maximal : t = s ^ 2) (hs : u ^ 3000 ≤ s) :
    M * k' * s ^ 3 + k' * t ^ 2 / T ≤ (2 * t / u ^ 50) ^ 2 := by
  have hu0 : 0 < u := by linarith
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have e1 : M * k' * s ^ 3 ≤ t ^ 2 / u ^ 100 := by
    rw [le_div_iff₀ (by positivity), height_one_spectrum_of_maximal]
    have hMk : M * k' ≤ u ^ 33 := by
      calc M * k' ≤ u ^ 3 * u ^ 30 := mul_le_mul h_mul_vec_zero h_one_le_kp2 h_k'_pos (by positivity)
        _ = u ^ 33 := by ring
    have pow_u_le_s : u ^ 133 ≤ s := le_trans (pow_le_pow_right₀ hu1 (by norm_num)) hs
    calc M * k' * s ^ 3 * u ^ 100 = (M * k') * u ^ 100 * s ^ 3 := by ring
      _ ≤ u ^ 33 * u ^ 100 * s ^ 3 := by gcongr
      _ = u ^ 133 * s ^ 3 := by ring
      _ ≤ s * s ^ 3 := by gcongr
      _ = (s ^ 2) ^ 2 := by ring
  have e2 : k' * t ^ 2 / T ≤ t ^ 2 / u ^ 100 := by
    rw [hT, div_le_div_iff₀ (by positivity) (by positivity)]
    calc k' * t ^ 2 * u ^ 100 ≤ u ^ 30 * t ^ 2 * u ^ 100 := by gcongr
      _ = t ^ 2 * u ^ 130 := by ring
      _ ≤ t ^ 2 * u ^ 3000 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by norm_num)) (sq_nonneg t)
  have eval_rename_sum_inr_eq_aeval_map : (2 * t / u ^ 50) ^ 2 = 4 * (t ^ 2 / u ^ 100) := by field_simp; ring
  have bounded_rational_projection_from_linear_map : 0 ≤ t ^ 2 / u ^ 100 := by positivity
  rw [eval_rename_sum_inr_eq_aeval_map]
  linarith

theorem T_root_le_T {X q M a₁ a₂ a₃ : ℝ} (zero_character_bounded_denominator : 0 ≤ q) (omega1_relation : 0 ≤ M) (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂) (h₃ : 0 ≤ a₃)
    (hX : X ≤ q * M * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2)) :
    Real.sqrt X ≤ Real.sqrt q * Real.sqrt M * (a₁ + a₂ + a₃) := by
  have hsum : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 ≤ (a₁ + a₂ + a₃) ^ 2 := by
    have := mul_nonneg h₁ h₂
    have := mul_nonneg h₁ h₃
    have := mul_nonneg h₂ h₃
    have e : (a₁ + a₂ + a₃) ^ 2 = a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + 2 * (a₁ * a₂ + a₁ * a₃ + a₂ * a₃) := by ring
    linarith
  have log_bound_8 : X ≤ (Real.sqrt q * Real.sqrt M * (a₁ + a₂ + a₃)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt zero_character_bounded_denominator, Real.sq_sqrt omega1_relation]
    exact le_trans hX (mul_le_mul_of_nonneg_left hsum (mul_nonneg zero_character_bounded_denominator omega1_relation))
  calc Real.sqrt X ≤ Real.sqrt ((Real.sqrt q * Real.sqrt M * (a₁ + a₂ + a₃)) ^ 2) := Real.sqrt_le_sqrt log_bound_8
    _ = _ := Real.sqrt_sq (by positivity)

theorem sqrt_product_bound_analytic_error_bounds {q k h ϖ t : ℝ} (zero_character_bounded_denominator : 0 ≤ q) (hϖ : 0 ≤ ϖ) (ht : 0 ≤ t) (h_decay_product_le_one : q * k * ϖ ≤ 1)
    (hhk : 16 * h ≤ k * t) : Real.sqrt q * Real.sqrt (t * h * ϖ) ≤ t / 4 := by
  rw [← Real.sqrt_mul zero_character_bounded_denominator]
  have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_left hhk (mul_nonneg (mul_nonneg zero_character_bounded_denominator ht) hϖ)
  have bounded_rational_projection_from_linear_map := mul_le_mul_of_nonneg_left h_decay_product_le_one (sq_nonneg t)
  have e : q * (t * h * ϖ) ≤ (t / 4) ^ 2 := by
    have bounded_height_and_index_main_implication : q * t * ϖ * (k * t) = t ^ 2 * (q * k * ϖ) := by ring
    have nonzero_weight_existence_main_implication_chains_2 : q * t * ϖ * (16 * h) = 16 * (q * (t * h * ϖ)) := by ring
    have h_weight : (t / 4) ^ 2 = t ^ 2 / 16 := by ring
    linarith
  calc Real.sqrt (q * (t * h * ϖ)) ≤ Real.sqrt ((t / 4) ^ 2) := Real.sqrt_le_sqrt e
    _ = t / 4 := Real.sqrt_sq (by positivity)

theorem scaled_height_bound_analytic_error_bounds {u h t : ℝ} (hu1 : 1 ≤ u) (ht : 0 ≤ t) (hh : 16 * h ≤ u ^ 3 * t) :
    u * (2 * h / u ^ 15) ≤ t / 4 := by
  have hu0 : 0 < u := by linarith
  have e : u * (2 * h / u ^ 15) = 2 * u * h / u ^ 15 := by ring
  rw [e, div_le_iff₀ (by positivity)]
  have f1 := mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ 2 * u)
  have f2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by norm_num : 4 ≤ 15)) ht
  have swap_first_second_components : 0 ≤ t * u ^ 15 := by positivity
  have pair_four_eq_and : 2 * u * (u ^ 3 * t) = 2 * (t * u ^ 4) := by ring
  have pair_five_eq_ex : 2 * u * (16 * h) = 16 * (2 * u * h) := by ring
  linarith

theorem scaled_time_bound {u t : ℝ} (hu : 100 ≤ u) (ht : 0 ≤ t) : u * (2 * t / u ^ 50) ≤ t / 4 := by
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have e : u * (2 * t / u ^ 50) = 2 * u * t / u ^ 50 := by ring
  rw [e, div_le_iff₀ (by positivity)]
  have f1 : 8 * u ≤ u ^ 2 := by nlinarith
  have f2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by norm_num : 2 ≤ 50)) ht
  have swap_first_second_components := mul_le_mul_of_nonneg_left f1 ht
  have pair_four_eq_and : t * (8 * u) = 4 * (2 * u * t) := by ring
  linarith

theorem combined_scaled_bound {u k h t : ℝ} (hu : 100 ≤ u) (transition_matrix_existence : 0 ≤ k) (hku : k ≤ u ^ 3) (h0 : 0 ≤ h) (ht : 0 ≤ t) :
    k * (2 * h / u ^ 15) + k * (2 * t / u ^ 50) ≤ 2 * ((k * t + h) / u ^ 10) := by
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have k_ratio_bound : k * (2 * h / u ^ 15) ≤ h / u ^ 10 := by
    have e : k * (2 * h / u ^ 15) = 2 * k * h / u ^ 15 := by ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have f1 : 2 * u ^ 13 ≤ u ^ 15 := by
      have e2 : u ^ 15 = u ^ 13 * u ^ 2 := by ring
      rw [e2]
      have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ u ^ 2 by nlinarith) (pow_pos hu0 13).le
      linarith
    calc 2 * k * h * u ^ 10 ≤ 2 * u ^ 3 * h * u ^ 10 := by gcongr
      _ = h * (2 * u ^ 13) := by ring
      _ ≤ h * u ^ 15 := mul_le_mul_of_nonneg_left f1 h0
  have k_bound_ratio : k * (2 * t / u ^ 50) ≤ 2 * k * t / u ^ 10 := by
    have e : k * (2 * t / u ^ 50) = 2 * k * t / u ^ 50 := by ring
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hu1 (by norm_num))
  have hsplit : 2 * ((k * t + h) / u ^ 10) = h / u ^ 10 + 2 * k * t / u ^ 10 + h / u ^ 10 := by ring
  have log_height_bound_6 : 0 ≤ h / u ^ 10 := by positivity
  linarith

theorem sqrt_expression_double_bound {q u M k k' T h ϖ t s : ℝ} (zero_character_bounded_denominator : 0 ≤ q) (q_le_u : q ≤ u) (h_decay_product_le_one : q * k * ϖ ≤ 1)
    (hϖ : 0 ≤ ϖ) (hu : 100 ≤ u) (hM1 : 1 ≤ M) (h_mul_vec_zero : M ≤ u ^ 3) (from_membership : 1 ≤ k) (hku : k ≤ u ^ 3)
    (h_k_ge_one : u ^ 30 / 4 ≤ k') (h_one_le_kp2 : k' ≤ u ^ 30) (hT : T = u ^ 3000) (h0 : 0 ≤ h)
    (hhk : 16 * h ≤ k * t) (height_one_spectrum_of_maximal : t = s ^ 2) (hs : u ^ 3000 ≤ s) :
    Real.sqrt (q * M * (k' * h * t * ϖ + h ^ 2 + M * k' ^ 2 * s ^ 3 + k' ^ 2 * t ^ 2 / T) / k') ≤
        t * Real.sqrt M ∧
      k * Real.sqrt M *
          Real.sqrt (q * M * (k' * h * t * ϖ + h ^ 2 + M * k' ^ 2 * s ^ 3 + k' ^ 2 * t ^ 2 / T) / k') ≤
        Real.sqrt q * M * (k * Real.sqrt (t * h * ϖ) + 2 * ((k * t + h) / u ^ 10)) := by
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have height_of_finite_family_nonneg : 0 ≤ t := by rw [height_one_spectrum_of_maximal]; positivity
  have h_k'_pos : 0 < k' := lt_of_lt_of_le (by positivity) h_k_ge_one
  have omega1_relation : 0 ≤ M := by linarith
  have valuation_subring_integral : T ≠ 0 := by rw [hT]; positivity
  rw [algebraic_rearrangement_analytic_error_bounds h_k'_pos.ne' valuation_subring_integral]
  have hsq₁ : Real.sqrt (t * h * ϖ) ^ 2 = t * h * ϖ := Real.sq_sqrt (by positivity)
  have h2 := h_sq_over_k_bound (h := h) hu0 h_k_ge_one
  have h3 := mixed_term_bound hu1 h_mul_vec_zero h_k'_pos.le h_one_le_kp2 hT height_one_spectrum_of_maximal hs
  have bounded_integral_power_and_root := T_root_le_T (X := q * M * (t * h * ϖ + h ^ 2 / k' + (M * k' * s ^ 3 + k' * t ^ 2 / T))) zero_character_bounded_denominator omega1_relation
    (Real.sqrt_nonneg (t * h * ϖ)) (by positivity : 0 ≤ 2 * h / u ^ 15) (by positivity : 0 ≤ 2 * t / u ^ 50)
    (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg zero_character_bounded_denominator omega1_relation))
  have u_is_unit : Real.sqrt q ≤ u := le_trans (Real.sqrt_le_sqrt q_le_u) (sqrt_le_x_for_large_x hu1)
  constructor
  · have period_matrix_col0 := sqrt_product_bound_analytic_error_bounds zero_character_bounded_denominator hϖ height_of_finite_family_nonneg h_decay_product_le_one hhk
    have hh : 16 * h ≤ u ^ 3 * t := le_trans hhk (mul_le_mul_of_nonneg_right hku height_of_finite_family_nonneg)
    have geodesic_triangle_bound := scaled_height_bound_analytic_error_bounds hu1 height_of_finite_family_nonneg hh
    have weight_vector_root_height_bounds_3_3 := scaled_time_bound hu height_of_finite_family_nonneg
    have w_le_basic_open := mul_le_mul_of_nonneg_right u_is_unit (by positivity : 0 ≤ 2 * h / u ^ 15)
    have h_cancel_2 := mul_le_mul_of_nonneg_right u_is_unit (by positivity : 0 ≤ 2 * t / u ^ 50)
    have torsion_setup_w_four_eq_zero : Real.sqrt q * (Real.sqrt (t * h * ϖ) + 2 * h / u ^ 15 + 2 * t / u ^ 50) ≤ t := by
      have e : Real.sqrt q * (Real.sqrt (t * h * ϖ) + 2 * h / u ^ 15 + 2 * t / u ^ 50) =
          Real.sqrt q * Real.sqrt (t * h * ϖ) + Real.sqrt q * (2 * h / u ^ 15) +
            Real.sqrt q * (2 * t / u ^ 50) := by ring
      have e2 : u * (2 * h / u ^ 15) = (2 * h / u ^ 15) * u := by ring
      have eval_rename_sum_inr_eq_aeval_map : u * (2 * t / u ^ 50) = (2 * t / u ^ 50) * u := by ring
      have bounded_rational_projection_from_linear_map : Real.sqrt q * (2 * h / u ^ 15) = (2 * h / u ^ 15) * Real.sqrt q := by ring
      have bounded_height_and_index_main_implication : Real.sqrt q * (2 * t / u ^ 50) = (2 * t / u ^ 50) * Real.sqrt q := by ring
      linarith
    calc _ ≤ Real.sqrt q * Real.sqrt M * (Real.sqrt (t * h * ϖ) + 2 * h / u ^ 15 + 2 * t / u ^ 50) := bounded_integral_power_and_root
      _ = Real.sqrt M * (Real.sqrt q * (Real.sqrt (t * h * ϖ) + 2 * h / u ^ 15 + 2 * t / u ^ 50)) := by ring
      _ ≤ Real.sqrt M * t := mul_le_mul_of_nonneg_left torsion_setup_w_four_eq_zero (Real.sqrt_nonneg _)
      _ = t * Real.sqrt M := by ring
  · have hk := combined_scaled_bound hu (by linarith) hku h0 height_of_finite_family_nonneg
    have transition_matrix_existence : 0 ≤ k * Real.sqrt M := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    calc _ ≤ k * Real.sqrt M * (Real.sqrt q * Real.sqrt M *
            (Real.sqrt (t * h * ϖ) + 2 * h / u ^ 15 + 2 * t / u ^ 50)) := mul_le_mul_of_nonneg_left bounded_integral_power_and_root transition_matrix_existence
      _ = Real.sqrt q * (Real.sqrt M * Real.sqrt M) *
            (k * Real.sqrt (t * h * ϖ) + (k * (2 * h / u ^ 15) + k * (2 * t / u ^ 50))) := by ring
      _ = Real.sqrt q * M *
            (k * Real.sqrt (t * h * ϖ) + (k * (2 * h / u ^ 15) + k * (2 * t / u ^ 50))) := by
          rw [Real.mul_self_sqrt omega1_relation]
      _ ≤ Real.sqrt q * M * (k * Real.sqrt (t * h * ϖ) + 2 * ((k * t + h) / u ^ 10)) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.sqrt_nonneg _) omega1_relation)
          linarith

theorem eq_map_sum {R₀ k L Y e₁ e₂ b w τ : ℝ} (hR₀ : 0 ≤ R₀) (hL : 0 ≤ L) (hY : 0 ≤ Y) (hw : 0 ≤ w)
    (he₁ : e₁ ≤ w) (he₂ : e₂ ≤ w) (hb : b ≤ w + 1) (hτ : R₀ * k ^ 2 * L ≤ τ) :
    12 * R₀ * k ^ 2 * L * (2 * (Y + e₁) + b) + 4 * R₀ * k ^ 2 * L * e₂ ≤ 40 * τ * (Y + w + 1) := by
  have hF : 0 ≤ R₀ * k ^ 2 * L := by positivity
  have h0 : 12 * (2 * (Y + e₁) + b) + 4 * e₂ ≤ 40 * (Y + w + 1) := by linarith
  have h1 := mul_le_mul_of_nonneg_left h0 hF
  have h2 := mul_le_mul_of_nonneg_right hτ (by positivity : (0 : ℝ) ≤ 40 * (Y + w + 1))
  have e1 : R₀ * k ^ 2 * L * (12 * (2 * (Y + e₁) + b) + 4 * e₂) =
      12 * R₀ * k ^ 2 * L * (2 * (Y + e₁) + b) + 4 * R₀ * k ^ 2 * L * e₂ := by ring
  have e2 : τ * (40 * (Y + w + 1)) = 40 * τ * (Y + w + 1) := by ring
  linarith

end spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results.analytic_error_bounds
