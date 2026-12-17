module
public import Proofs.theta_power_bounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.Base.threshold_cost_bounds.main_hypothesis_bundle_threshold_cost_bounds

open additive_combinatorics_sieve spectral_character_approximation

variable {C₀ C residue_norm_map ϑ B : ℝ} {K ce : ℕ} {x : ℝ} {sc : sieve_parameter_context} {h ε Θ : ℝ} {n κ triangular_number_shifted N : ℕ}
  (H : main_hypothesis_bundle_threshold_cost_bounds C₀ C residue_norm_map ϑ B K ce x sc h ε Θ n κ triangular_number_shifted N)
include H

theorem sqrt_product_inequality : Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
    (C * n ^ 3 * Real.sqrt (ε * κ) + C * zmod_equidistribution_main.sieve_decay_power sc 9)) ≤
    sqrt_plus_linear C₀ C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by
  have hk := H.kappa_at_least_one_scaled_T_parameter_bounds
  have hn := H.n_at_least_one
  have hl := H.log_n_at_least_one
  have hε0 := H.epsilon_positive
  have hC := H.hC
  have hq : 1 ≤ ((n : ℝ) + 1) * n * Real.log n :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hn) hl
  have hL : Real.log ε⁻¹ + 2 ≤ (2 * C₀ + 10) * Real.log n := by rw [H.log_epsilon_inverse]; nlinarith
  have hA : Real.sqrt N * Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) ≤
      Real.sqrt (2 * C₀ + 10) * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg N),
      ← Real.sqrt_mul (show (0 : ℝ) ≤ 2 * C₀ + 10 by linarith [H.hC₀])]
    apply Real.sqrt_le_sqrt
    have hp : 0 ≤ (κ : ℝ) * N * (n + 1) * n := by positivity
    calc (N : ℝ) * ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2))
        = ((κ : ℝ) * N * (n + 1) * n) * (Real.log ε⁻¹ + 2) := by ring
      _ ≤ ((κ : ℝ) * N * (n + 1) * n) * ((2 * C₀ + 10) * Real.log n) := mul_le_mul_of_nonneg_left hL hp
      _ = (2 * C₀ + 10) * ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by ring
  have reduction_coordinate_height_dichotomy : (n : ℝ) ^ 6 * ε ≤ 1 := by
    have hr := H.n_pow_neg_C0_positive
    have hr1 := H.n_pow_neg_C0_le_one
    rw [H.epsilon_squared_formula, div_pow, ← mul_div_assoc, div_le_one (pow_pos (pow_pos H.n_positive 4) 2)]
    calc (n : ℝ) ^ 6 * ((n : ℝ) ^ (-C₀)) ^ 2 ≤ (n : ℝ) ^ 6 * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hr.le hr1) (by positivity)
      _ = (n : ℝ) ^ 6 := by ring
      _ ≤ ((n : ℝ) ^ 4) ^ 2 := by rw [← pow_mul]; exact pow_le_pow_right₀ hn (by norm_num)
  have h_nonneg_product_9 : (κ : ℝ) * N ≤ (κ : ℝ) * N * (n + 1) * n * Real.log n := by
    calc (κ : ℝ) * N = (κ : ℝ) * N * 1 := by ring
      _ ≤ (κ : ℝ) * N * (((n : ℝ) + 1) * n * Real.log n) := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = (κ : ℝ) * N * (n + 1) * n * Real.log n := by ring
  have hB : Real.sqrt N * (n : ℝ) ^ 3 * Real.sqrt (ε * κ) ≤
      Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N),
      Real.sq_sqrt (mul_nonneg hε0.le (Nat.cast_nonneg κ))]
    calc (N : ℝ) * ((n : ℝ) ^ 3) ^ 2 * (ε * κ) = ((n : ℝ) ^ 6 * ε) * ((κ : ℝ) * N) := by ring
      _ ≤ 1 * ((κ : ℝ) * N) := mul_le_mul_of_nonneg_right reduction_coordinate_height_dichotomy (by positivity)
      _ ≤ _ := by rw [one_mul]; exact h_nonneg_product_9
  have hNX : (N : ℝ) ≤ (κ : ℝ) * N * (n + 1) * n * Real.log n := by
    have : (1 : ℝ) ≤ κ * (((n : ℝ) + 1) * n * Real.log n) := one_le_mul_of_one_le_of_one_le hk hq
    calc (N : ℝ) = N * 1 := by ring
      _ ≤ N * ((κ : ℝ) * (((n : ℝ) + 1) * n * Real.log n)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = (κ : ℝ) * N * (n + 1) * n * Real.log n := by ring
  have hC' : Real.sqrt N * (C * zmod_equidistribution_main.sieve_decay_power sc 9) ≤ C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by
    calc Real.sqrt N * (C * zmod_equidistribution_main.sieve_decay_power sc 9) ≤ Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) * (C * 1) :=
          mul_le_mul (Real.sqrt_le_sqrt hNX) (mul_le_mul_of_nonneg_left H.sc9_le_one hC.le)
            (mul_nonneg hC.le H.sc9_nonneg) (Real.sqrt_nonneg _)
      _ = C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by ring
  calc Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
      (C * n ^ 3 * Real.sqrt (ε * κ) + C * zmod_equidistribution_main.sieve_decay_power sc 9))
      = Real.sqrt N * Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
        C * (Real.sqrt N * (n : ℝ) ^ 3 * Real.sqrt (ε * κ)) + Real.sqrt N * (C * zmod_equidistribution_main.sieve_decay_power sc 9) := by ring
    _ ≤ Real.sqrt (2 * C₀ + 10) * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) +
        C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) +
        C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) :=
      add_le_add (add_le_add hA (mul_le_mul_of_nonneg_left hB hC.le)) hC'
    _ = sqrt_plus_linear C₀ C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by unfold sqrt_plus_linear; ring

theorem sum_exceeds_one : 1 ≤ Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
    (C * n ^ 3 * Real.sqrt (ε * κ) + C * zmod_equidistribution_main.sieve_decay_power sc 9) + C * sc.T ^ (-(49 / 50 : ℝ)) := by
  have hk := H.kappa_at_least_one_scaled_T_parameter_bounds
  have hn := H.n_at_least_one
  have hl : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg H.epsilon_inv_at_least_one
  have h1 : 1 ≤ Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) := by
    rw [Real.one_le_sqrt]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hk (by linarith)) hn) (by linarith)
  have h2 : 0 ≤ C * n ^ 3 * Real.sqrt (ε * κ) :=
    mul_nonneg (mul_nonneg H.hC.le (by positivity)) (Real.sqrt_nonneg _)
  have h3 : 0 ≤ C * zmod_equidistribution_main.sieve_decay_power sc 9 := mul_nonneg H.hC.le H.sc9_nonneg
  have h4 : 0 ≤ C * sc.T ^ (-(49 / 50 : ℝ)) :=
    mul_nonneg H.hC.le (Real.rpow_nonneg (by linarith [H.sc_T_at_least_one]) _)
  linarith

theorem log_product_le_pow : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log triangular_number_shifted + n + Real.log ((κ : ℝ) * n))) +
    sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤
    cost_times_bound_plus_sqrt_sq C₀ C residue_norm_map * h * ((κ : ℝ) * N * (n + 1)) * n ^ 2 * Real.log n := by
  have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) ≤ h := by linarith [H.h_at_least_one]
  have hC := H.hC
  have hk := H.kappa_at_least_one_scaled_T_parameter_bounds
  have hn := H.n_at_least_one
  have hl := H.log_n_at_least_one
  have hN := H.N_at_least_one_scaled_T_parameter_bounds
  have h3 : 0 < cost_bound_expr C₀ residue_norm_map := by unfold cost_bound_expr; have := abs_nonneg residue_norm_map; linarith [H.hC₀]
  have hM1 : (1 : ℝ) ≤ (κ : ℝ) * N * (n + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk hN) (by linarith)
  have hW : (1 : ℝ) ≤ (κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ hn)) hl
  have hP : 0 ≤ C * h * ((κ : ℝ) * N * (n + 1)) * n :=
    mul_nonneg (mul_nonneg (mul_nonneg hC.le height_bound_with_discriminant_height_and_lattice_definitions) (by positivity)) (by positivity)
  have s1 : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log triangular_number_shifted + n + Real.log ((κ : ℝ) * n))) ≤
      C * cost_bound_expr C₀ residue_norm_map * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := by
    calc (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log triangular_number_shifted + n + Real.log ((κ : ℝ) * n)))
        = C * h * ((κ : ℝ) * N * (n + 1)) * n * (Real.log triangular_number_shifted + n + Real.log ((κ : ℝ) * n)) := by ring
      _ ≤ C * h * ((κ : ℝ) * N * (n + 1)) * n * (cost_bound_expr C₀ residue_norm_map * n * Real.log n) :=
        mul_le_mul_of_nonneg_left H.combined_log_linear_bound hP
      _ = C * cost_bound_expr C₀ residue_norm_map * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := by ring
  have s2 : sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ 1 * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := by
    rw [one_mul]; exact H.t_five_log_h_times_t_sq_le_h.trans (le_mul_of_one_le_right height_bound_with_discriminant_height_and_lattice_definitions hW)
  have one_point_weighted_sum_probabilistic_independence_bounds : 0 ≤ h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n) := mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions (by linarith)
  have hc : C * cost_bound_expr C₀ residue_norm_map + 1 ≤ cost_times_bound_plus_sqrt_sq C₀ C residue_norm_map := by unfold cost_times_bound_plus_sqrt_sq; nlinarith [sq_nonneg (sqrt_plus_linear C₀ C)]
  calc _ ≤ C * cost_bound_expr C₀ residue_norm_map * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) +
        1 * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := add_le_add s1 s2
    _ = (C * cost_bound_expr C₀ residue_norm_map + 1) * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := by ring
    _ ≤ cost_times_bound_plus_sqrt_sq C₀ C residue_norm_map * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := mul_le_mul_of_nonneg_right hc one_point_weighted_sum_probabilistic_independence_bounds
    _ = _ := by ring

theorem log_n_leq_n : scaled_product_bound_threshold_cost_bounds C₀ C ϑ B * Real.log n ≤ n := by
  have hC := H.hC
  have hb : 0 ≤ |B| / ϑ := div_nonneg (abs_nonneg B) H.h_threshold_pos.le
  have pfaffian_as_determinant_of_submatrix := Real.sqrt_nonneg (2 * C₀ + 10)
  have h4 : 0 ≤ scaled_product_bound_threshold_cost_bounds C₀ C ϑ B := by
    unfold scaled_product_bound_threshold_cost_bounds sqrt_plus_linear; exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := H.n_positive.le
  have nonvanishing_log_representation : Real.log n ≤ 2 * Real.sqrt n := by
    have := Real.log_le_rpow_div quadratic_form_real_part_nonnegativity (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.sqrt_eq_rpow]; linarith
  have hs : 2 * scaled_product_bound_threshold_cost_bounds C₀ C ϑ B ≤ Real.sqrt n := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    have := H.scaled_bound_lower; nlinarith
  calc scaled_product_bound_threshold_cost_bounds C₀ C ϑ B * Real.log n ≤ scaled_product_bound_threshold_cost_bounds C₀ C ϑ B * (2 * Real.sqrt n) := mul_le_mul_of_nonneg_left nonvanishing_log_representation h4
    _ = (2 * scaled_product_bound_threshold_cost_bounds C₀ C ϑ B) * Real.sqrt n := by ring
    _ ≤ Real.sqrt n * Real.sqrt n := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
    _ = n := Real.mul_self_sqrt quadratic_form_real_part_nonnegativity

theorem sqrt_power_bound : 10 * Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
    (C * n ^ 3 * Real.sqrt (ε * κ) + C * zmod_equidistribution_main.sieve_decay_power sc 9) + C * sc.T ^ (-(49 / 50 : ℝ)) + 1) * Real.log sc.T ≤
    (n : ℝ) ^ 2 * Real.sqrt ((κ : ℝ) * N * (n + 1)) := by
  have hN := H.N_at_least_one_scaled_T_parameter_bounds
  have hn := H.n_at_least_one
  have hk := H.kappa_at_least_one_scaled_T_parameter_bounds
  have hC := H.hC
  have hM1 : (N : ℝ) ≤ (κ : ℝ) * N * (n + 1) := by
    calc (N : ℝ) = 1 * N * 1 := by ring
      _ ≤ (κ : ℝ) * N * (n + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hk (by positivity)) (by linarith) (by norm_num) (by positivity)
  have omega1_relation : (0 : ℝ) ≤ (κ : ℝ) * N * (n + 1) := by positivity
  have e1 : Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) =
      Real.sqrt ((κ : ℝ) * N * (n + 1)) * Real.sqrt (n * Real.log n) := by
    rw [← Real.sqrt_mul omega1_relation]; congr 1; ring
  have hnl : Real.sqrt (n * Real.log n) ≤ n :=
    calc Real.sqrt (n * Real.log n) ≤ Real.sqrt ((n : ℝ) * n) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left H.log_n_le_n (by linarith))
      _ = n := Real.sqrt_mul_self (by linarith)
  have log_height_nonneg : 0 ≤ Real.sqrt ((κ : ℝ) * N * (n + 1)) := Real.sqrt_nonneg _
  have h_card_bijection : Real.sqrt N ≤ Real.sqrt ((κ : ℝ) * N * (n + 1)) := Real.sqrt_le_sqrt hM1
  have ho : C * sc.T ^ (-(49 / 50 : ℝ)) ≤ C := by
    have : sc.T ^ (-(49 / 50 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos H.sc_T_at_least_one (by norm_num)
    nlinarith
  have h_o_nonneg : 0 ≤ C * sc.T ^ (-(49 / 50 : ℝ)) :=
    mul_nonneg hC.le (Real.rpow_nonneg (by linarith [H.sc_T_at_least_one]) _)
  have h2 : 0 ≤ sqrt_plus_linear C₀ C := by unfold sqrt_plus_linear; have := Real.sqrt_nonneg (2 * C₀ + 10); linarith
  have a1 : Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
      (C * n ^ 3 * Real.sqrt (ε * κ) + C * zmod_equidistribution_main.sieve_decay_power sc 9)) ≤
      sqrt_plus_linear C₀ C * (Real.sqrt ((κ : ℝ) * N * (n + 1)) * n) := by
    refine H.sqrt_product_inequality.trans ?_
    rw [e1]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnl log_height_nonneg) h2
  have a2 : Real.sqrt N * (C * sc.T ^ (-(49 / 50 : ℝ)) + 1) ≤ Real.sqrt ((κ : ℝ) * N * (n + 1)) * (C + 1) :=
    mul_le_mul h_card_bijection (by linarith) (by linarith) log_height_nonneg
  have a3 : Real.sqrt ((κ : ℝ) * N * (n + 1)) * (C + 1) ≤ (C + 1) * n * Real.sqrt ((κ : ℝ) * N * (n + 1)) := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ C + 1) log_height_nonneg) (by linarith : (0 : ℝ) ≤ n - 1)]
  have log_bound_8 : Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
      (C * n ^ 3 * Real.sqrt (ε * κ) + C * zmod_equidistribution_main.sieve_decay_power sc 9) + C * sc.T ^ (-(49 / 50 : ℝ)) + 1) ≤
      (sqrt_plus_linear C₀ C + C + 1) * n * Real.sqrt ((κ : ℝ) * N * (n + 1)) := by
    have := add_le_add a1 a2
    nlinarith
  have h_lt_ne_zero : 0 ≤ Real.log sc.T := Real.log_nonneg H.sc_T_at_least_one
  have hK : 10 * (sqrt_plus_linear C₀ C + C + 1) * Real.log sc.T ≤ n := by
    have hp : 0 ≤ 10 * (sqrt_plus_linear C₀ C + C + 1) := by linarith
    have h_last_bound_3 : 0 ≤ Real.log n := by linarith [H.log_n_at_least_one]
    calc 10 * (sqrt_plus_linear C₀ C + C + 1) * Real.log sc.T ≤ 10 * (sqrt_plus_linear C₀ C + C + 1) * (|B| / ϑ * Real.log n) :=
          mul_le_mul_of_nonneg_left H.log_T_bound hp
      _ ≤ 10 * (sqrt_plus_linear C₀ C + C + 1) * ((|B| / ϑ + 1) * Real.log n) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hp
      _ = scaled_product_bound_threshold_cost_bounds C₀ C ϑ B * Real.log n := by unfold scaled_product_bound_threshold_cost_bounds; ring
      _ ≤ n := H.log_n_leq_n
  calc _ = 10 * Real.log sc.T * (Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
        (C * n ^ 3 * Real.sqrt (ε * κ) + C * zmod_equidistribution_main.sieve_decay_power sc 9) + C * sc.T ^ (-(49 / 50 : ℝ)) + 1)) := by ring
    _ ≤ 10 * Real.log sc.T * ((sqrt_plus_linear C₀ C + C + 1) * n * Real.sqrt ((κ : ℝ) * N * (n + 1))) :=
        mul_le_mul_of_nonneg_left log_bound_8 (by linarith)
    _ = (10 * (sqrt_plus_linear C₀ C + C + 1) * Real.log sc.T) * (n * Real.sqrt ((κ : ℝ) * N * (n + 1))) := by ring
    _ ≤ n * (n * Real.sqrt ((κ : ℝ) * N * (n + 1))) :=
        mul_le_mul_of_nonneg_right hK (mul_nonneg (by linarith) log_height_nonneg)
    _ = (n : ℝ) ^ 2 * Real.sqrt ((κ : ℝ) * N * (n + 1)) := by ring

theorem bound_N_times_T_inv : Real.sqrt N * (C * sc.T ^ (-(49 / 50 : ℝ))) + 1 / sc.T ≤ sc.T ^ (-(4 / 5 : ℝ)) := by
  have hT := H.sc_T_at_least_one
  have valuation_subring_integral : 0 < sc.T := by linarith
  have hC := H.hC
  have hN : (N : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by linarith [H.two_N_le_T_one_hundredth, H.N_at_least_one_scaled_T_parameter_bounds]
  have hsN : Real.sqrt N ≤ sc.T ^ (1 / 200 : ℝ) := by
    calc Real.sqrt N ≤ Real.sqrt (sc.T ^ (1 / 100 : ℝ)) := Real.sqrt_le_sqrt hN
      _ = sc.T ^ (1 / 200 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  have e1 : sc.T ^ (1 / 200 : ℝ) * sc.T ^ (-(49 / 50 : ℝ)) = sc.T ^ (-(39 / 40 : ℝ)) := by
    rw [← Real.rpow_add valuation_subring_integral]; norm_num
  have e2 : 1 / sc.T ≤ sc.T ^ (-(39 / 40 : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have eval_rename_sum_inr_eq_aeval_map : sc.T ^ (-(4 / 5 : ℝ)) = sc.T ^ (7 / 40 : ℝ) * sc.T ^ (-(39 / 40 : ℝ)) := by
    rw [← Real.rpow_add valuation_subring_integral]; norm_num
  have spectrum_map_comp : C + 1 ≤ sc.T ^ (7 / 40 : ℝ) :=
    H.hxC.trans (Real.rpow_le_rpow (by linarith [H.x_at_least_one]) H.x_leq_sc_T (by norm_num))
  have hp : 0 ≤ sc.T ^ (-(39 / 40 : ℝ)) := Real.rpow_nonneg valuation_subring_integral.le _
  have hq : 0 ≤ sc.T ^ (-(49 / 50 : ℝ)) := Real.rpow_nonneg valuation_subring_integral.le _
  calc Real.sqrt N * (C * sc.T ^ (-(49 / 50 : ℝ))) + 1 / sc.T
      ≤ sc.T ^ (1 / 200 : ℝ) * (C * sc.T ^ (-(49 / 50 : ℝ))) + sc.T ^ (-(39 / 40 : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_right hsN (mul_nonneg hC.le hq)) e2
    _ = (C + 1) * sc.T ^ (-(39 / 40 : ℝ)) := by rw [← e1]; ring
    _ ≤ sc.T ^ (7 / 40 : ℝ) * sc.T ^ (-(39 / 40 : ℝ)) := mul_le_mul_of_nonneg_right spectrum_map_comp hp
    _ = sc.T ^ (-(4 / 5 : ℝ)) := eval_rename_sum_inr_eq_aeval_map.symm

theorem sqrt_sum_bound_by_sqrt_product : Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
    (C * n ^ 3 * Real.sqrt (ε * κ) + C * zmod_equidistribution_main.sieve_decay_power sc 9)) ≤
    Real.sqrt (cost_times_bound_plus_sqrt_sq C₀ C residue_norm_map * ((κ : ℝ) * N * (n + 1)) * n * Real.log n) := by
  refine H.sqrt_product_inequality.trans ?_
  have hC := H.hC
  have h2 : 0 ≤ sqrt_plus_linear C₀ C := by unfold sqrt_plus_linear; have := Real.sqrt_nonneg (2 * C₀ + 10); linarith
  have h_last_bound_3 : 0 ≤ Real.log n := by linarith [H.log_n_at_least_one]
  have h_log_height_nonneg_4 : 0 ≤ (κ : ℝ) * N * (n + 1) * n * Real.log n := mul_nonneg (by positivity) h_last_bound_3
  have h3 : 0 < cost_bound_expr C₀ residue_norm_map := by unfold cost_bound_expr; have := abs_nonneg residue_norm_map; linarith [H.hC₀]
  have hc : sqrt_plus_linear C₀ C ^ 2 ≤ cost_times_bound_plus_sqrt_sq C₀ C residue_norm_map := by
    unfold cost_times_bound_plus_sqrt_sq; have := mul_pos hC h3; linarith
  calc sqrt_plus_linear C₀ C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n)
      = Real.sqrt (sqrt_plus_linear C₀ C ^ 2 * ((κ : ℝ) * N * (n + 1) * n * Real.log n)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2]
    _ ≤ Real.sqrt (cost_times_bound_plus_sqrt_sq C₀ C residue_norm_map * ((κ : ℝ) * N * (n + 1) * n * Real.log n)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hc h_log_height_nonneg_4)
    _ = _ := by congr 1; ring

theorem poly_sqrt_over_sqrt_le_power : (C * n ^ 3 * Real.sqrt (ε * κ) + C * zmod_equidistribution_main.sieve_decay_power sc 9) / Real.sqrt ((κ : ℝ) * (n + 1)) ≤
    (n : ℝ) ^ (-C₀) := by
  have hk := H.kappa_at_least_one_scaled_T_parameter_bounds
  have hn := H.n_at_least_one
  have hC := H.hC
  have hε0 := H.epsilon_positive
  have hr := H.n_pow_neg_C0_positive
  have hr1 := H.n_pow_neg_C0_le_one
  have heq := H.epsilon_squared_formula
  have cost_bound_scaled := H.cost_bound_scaled
  obtain ⟨ρ, hρ⟩ : ∃ ρ, (n : ℝ) ^ (-C₀) = ρ := ⟨_, rfl⟩
  rw [hρ] at heq hr hr1 ⊢
  have hM : 0 < Real.sqrt ((κ : ℝ) * (n + 1)) := Real.sqrt_pos.mpr (by positivity)
  have h_kappa_prop_2 : (κ : ℝ) ≤ κ * (n + 1) := le_mul_of_one_le_right (Nat.cast_nonneg κ) (by linarith)
  have a1 : Real.sqrt (ε * κ) ≤ Real.sqrt ε * Real.sqrt ((κ : ℝ) * (n + 1)) := by
    rw [← Real.sqrt_mul hε0.le]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h_kappa_prop_2 hε0.le)
  have a2 : ε⁻¹ ≤ Real.sqrt ((κ : ℝ) * (n + 1)) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    linarith [H.epsilon_inverse_squared_le_kappa]
  have h_n_ge_four : (0 : ℝ) < (n : ℝ) ^ 4 := pow_pos H.n_positive 4
  have h_second_component_10 : Real.sqrt ε = ρ / (n : ℝ) ^ 4 := by
    rw [heq, Real.sqrt_sq (div_nonneg hr.le h_n_ge_four.le)]
  have c0 : C * (n : ℝ) ^ 3 * (ρ / (n : ℝ) ^ 4) ≤ ρ / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ h_n_ge_four (by norm_num)]
    have : (2 * C) * ((n : ℝ) ^ 3 * ρ) ≤ n * ((n : ℝ) ^ 3 * ρ) :=
      mul_le_mul_of_nonneg_right cost_bound_scaled (mul_pos (pow_pos H.n_positive 3) hr).le
    nlinarith
  have h_eight_m_sq : (n : ℝ) ≤ ((n : ℝ) ^ 4) ^ 2 := by
    rw [← pow_mul]; exact le_self_pow₀ hn (by norm_num)
  have c1 : C * ε ≤ ρ / 2 := by
    rw [heq, div_pow, mul_div_assoc', div_le_div_iff₀ (pow_pos h_n_ge_four 2) (by norm_num)]
    have p1 : ρ ^ 2 ≤ ρ := by nlinarith
    have p2 : C * ρ ^ 2 * 2 ≤ 2 * C * ρ := by nlinarith
    have two_pow_le_ack_three : 2 * C * ρ ≤ n * ρ := mul_le_mul_of_nonneg_right cost_bound_scaled hr.le
    have pow_four_le_two_pow : (n : ℝ) * ρ ≤ ((n : ℝ) ^ 4) ^ 2 * ρ := mul_le_mul_of_nonneg_right h_eight_m_sq hr.le
    linarith
  have choice_2_aI1_n1_le_k0_2T : C * (n : ℝ) ^ 3 * Real.sqrt (ε * κ) ≤ ρ / 2 * Real.sqrt ((κ : ℝ) * (n + 1)) :=
    calc C * (n : ℝ) ^ 3 * Real.sqrt (ε * κ) ≤ C * (n : ℝ) ^ 3 * (Real.sqrt ε * Real.sqrt ((κ : ℝ) * (n + 1))) :=
          mul_le_mul_of_nonneg_left a1 (mul_nonneg hC.le (by positivity))
      _ = (C * (n : ℝ) ^ 3 * (ρ / (n : ℝ) ^ 4)) * Real.sqrt ((κ : ℝ) * (n + 1)) := by rw [h_second_component_10]; ring
      _ ≤ ρ / 2 * Real.sqrt ((κ : ℝ) * (n + 1)) := mul_le_mul_of_nonneg_right c0 hM.le
  have d1 : 1 ≤ ε * Real.sqrt ((κ : ℝ) * (n + 1)) :=
    calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε0.ne').symm
      _ ≤ ε * Real.sqrt ((κ : ℝ) * (n + 1)) := mul_le_mul_of_nonneg_left a2 hε0.le
  have choice_a_n1_bound : C * zmod_equidistribution_main.sieve_decay_power sc 9 ≤ ρ / 2 * Real.sqrt ((κ : ℝ) * (n + 1)) :=
    calc C * zmod_equidistribution_main.sieve_decay_power sc 9 ≤ C * 1 := mul_le_mul_of_nonneg_left H.sc9_le_one hC.le
      _ ≤ C * (ε * Real.sqrt ((κ : ℝ) * (n + 1))) := mul_le_mul_of_nonneg_left d1 hC.le
      _ = (C * ε) * Real.sqrt ((κ : ℝ) * (n + 1)) := by ring
      _ ≤ ρ / 2 * Real.sqrt ((κ : ℝ) * (n + 1)) := mul_le_mul_of_nonneg_right c1 hM.le
  rw [div_le_iff₀ hM]
  linarith

end spectral_character_approximation.Base.threshold_cost_bounds.main_hypothesis_bundle_threshold_cost_bounds
