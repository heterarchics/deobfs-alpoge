module
public import Proofs.cost_bound_thresholds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.Base.threshold_cost_bounds.main_hypothesis_bundle_threshold_cost_bounds

open additive_combinatorics_sieve spectral_character_approximation

variable {C₀ C residue_norm_map ϑ B : ℝ} {K ce : ℕ} {x : ℝ} {sc : sieve_parameter_context} {h ε Θ : ℝ} {n κ triangular_number_shifted N : ℕ}
  (H : main_hypothesis_bundle_threshold_cost_bounds C₀ C residue_norm_map ϑ B K ce x sc h ε Θ n κ triangular_number_shifted N)
include H

theorem property_holds_main_hypothesis_bundle : matrix_word_data.parameter_constraints_predicate_height_bounds (h * sc.T ^ 2) sc.T 1 := by
  have hT := H.sc_T_at_least_one
  have h_t_sq_ge_9 := H.sc_T_at_least_one_billion
  have hh := H.h_at_least_one
  have hc := (scaled_bound_lower_bounds C₀ K).1
  have valuation_power_ratio_2 : sc.T ^ 6 ≤ h := (pow_le_pow_right₀ hT (by omega)).trans H.hS.t_pow_le_h
  have h_indep_family_2 : sc.T ≤ sc.T ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hT
  have iterated_tower_bounds_2 : sc.T ^ 2 ≤ h * sc.T ^ 2 := le_mul_of_one_le_left (by positivity) hh
  refine ⟨by linarith, h_t_sq_ge_9, by linarith, ?_, ?_, le_rfl, ⟨sc.ω, ?_⟩⟩
  · calc sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
      _ ≤ h * sc.T ^ 2 := mul_le_mul_of_nonneg_right valuation_power_ratio_2 (by positivity)
  · rw [div_le_one (by linarith)]; exact hT
  · have h_mem_t : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh hT
    have hle : h * sc.T ^ 2 ≤ (h * sc.T) ^ 2 :=
      calc h * sc.T ^ 2 = 1 * (h * sc.T ^ 2) := by ring
        _ ≤ h * (h * sc.T ^ 2) := mul_le_mul_of_nonneg_right hh (mul_nonneg (by linarith) (sq_nonneg _))
        _ = (h * sc.T) ^ 2 := by ring
    calc (h * sc.T ^ 2) ^ 140 ≤ ((h * sc.T) ^ 2) ^ 140 := pow_le_pow_left₀ (by linarith) hle 140
      _ = (h * sc.T) ^ 280 := by ring
      _ ≤ (h * sc.T) ^ scaled_natural_bound C₀ K := pow_le_pow_right₀ h_mem_t (by omega)
      _ ≤ sc.ω.Λ := H.hS.scale_bound

theorem theta_pow_le_T {m : ℕ} (hm : m ≤ scaled_natural_bound C₀ K) : Θ ^ m ≤ sc.T :=
  (pow_le_pow_right₀ H.Theta_at_least_one hm).trans H.h_scaled_bound_le_threshold

theorem theta_K_power_le_T : Θ ^ K ≤ sc.T := H.theta_pow_le_T (by have := (scaled_bound_lower_bounds C₀ K).2; omega)

theorem N_le_T : (N : ℝ) ≤ sc.T := H.h_scaled_bound_8.trans (H.theta_pow_le_T (by have := (scaled_bound_lower_bounds C₀ K).2; omega))

theorem theta_pow_le_T_one_hundredth : Θ ^ (2 * K + base_threshold_constant C₀ + 5) ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hΘ := H.Theta_at_least_one
  have h0 : 0 ≤ Θ ^ (2 * K + base_threshold_constant C₀ + 5) := by positivity
  have h1 : (Θ ^ (2 * K + base_threshold_constant C₀ + 5)) ^ 100 ≤ sc.T := by
    rw [← pow_mul, mul_comm]; exact H.h_scaled_bound_le_threshold
  calc Θ ^ (2 * K + base_threshold_constant C₀ + 5) = ((Θ ^ (2 * K + base_threshold_constant C₀ + 5)) ^ 100) ^ (((100 : ℕ) : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast h0 (by norm_num)).symm
    _ ≤ sc.T ^ (((100 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = sc.T ^ (1 / 100 : ℝ) := by norm_num

theorem two_N_le_T_one_hundredth : (N : ℝ) * 2 ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hΘ := H.Theta_at_least_one
  have mf_height_exponent_bound : 2 ≤ Θ := by linarith [H.h_lower_bound_11, H.h_x_le_theta]
  calc (N : ℝ) * 2 ≤ Θ ^ (2 * K + 1) * Θ := mul_le_mul H.h_scaled_bound_8 mf_height_exponent_bound (by norm_num) (by positivity)
    _ = Θ ^ (2 * K + 2) := by ring
    _ ≤ Θ ^ (2 * K + base_threshold_constant C₀ + 5) := pow_le_pow_right₀ hΘ (by omega)
    _ ≤ _ := H.theta_pow_le_T_one_hundredth

theorem zero_le_T_neg_half : (N : ℝ) * 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
  rw [mul_zero]; exact Real.rpow_nonneg (by linarith [H.sc_T_at_least_one]) _

theorem theta_neg_max_le_x_neg_A (A : ℝ) : Θ ^ (-(max A 0)) ≤ x ^ (-A) := by
  have hx := H.x_at_least_one
  rcases le_total 0 A with hA | hA
  · rw [max_eq_left hA]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) H.h_x_le_theta (by linarith)
  · rw [max_eq_right hA, neg_zero, Real.rpow_zero]
    exact Real.one_le_rpow hx (by linarith)

theorem log_sum_le_T_sq_div_billion : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log triangular_number_shifted + n + Real.log ((κ : ℝ) * n))) ≤
    h * sc.T ^ 2 / 10 ^ 9 := by
  have hn := H.n_at_least_one
  have hh := H.h_at_least_one
  have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) ≤ h := by linarith
  have hk := H.kappa_at_least_one_scaled_T_parameter_bounds
  have hC := H.hC
  have hΘ := H.Theta_at_least_one
  have h3 : 0 < cost_bound_expr C₀ residue_norm_map := by unfold cost_bound_expr; have := abs_nonneg residue_norm_map; linarith [H.hC₀]
  have hP : 0 ≤ C * h * ((κ : ℝ) * (n + 1)) * n :=
    mul_nonneg (mul_nonneg (mul_nonneg hC.le height_bound_with_discriminant_height_and_lattice_definitions) (by positivity)) (by positivity)
  have s1 : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log triangular_number_shifted + n + Real.log ((κ : ℝ) * n))) ≤
      (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (cost_bound_expr C₀ residue_norm_map * n * n)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (H.combined_log_linear_bound.trans (mul_le_mul_of_nonneg_left H.log_n_le_n (mul_pos h3 H.n_positive).le)) hP) (Nat.cast_nonneg N)
  have hpre : 0 ≤ C * cost_bound_expr C₀ residue_norm_map * h * N * (n : ℝ) ^ 3 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC.le h3.le) height_bound_with_discriminant_height_and_lattice_definitions) (Nat.cast_nonneg N)) (by positivity)
  have hn1 : (n : ℝ) + 1 ≤ 2 * n := by linarith
  have s2 : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (cost_bound_expr C₀ residue_norm_map * n * n)) ≤
      4 * C * cost_bound_expr C₀ residue_norm_map * h * (N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) := by
    calc (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (cost_bound_expr C₀ residue_norm_map * n * n))
        = C * cost_bound_expr C₀ residue_norm_map * h * N * (n : ℝ) ^ 3 * ((κ : ℝ) * (n + 1)) := by ring
      _ ≤ C * cost_bound_expr C₀ residue_norm_map * h * N * (n : ℝ) ^ 3 * ((2 * ε⁻¹ ^ 2) * (2 * n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul H.kappa_le_two_epsilon_inverse_squared hn1 (by positivity) (by positivity)) hpre
      _ = 4 * C * cost_bound_expr C₀ residue_norm_map * h * (N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) := by ring
  have n_le_e : (n : ℝ) ^ base_threshold_constant C₀ ≤ Θ ^ base_threshold_constant C₀ :=
    pow_le_pow_left₀ (by positivity) (H.n_le_x.trans H.h_x_le_theta) _
  have main_theorem_chain_2_main_implication_chains : (N : ℝ) * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4) ≤ Θ ^ (2 * K + 1 + base_threshold_constant C₀) := by
    rw [pow_add]
    exact mul_le_mul H.h_scaled_bound_8 (H.epsilon_inverse_squared_times_n4_bound.trans n_le_e) (by positivity) (by positivity)
  have hxK : 4 * C * cost_bound_expr C₀ residue_norm_map * 10 ^ 9 ≤ Θ := H.hxK.trans H.h_x_le_theta
  have main_theorem_chain_3_main_implication_chains : Θ ^ (2 * K + 1 + base_threshold_constant C₀) * Θ ≤ sc.T := by
    rw [← pow_succ]; exact H.theta_pow_le_T (by have := (scaled_bound_lower_bounds C₀ K).2; omega)
  have hT := H.sc_T_at_least_one
  have h_indep_family_2 : sc.T ≤ sc.T ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hT
  have hq : 0 ≤ Θ ^ (2 * K + 1 + base_threshold_constant C₀) := by positivity
  have hQ : 0 ≤ 4 * C * cost_bound_expr C₀ residue_norm_map * 10 ^ 9 :=
    (mul_pos (mul_pos (mul_pos (by norm_num) hC) h3) (by norm_num)).le
  have hypotheses_implication_chain : 4 * C * cost_bound_expr C₀ residue_norm_map * h * (N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) * 10 ^ 9 ≤ h * sc.T ^ 2 := by
    calc 4 * C * cost_bound_expr C₀ residue_norm_map * h * (N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) * 10 ^ 9
        = h * ((N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) * (4 * C * cost_bound_expr C₀ residue_norm_map * 10 ^ 9)) := by ring
      _ ≤ h * (Θ ^ (2 * K + 1 + base_threshold_constant C₀) * Θ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul main_theorem_chain_2_main_implication_chains hxK hQ hq) height_bound_with_discriminant_height_and_lattice_definitions
      _ ≤ h * sc.T ^ 2 := mul_le_mul_of_nonneg_left (main_theorem_chain_3_main_implication_chains.trans h_indep_family_2) height_bound_with_discriminant_height_and_lattice_definitions
  rw [le_div_iff₀ (by norm_num)]
  exact (mul_le_mul_of_nonneg_right (s1.trans s2) (by norm_num)).trans hypotheses_implication_chain

theorem t_five_log_h_times_t_sq_le_h : sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ h := by
  have hT := H.sc_T_at_least_one
  have hh := H.h_at_least_one
  have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) ≤ h := by linarith
  have hc := (scaled_bound_lower_bounds C₀ K).1
  have h_continuous_3 : sc.T ^ 28 ≤ h := (pow_le_pow_right₀ hT (by omega)).trans H.hS.t_pow_le_h
  obtain ⟨s, hs0, h_matroid_closure_2⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 4 = h :=
    ⟨h ^ ((4 : ℕ) : ℝ)⁻¹, Real.rpow_nonneg height_bound_with_discriminant_height_and_lattice_definitions _, Real.rpow_inv_natCast_pow height_bound_with_discriminant_height_and_lattice_definitions (by norm_num)⟩
  have aw_sq_bound : sc.T ^ 7 ≤ s := by
    have : (sc.T ^ 7) ^ 4 ≤ s ^ 4 := by rw [h_matroid_closure_2, ← pow_mul]; exact h_continuous_3
    exact (pow_le_pow_iff_left₀ (pow_nonneg (by linarith) 7) hs0 (by norm_num)).mp this
  have iterated_tower_bounds_2 : sc.T ^ 2 ≤ h := (pow_le_pow_right₀ hT (by omega)).trans H.hS.t_pow_le_h
  have hs1 : 1 ≤ s := (one_le_pow₀ hT).trans aw_sq_bound
  have nonvanishing_log_representation : Real.log (h * sc.T ^ 2) ≤ 8 * s := by
    have h1 : Real.log (h * sc.T ^ 2) ≤ Real.log (s ^ 8) := by
      apply Real.log_le_log (by positivity)
      calc h * sc.T ^ 2 ≤ h * h := mul_le_mul_of_nonneg_left iterated_tower_bounds_2 height_bound_with_discriminant_height_and_lattice_definitions
        _ = s ^ 8 := by rw [← h_matroid_closure_2]; ring
    rw [Real.log_pow] at h1
    have h2 : Real.log s ≤ s := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < s)]
    push_cast at h1
    linarith
  have valuation_subring_integral : 0 ≤ sc.T ^ 5 := pow_nonneg (by linarith) 5
  have z_sub_x_ne_zero : 8 * sc.T ^ 5 ≤ sc.T ^ 6 := by
    have := H.sc_T_at_least_one_billion
    calc 8 * sc.T ^ 5 ≤ sc.T * sc.T ^ 5 := mul_le_mul_of_nonneg_right (by linarith) valuation_subring_integral
      _ = sc.T ^ 6 := by ring
  have h21 : sc.T ^ 6 ≤ s ^ 3 :=
    calc sc.T ^ 6 ≤ sc.T ^ 21 := pow_le_pow_right₀ hT (by norm_num)
      _ = (sc.T ^ 7) ^ 3 := by ring
      _ ≤ s ^ 3 := pow_le_pow_left₀ (pow_nonneg (by linarith) 7) aw_sq_bound 3
  calc sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 5 * (8 * s) := mul_le_mul_of_nonneg_left nonvanishing_log_representation valuation_subring_integral
    _ = (8 * sc.T ^ 5) * s := by ring
    _ ≤ sc.T ^ 6 * s := mul_le_mul_of_nonneg_right z_sub_x_ne_zero hs0
    _ ≤ s ^ 3 * s := mul_le_mul_of_nonneg_right h21 hs0
    _ = h := by rw [← h_matroid_closure_2]; ring

end spectral_character_approximation.Base.threshold_cost_bounds.main_hypothesis_bundle_threshold_cost_bounds
