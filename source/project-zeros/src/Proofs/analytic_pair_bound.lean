module

public import Proofs.quadratic_error_bounds

@[expose] public section

namespace spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results.analytic_error_bounds

theorem analytic_bound_pair {k : ℕ} (hk : 1 ≤ k) {c def_energy_form : ℕ} {C R₀ t s Θ M a H T : ℝ} (ht : 0 < t) (height_one_spectrum_of_maximal : t = s ^ 2)
    (hs1 : 1 ≤ s) (homomorphism_lift_via_surjection : (k : ℝ) ≤ s) (h_theta_ge_100 : 100 ≤ Θ) (hM1 : 1 ≤ M) (h_extend_scalars : C ≤ Θ ^ def_energy_form)
    (height_power_bound : 10 ^ 8 * Θ ^ (def_energy_form + 3) ≤ Θ ^ c) (height_bound_7 : 10 ^ 8 * Θ ^ (def_energy_form + 5) ≤ Θ ^ c) (h_length_bound_2 : (k : ℝ) ≤ T)
    (h_log_abs_norm : Real.log T ≤ Θ) (hρ : R₀ ≤ 207 * Θ ^ 2 * Real.sqrt M * t) (hR1 : 1 ≤ R₀) (imaginary_part_inequality : 1 ≤ a)
    (main_implication_one_holds_number_theoretic_transfer : a ≤ 2) (one_le_h : 1 ≤ H) (l_le_l_plus_kq : Real.log (2 * H) ≤ 2 * Θ)
    (h_ceil_bound_15 : k * (2 * (207 * Θ ^ 2 * Real.sqrt M)) ≤ t) :
    C * k * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k) ≤ k * t * (M * Θ ^ c * t) / 4 ∧
      C * k ^ 2 * (2 * R₀) * Real.log (2 * a * H * k * (2 * R₀)) ≤ k * t * (M * Θ ^ c * t) / 4 := by
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith
  have omega1_relation : (0 : ℝ) ≤ M := by linarith
  have h_sqrt_nonneg_10 := Real.sqrt_nonneg M
  have m_le_m_sq : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt omega1_relation
  have sqrt_le_m : Real.sqrt M ≤ M := sqrt_le_x_for_large_x hM1
  have pow_nonneg_6 : 0 ≤ Θ ^ def_energy_form := pow_nonneg h_cast_nonneg_4.le _
  have h_nonneg_2 : 0 ≤ (k : ℝ) * M * t ^ 2 := by positivity
  have h_delta_bound_3 : 0 ≤ 207 * Θ ^ 2 * Real.sqrt M * t := by positivity
  have inverse_complexity_factor : (k : ℝ) * t * (M * Θ ^ c * t) / 4 = Θ ^ c * (k * M * t ^ 2) / 4 := by ring
  constructor
  · have h_lambda_le_one : 0 ≤ Real.log (Real.exp 1 * k) := by
      apply Real.log_nonneg
      have := Real.add_one_le_exp (1 : ℝ)
      nlinarith
    have hlk : Real.log (Real.exp 1 * k) ≤ 2 * Θ := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (ne_of_gt (by linarith)), Real.log_exp]
      have := Real.log_le_log (by linarith) h_length_bound_2
      linarith
    have hy0 : 0 ≤ (k : ℝ) * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) h_lambda_le_one
    have hy : (k : ℝ) * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k) ≤
        k * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) ^ 2 * (2 * Θ) := by
      have i_two_ge_one : (2 * R₀) ^ 2 ≤ (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have alpha_plus_three_le_two_pow_i_two := mul_le_mul i_two_ge_one hlk h_lambda_le_one (sq_nonneg _)
      have index_type_d_lower_bound_one := mul_le_mul_of_nonneg_left alpha_plus_three_le_two_pow_i_two (Nat.cast_nonneg (α := ℝ) k)
      linarith
    have hC := mul_le_mul h_extend_scalars hy hy0 pow_nonneg_6
    have teichmuller_lift_one_teichmuller_lift_aggregation : Θ ^ def_energy_form * ((k : ℝ) * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) ^ 2 * (2 * Θ)) =
        342792 * Θ ^ (def_energy_form + 5) * (k * M * t ^ 2) := by
      calc _ = 342792 * (Θ ^ def_energy_form * Θ ^ 5) * (k * (Real.sqrt M * Real.sqrt M) * t ^ 2) := by ring
        _ = _ := by rw [m_le_m_sq, ← pow_add]
    have w_lower_bound := mul_le_mul_of_nonneg_right height_bound_7 h_nonneg_2
    have filtration_weight := mul_nonneg (pow_nonneg h_cast_nonneg_4.le (def_energy_form + 5)) h_nonneg_2
    have mod_qn_lift : C * k * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k) =
        C * ((k : ℝ) * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k)) := by ring
    rw [mod_qn_lift, inverse_complexity_factor]
    linarith only [hC, teichmuller_lift_one_teichmuller_lift_aggregation, w_lower_bound, filtration_weight]
  · have one_le_two_k_x : (1 : ℝ) ≤ 2 * a * H := by nlinarith
    have index_ratio : (1 : ℝ) ≤ k * (2 * R₀) := by nlinarith
    have nonvanishing_log_representation : Real.log (2 * a * H * k * (2 * R₀)) = Real.log (2 * a * H) + Real.log (k * (2 * R₀)) := by
      rw [show (2 : ℝ) * a * H * k * (2 * R₀) = (2 * a * H) * (k * (2 * R₀)) by ring,
        Real.log_mul (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]
    have h_log_two_nonneg : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have l_ne_one : Real.log (2 * a * H) ≤ 3 * Θ := by
      have e1 : Real.log (2 * a * H) ≤ Real.log (2 * (2 * H)) := Real.log_le_log (by linarith) (by nlinarith)
      rw [Real.log_mul (x := 2) (y := 2 * H)  (by norm_num) (ne_of_gt (by linarith))] at e1
      linarith
    have h_k_le_d : (k : ℝ) * (2 * R₀) ≤ t ^ 2 := by
      have i_two_ge_one : (k : ℝ) * (2 * R₀) ≤ k * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      have index_type_d_lower_bound_one := mul_le_mul_of_nonneg_right h_ceil_bound_15 ht.le
      have e : (k : ℝ) * (2 * (207 * Θ ^ 2 *  Real.sqrt M * t)) = k * (2 * (207 * Θ ^ 2 * Real.sqrt M)) * t := by
        ring
      have e2 : t * t = t ^ 2 := by ring
      linarith
    have hlt : Real.log (k * (2 * R₀)) ≤ 4 *  s := by
      have e1 : Real.log (k * (2 * R₀)) ≤ Real.log (t ^ 2) := Real.log_le_log (by linarith) h_k_le_d
      have e2 : Real.log (t ^ 2) = 4 * Real.log s := by
        rw [height_one_spectrum_of_maximal, ← pow_mul, Real.log_pow]
        norm_num
      have eval_rename_sum_inr_eq_aeval_map : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (by linarith)
      linarith
    have h_last_bound_3 : 0 ≤ Real.log (2 * a * H) + Real.log (k * (2 * R₀)) := by
      have := Real.log_nonneg one_le_two_k_x
      have := Real.log_nonneg index_ratio
      linarith
    have hc1 : 0 ≤ (k : ℝ) ^ 2 * (2 * (207 *  Θ ^ 2 * Real.sqrt M * t)) := by positivity
    have hy0 : 0 ≤ (k : ℝ) ^ 2 * (2 * R₀) *   Real.log (2 * a * H * k * (2 * R₀)) := by
      rw [nonvanishing_log_representation]
      exact mul_nonneg (by positivity) h_last_bound_3
    have hy : (k : ℝ) ^ 2 * (2 * R₀) * Real.log (2 * a * H * k * (2 * R₀)) ≤
        k ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) * (3 * Θ + 4 * s) := by
      rw [nonvanishing_log_representation]
      have i_two_ge_one : Real.log (2 * a * H) + Real.log (k * (2 * R₀)) ≤ 3 * Θ + 4 * s := by linarith
      have alpha_plus_three_le_two_pow_i_two := mul_le_mul (mul_le_mul_of_nonneg_left
        (show 2 * R₀ ≤ 2 * (207 * Θ ^ 2 * Real.sqrt M * t) by linarith) (sq_nonneg (k : ℝ))) i_two_ge_one h_last_bound_3 hc1
      linarith
    have hC := mul_le_mul h_extend_scalars hy hy0 pow_nonneg_6
    have index_type_d_lower_bound_one : 3 * Θ + 4 * s ≤ 7 * Θ * s := by nlinarith
    have k_times_index_type_d_bounded_by := mul_le_mul homomorphism_lift_via_surjection sqrt_le_m h_sqrt_nonneg_10 (by linarith)
    have c1 : 0 ≤ Θ ^ def_energy_form * ((k : ℝ) ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t))) := mul_nonneg pow_nonneg_6 hc1
    have aeval_ring_hom_transcendence_composite_result := mul_le_mul_of_nonneg_left index_type_d_lower_bound_one c1
    have e1 : Θ ^ def_energy_form * ((k : ℝ) ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t))) * (7 * Θ * s) =
        2898 * Θ ^ (def_energy_form + 3) * (k * t * s) * (k * Real.sqrt M) := by ring
    have c2 : 0 ≤ 2898 * Θ ^ (def_energy_form + 3) * ((k : ℝ) * t * s) := by
      have := pow_nonneg h_cast_nonneg_4.le (def_energy_form + 3)
      have : 0 ≤ (k : ℝ) * t * s := by positivity
      positivity
    have j_cusp_form_discriminant_decay := mul_le_mul_of_nonneg_left k_times_index_type_d_bounded_by c2
    have e2 : 2898 * Θ ^ (def_energy_form + 3) * ((k : ℝ) * t * s) * (s * M) = 2898 * Θ ^ (def_energy_form + 3) * (k * M * t ^ 2) := by
      rw [show t ^ 2 = t * s ^ 2 by rw [← height_one_spectrum_of_maximal]; ring]
      ring
    have h_growth_bound_13 := mul_le_mul_of_nonneg_right height_power_bound h_nonneg_2
    have hn3 := mul_nonneg (pow_nonneg h_cast_nonneg_4.le (def_energy_form + 3)) h_nonneg_2
    have mod_qn_lift : C * k ^ 2 * (2 * R₀) * Real.log (2 * a * H * k * (2 * R₀)) =
        C * ((k : ℝ) ^ 2 * (2 * R₀) * Real.log (2 * a * H * k * (2 * R₀))) := by ring
    have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : Θ ^ def_energy_form * ((k : ℝ) ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) * (3 * Θ + 4 * s)) =
        Θ ^ def_energy_form * ((k : ℝ) ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t))) * (3 * Θ + 4 * s) := by ring
    rw [mod_qn_lift, inverse_complexity_factor]
    linarith only [hC, derivation_mul_valuation_bound_valuation_quadratic_form_bounds, aeval_ring_hom_transcendence_composite_result, e1, j_cusp_form_discriminant_decay, e2, h_growth_bound_13, hn3]

end spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results.analytic_error_bounds
