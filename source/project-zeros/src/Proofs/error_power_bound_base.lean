module
public import Proofs.base_hypotheses_log_bounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.base_hypotheses.Base

variable {T h Y witt_vector_root_data Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y witt_vector_root_data Θ η s c K n)
include b

set_option maxHeartbeats 400000 in
theorem error_bound_base_case {C₃ bilinear_vanishing_main_implication h_weight r rr o a ρ ε m C : ℝ} (nd_coeff_result : |C₃| ≤ K) (h_sub_ne_zero : Θ ^ 100 * bilinear_vanishing_main_implication ≤ η) (w_pos_seven : h_weight ≤ bilinear_vanishing_main_implication)
    (h_nonneg_31 : 0 ≤ h_weight) (hr0 : 0 ≤ r) (hr : r ≤ n) (h_threshold_count_nonneg : 0 ≤ rr) (h_r_le_r_prime : rr ≤ witt_vector_root_data) (h_o_nonneg : 0 ≤ o)
    (h_bound_127 : o ≤ T ^ (-(1 / 2 : ℝ))) (ha : a = 7 / 5 * h) (rho_cont_diff : 1 ≤ ρ) (hε : 0 ≤ ε) (hm : 1 ≤ m) (hC : |C₃| ≤ C) :
    (C₃ * (ε + 2 / T) + C₃ * h_weight + C₃ * η * Real.sqrt (r * witt_vector_root_data) + C₃ * Real.sqrt (rr + 1) * o + C₃ * T⁻¹) * m +
        C₃ * (Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + h_weight) ≤ (C * ε + Real.sqrt η) * m := by
  have hK' : C₃ ≤ K := (le_abs_self C₃).trans nd_coeff_result
  have degree_upper_bound_2 : C₃ ≤ C := (le_abs_self C₃).trans hC
  have key : ∀ x : ℝ, 0 ≤ x → C₃ * x ≤ K * x := fun x hx => mul_le_mul_of_nonneg_right hK' hx
  have hK1 := b.k_lower_bound_2
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hΘ := b.hundred_le_Theta
  have h_diff_in_ideal_2 := b.h_lower_bound_31
  have b_field := b.w_le_theta
  have hT := b.base_T_strictly_positive
  have t_inv_span_singleton := b.T_inv_leq_T_neg_half
  have valuation_subring_integral : 0 ≤ T⁻¹ := inv_nonneg.mpr hT.le
  have hη := b.h_eta_pos_4
  have zero_character_bounded_denominator : 0 ≤ Real.sqrt (rr + 1) := Real.sqrt_nonneg _
  have hq : Real.sqrt (rr + 1) ≤ Θ + 1 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith only [h_r_le_r_prime, b_field, hΘ, h_threshold_count_nonneg]
  have mf_height_exponent_bound : 2 * (Θ + 1) ≤ Θ ^ 2 := by nlinarith only [hΘ]
  have k_subset_k' : K ≤ K * Θ ^ 2 := le_mul_of_one_le_right hK0 (by nlinarith only [hΘ])
  have t1 : C₃ * (ε + 2 / T) ≤ C * ε + Real.sqrt η / 100 := by
    have h2 : C₃ * (2 / T) ≤ Real.sqrt η / 100 := by
      have h1 : C₃ * (2 / T) ≤ (2 * K) * T ^ (-(1 / 2 : ℝ)) := by
        calc C₃ * (2 / T) ≤ K * (2 / T) := key _ (div_nonneg (by norm_num) hT.le)
          _ = (2 * K) * T⁻¹ := by ring
          _ ≤ (2 * K) * T ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left t_inv_span_singleton (by linarith)
      exact h1.trans (b.x_T_neg_half_le_sqrt_eta_div_100 (by linarith only [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ Θ ^ 2 by nlinarith only [hΘ]) hK0]))
    rw [mul_add]; linarith only [h2, mul_le_mul_of_nonneg_right degree_upper_bound_2 hε]
  have cartan_element_bracket_action : C₃ * h_weight ≤ Real.sqrt η / 100 := (key h_weight h_nonneg_31).trans (b.K_e_le_sqrt_eta_div_100 h_sub_ne_zero w_pos_seven h_nonneg_31)
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : C₃ * η * Real.sqrt (r * witt_vector_root_data) ≤ Real.sqrt η / 100 := by
    have hs : Real.sqrt (r * witt_vector_root_data) ≤ witt_vector_root_data := by
      have r_le_theta : r ≤ witt_vector_root_data := hr.trans b.n_le_two_en
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith only [mul_le_mul_of_nonneg_right r_le_theta (by linarith : (0 : ℝ) ≤ witt_vector_root_data)]
    calc C₃ * η * Real.sqrt (r * witt_vector_root_data) = C₃ * (η * Real.sqrt (r * witt_vector_root_data)) := by ring
      _ ≤ K * (η * Real.sqrt (r * witt_vector_root_data)) := key _ (mul_nonneg hη.le (Real.sqrt_nonneg _))
      _ ≤ K * (η * witt_vector_root_data) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left   hs hη.le) hK0
      _ = K * η * witt_vector_root_data := by ring
      _ ≤ Real.sqrt η / 100 := b.K_eta_w_le_sqrt_eta_div_100
  have symplectic_action_implies_matrix_en : C₃ * Real.sqrt (rr + 1) * o ≤ Real.sqrt η / 100 := by
    calc C₃ * Real.sqrt (rr + 1) * o = C₃ * (Real.sqrt (rr + 1) * o) := by ring
      _ ≤ K * (Real.sqrt (rr + 1) * o) := key _ (mul_nonneg zero_character_bounded_denominator h_o_nonneg)
      _ = (K * Real.sqrt (rr + 1)) * o := by ring
      _ ≤ (K * Real.sqrt (rr + 1)) * T ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h_bound_127 (mul_nonneg hK0 zero_character_bounded_denominator)
      _ ≤ Real.sqrt η / 100 :=
          b.x_T_neg_half_le_sqrt_eta_div_100 (mul_le_mul_of_nonneg_left (hq.trans (by linarith)) hK0)
  have height_decrease_and_nor_bound_conclusion : C₃ * T⁻¹ ≤ Real.sqrt η / 100 := by
    calc C₃ * T⁻¹ ≤ K * T⁻¹ := key _ valuation_subring_integral
      _ ≤ K * T ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left t_inv_span_singleton hK0
      _ ≤ Real.sqrt η / 100 := b.x_T_neg_half_le_sqrt_eta_div_100 k_subset_k'
  have h_sqrt_pos : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have hA : C₃ * (ε + 2 / T) + C₃ * h_weight + C₃ * η * Real.sqrt (r * witt_vector_root_data) + C₃ * Real.sqrt (rr + 1) * o + C₃ * T⁻¹ ≤
      C * ε + Real.sqrt η / 2 := by linarith only [t1, cartan_element_bracket_action, bound_on_bind_one_pow_lie_lattice_entry_bounds, symplectic_action_implies_matrix_en, height_decrease_and_nor_bound_conclusion, h_sqrt_pos]
  have h_a_eq_rho_a_prime : T ≤ a * ρ := by
    rw [ha]
    have h1 := b.h_at_least_one
    linarith only [b.base_T_leq_h, h1, mul_le_mul_of_nonneg_left rho_cont_diff (by linarith : (0 : ℝ) ≤ h)]
  have a_rho_pos : 0 < a * ρ := lt_of_lt_of_le hT h_a_eq_rho_a_prime
  have hinv : 1 / (a * ρ) ≤ T⁻¹ := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le hT h_a_eq_rho_a_prime
  have h_log_height_nonneg_4 : 0 ≤ Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + h_weight :=
    add_nonneg (add_nonneg (mul_nonneg zero_character_bounded_denominator (add_nonneg h_o_nonneg valuation_subring_integral)) (one_div_nonneg.mpr a_rho_pos.le)) h_nonneg_31
  have hB : C₃ * (Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + h_weight) ≤ Real.sqrt η / 2 := by
    have s1 : K * (Real.sqrt (rr + 1) * (o + T⁻¹)) ≤ Real.sqrt η / 100 := by
      calc K * (Real.sqrt (rr + 1) * (o + T⁻¹)) ≤ K * (Real.sqrt (rr + 1) * (2 * T ^ (-(1 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) zero_character_bounded_denominator) hK0
        _ = (2 * K * Real.sqrt (rr + 1)) * T ^ (-(1 / 2 : ℝ)) := by ring
        _ ≤ Real.sqrt η / 100 := b.x_T_neg_half_le_sqrt_eta_div_100 (by
            linarith only [mul_le_mul_of_nonneg_left (show 2 * Real.sqrt (rr + 1) ≤ Θ ^ 2 by linarith only [hq, mf_height_exponent_bound]) hK0])
    have s2 : K * (1 / (a * ρ)) ≤ Real.sqrt η / 100 :=
      (mul_le_mul_of_nonneg_left hinv hK0).trans
        ((mul_le_mul_of_nonneg_left t_inv_span_singleton hK0).trans (b.x_T_neg_half_le_sqrt_eta_div_100 k_subset_k'))
    have main_theorem_chain_2_main_implication_chains : K * h_weight ≤ Real.sqrt η / 100 := b.K_e_le_sqrt_eta_div_100 h_sub_ne_zero w_pos_seven h_nonneg_31
    calc C₃ * (Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + h_weight)
        ≤ K * (Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + h_weight) := key _ h_log_height_nonneg_4
      _ = K * (Real.sqrt (rr + 1) * (o + T⁻¹)) + K * (1 / (a * ρ)) + K * h_weight := by ring
      _ ≤ Real.sqrt η / 2 := by linarith only [s1, s2, main_theorem_chain_2_main_implication_chains, h_sqrt_pos]
  have hm0 : 0 ≤ m := by linarith
  calc _ ≤ (C * ε + Real.sqrt η / 2) * m + Real.sqrt η / 2 * m :=
        add_le_add (mul_le_mul_of_nonneg_right hA hm0)
          (hB.trans (le_mul_of_one_le_right (by linarith) hm))
    _ = (C * ε + Real.sqrt η) * m := by ring

theorem power_bound_exponential_base_hypotheses_derived_bounds {τ : ℝ} {E : ℕ} (hτ : h⁻¹ ≤ τ) (hlo : 3 * (n : ℝ) * Real.log Y ≤ E * Real.log 2) :
    10 * Y ^ n * T ≤ τ * (2 : ℝ) ^ E := by
  have hh := b.h_at_least_one
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := by linarith
  have hT := b.sc_T_lower_bound
  have h_mem_t := b.base_hT_positive
  have log_height_nonneg : 0 < Y := lt_of_lt_of_le h_mem_t b.h_y_bound
  have eval_sum_result : (10 : ℝ) ≤ h * T := by nlinarith
  have h_extra_bound_2 := b.log_hT_le_log_Y
  have l_ne_one : 1 ≤ Real.log (h * T) := b.base_log_T_at_least_one.trans b.base_log_T_leq_log_hT
  have log10_le_log_ht : Real.log 10 ≤ Real.log (h * T) := Real.log_le_log (by norm_num) eval_sum_result
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast b.h_threshold_8
  have h2n : 2 * Real.log Y ≤ n * Real.log Y := mul_le_mul_of_nonneg_right hn2 (by linarith)
  have hP0 : 0 < 10 * (h * T) * Y ^ n := by positivity
  have hP : 10 * (h * T) * Y ^ n ≤ (2 : ℝ) ^ E := by
    rw [← Real.log_le_log_iff hP0 (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) h_mem_t.ne', Real.log_pow, Real.log_pow]
    linarith only [hlo, h2n, log10_le_log_ht, h_extra_bound_2, l_ne_one]
  have e : 10 * Y ^ n * T = (10 * (h * T) * Y ^ n) * h⁻¹ := by
    rw [show 10 * (h * T) * Y ^ n * h⁻¹ = 10 * Y ^ n * T * (h * h⁻¹) by ring, mul_inv_cancel₀ height_bound_with_discriminant_height_and_lattice_definitions.ne', mul_one]
  rw [e, mul_comm τ]
  exact mul_le_mul hP hτ (inv_nonneg.mpr height_bound_with_discriminant_height_and_lattice_definitions.le) (by positivity)

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.base_hypotheses.Base
