module
public import Proofs.base_hypotheses_log_bounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.base_hypotheses.Base

variable {T h Y witt_vector_root_data Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y witt_vector_root_data Θ η s c K n)
include b

theorem log_linear_inequality_base_hypotheses_derived_bounds {C₂ rr : ℝ} (hC₂ : |C₂| ≤ K) (h_r_le_r_prime : rr ≤ witt_vector_root_data) : C₂ * Real.log T + 2 * rr ≤ 3 * Θ := by
  have hL := b.base_log_T_at_least_one
  have h1 : C₂ * Real.log T ≤ K * Real.log T :=
    mul_le_mul_of_nonneg_right ((le_abs_self C₂).trans hC₂) (by linarith)
  have h2 := b.K_logT_le_n
  have h3 := b.n_le_two_en
  have h4 := b.w_le_theta
  linarith

theorem sqrt_bounded_expression_inequality {C₂ bilinear_vanishing_main_implication h_weight r rr o : ℝ} (hC₂ : |C₂| ≤ K) (h_sub_ne_zero : Θ ^ 100 * bilinear_vanishing_main_implication ≤ η) (w_pos_seven : h_weight ≤ bilinear_vanishing_main_implication) (h_nonneg_31 : 0 ≤ h_weight)
    (hr0 : 0 ≤ r) (hr : r ≤ n) (h_threshold_count_nonneg : 0 ≤ rr) (h_r_le_r_prime : rr ≤ witt_vector_root_data) (h_o_nonneg : 0 ≤ o) (h_bound_127 : o ≤ T ^ (-(1 / 2 : ℝ))) :
    C₂ * h_weight + C₂ * η * Real.sqrt (r * witt_vector_root_data) + C₂ * Real.sqrt (rr + 1) * o + C₂ * T⁻¹ ≤ Real.sqrt η := by
  have hCK : C₂ ≤ K := (le_abs_self C₂).trans hC₂
  have hK1 := b.k_lower_bound_2
  have h_diff_in_ideal_2 := b.h_lower_bound_31
  have b_field := b.w_le_theta
  have hη := b.h_eta_pos_4
  have hT := b.base_T_strictly_positive
  have t1 : C₂ * h_weight ≤ Real.sqrt η / 100 :=
    (mul_le_mul_of_nonneg_right hCK h_nonneg_31).trans (b.K_e_le_sqrt_eta_div_100 h_sub_ne_zero w_pos_seven h_nonneg_31)
  have term_vyzblb : Real.sqrt (r * witt_vector_root_data) ≤ witt_vector_root_data := by
    rw [Real.sqrt_le_left (by linarith)]
    have : r ≤ witt_vector_root_data := hr.trans b.n_le_two_en
    nlinarith
  have t2 : C₂ * η * Real.sqrt (r * witt_vector_root_data) ≤ Real.sqrt η / 100 := by
    have hs0 : 0 ≤ Real.sqrt (r * witt_vector_root_data) := Real.sqrt_nonneg _
    calc C₂ * η * Real.sqrt (r * witt_vector_root_data) ≤ K * η * Real.sqrt (r * witt_vector_root_data) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK hη.le) hs0
      _ ≤ K * η * witt_vector_root_data := mul_le_mul_of_nonneg_left term_vyzblb (by positivity)
      _ ≤ Real.sqrt η / 100 := b.K_eta_w_le_sqrt_eta_div_100
  have h_cd_positive : 0 ≤ T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hT.le _
  have h_norm_sq_bound_9 : Real.sqrt (rr + 1) ≤ Θ := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : C₂ * Real.sqrt (rr + 1) * o ≤ Real.sqrt η / 100 := by
    have hs0 : 0 ≤ Real.sqrt (rr + 1) := Real.sqrt_nonneg _
    have hx : K * Real.sqrt (rr + 1) ≤ K * Θ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      nlinarith
    calc C₂ * Real.sqrt (rr + 1) * o ≤ K * Real.sqrt (rr + 1) * o :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK hs0) h_o_nonneg
      _ ≤ K * Real.sqrt (rr + 1) * T ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h_bound_127 (by positivity)
      _ ≤ Real.sqrt η / 100 := b.x_T_neg_half_le_sqrt_eta_div_100 hx
  have symplectic_action_implies_matrix_en : C₂ * T⁻¹ ≤ Real.sqrt η / 100 := by
    have hx : K ≤ K * Θ ^ 2 := by
      have : (1 : ℝ) ≤ Θ ^ 2 := one_le_pow₀ (by linarith)
      nlinarith
    calc C₂ * T⁻¹ ≤ K * T⁻¹ := mul_le_mul_of_nonneg_right hCK (inv_nonneg.mpr hT.le)
      _ ≤ K * T ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left b.T_inv_leq_T_neg_half (by linarith)
      _ ≤ Real.sqrt η / 100 := b.x_T_neg_half_le_sqrt_eta_div_100 hx
  have : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  linarith

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.base_hypotheses.Base
