module

public import Proofs.sieve_domination_bounds
public import Proofs.modular_approximation_bounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.box_coordinate_decomposition

open additive_combinatorics_sieve

theorem exp_5000c_le_T_pow_c {T c : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hc : 0 < c) : Real.exp (5000 * c) ≤ T ^ c := by
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (by positivity) hT
  rw [Real.rpow_def_of_pos valuation_subring_integral]
  apply Real.exp_le_exp.mpr
  have eval_sum_result : 1 ≤ Real.log 10 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hl : Real.log ((10 : ℝ) ^ 5000) ≤ Real.log T := Real.log_le_log (by positivity) hT
  rw [Real.log_pow] at hl
  push_cast at hl
  nlinarith

theorem bound_by_inv_T_sq_box_coordinate_decomposition_2 {T e τ : ℝ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he : e ≤ (T ^ 20)⁻¹) (g_nonzero_tau : 0 ≤ τ)
    (hτ : τ ≤ (e / T) ^ 4) : entropy_growth_bound (2 * (T ^ 10)⁻¹ + 2 * τ) T ≤ 2 * (T ^ 2)⁻¹ := by
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx : 1 ≤ T := by linarith
  have he1 : e ≤ 1 := he.trans (inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx))
  have h_ramification_tower : e / T ≤ 1 := by rw [div_le_one valuation_subring_integral]; linarith
  have obtain_result_2 : τ ≤ (T ^ 20)⁻¹ := by
    have h1 : (e / T) ^ 4 ≤ e / T := pow_le_of_le_one (by positivity) h_ramification_tower (by norm_num)
    have h2 : e / T ≤ e := div_le_self he0 analytic_approx
    linarith
  have h_pow_le_pow_48 : (T ^ 20)⁻¹ ≤ (T ^ 10)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by norm_num))
  set π := 2 * (T ^ 10)⁻¹ + 2 * τ with hπ
  have pi_ne_zero_2 : 0 ≤ π := by positivity
  have h_pi_bound : π ≤ 4 * (T ^ 10)⁻¹ := by linarith
  have hx : (0 : ℝ) < (T ^ 2)⁻¹ := by positivity
  have hx1 : (T ^ 2)⁻¹ ≤ 1 / 100 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  have hA : π ≤ ((T ^ 2)⁻¹) ^ 4 := by
    have : 4 * (T ^ 10)⁻¹ ≤ ((T ^ 2)⁻¹) ^ 4 := by
      rw [inv_pow, ← pow_mul]
      rw [show 4 * (T ^ 10)⁻¹ = (T ^ 10 / 4)⁻¹ by field_simp]
      apply inv_anti₀ (by positivity)
      have : T ^ 10 = T ^ 8 * T ^ 2 := by ring
      rw [this, show 2 * 4 = 8 by norm_num]
      have z_sub_x_ne_zero : 0 < T ^ 8 := by positivity
      have h2 : 4 ≤ T ^ 2 := by nlinarith
      nlinarith
    linarith
  have hB : π * T ≤ ((T ^ 2)⁻¹) ^ 2 := by
    have h1 : π * T ≤ 4 * (T ^ 10)⁻¹ * T := mul_le_mul_of_nonneg_right h_pi_bound valuation_subring_integral.le
    have h2 : 4 * (T ^ 10)⁻¹ * T = 4 * (T ^ 9)⁻¹ := by field_simp
    have h3 : 4 * (T ^ 9)⁻¹ ≤ ((T ^ 2)⁻¹) ^ 2 := by
      rw [inv_pow, ← pow_mul]
      rw [show 4 * (T ^ 9)⁻¹ = (T ^ 9 / 4)⁻¹ by field_simp]
      apply inv_anti₀ (by positivity)
      have : T ^ 9 = T ^ 5 * T ^ 4 := by ring
      rw [this]
      have h5 : 4 ≤ T ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 5)
      have h4 : 0 < T ^ 4 := by positivity
      nlinarith
    linarith
  have h := spectral_character_approximation.zmod_equidistribution_main.pointwise_domination_bounds.bin_entropy_plus_pi_L_bound pi_ne_zero_2 hx hx1 hA hB
  unfold entropy_growth_bound
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (T ^ 2)⁻¹)]
  exact Real.sqrt_le_sqrt h

theorem bound_by_inv_T_sq_box_coordinate_decomposition_3 {T τ' S : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ τ') (hτ' : τ' ≤ (T ^ 9)⁻¹) (hS0 : 0 ≤ S)
    (hS : S ≤ T ^ 2) : sqrt_three_tau_power_plus_tau_h τ' S ≤ 2 * (T ^ 2)⁻¹ := by
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx : 1 ≤ T := by linarith
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : 0 < (T ^ 9)⁻¹ := by positivity
  have hi1 : (T ^ 9)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx)
  have h1 : τ' ^ ((3 : ℝ) / 4) ≤ ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h0 hτ' (by norm_num)
  have h2 : ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) ≤ ((T ^ 9)⁻¹) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge kernel_preservation_bounded_height_polynomials_and_eigenform_exi hi1 (by norm_num)
  have h3 : ((T ^ 9)⁻¹) ^ ((1 : ℝ) / 2) ≤ (T ^ 4)⁻¹ := by
    rw [← Real.sqrt_eq_rpow]
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (T ^ 4)⁻¹)]
    apply Real.sqrt_le_sqrt
    rw [inv_pow, ← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by norm_num))
  have h4 : τ' * S ≤ (T ^ 4)⁻¹ := by
    have h5 : τ' * S ≤ (T ^ 9)⁻¹ * T ^ 2 := mul_le_mul hτ' hS hS0 kernel_preservation_bounded_height_polynomials_and_eigenform_exi.le
    have reduction_coordinate_height_dichotomy : (T ^ 9)⁻¹ * T ^ 2 = (T ^ 7)⁻¹ := by field_simp
    have h7 : (T ^ 7)⁻¹ ≤ (T ^ 4)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by norm_num))
    linarith
  unfold sqrt_three_tau_power_plus_tau_h
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (T ^ 2)⁻¹)]
  apply Real.sqrt_le_sqrt
  have z_sub_x_ne_zero : (2 * (T ^ 2)⁻¹) ^ 2 = 4 * (T ^ 4)⁻¹ := by field_simp; ring
  rw [z_sub_x_ne_zero]
  linarith

theorem combined_error_bound_box_coordinate_decomposition {T e τ τ' S d : ℝ} {M : ℕ} (hT : (10 : ℝ) ^ 5000 ≤ T) (he0 : 0 ≤ e)
    (he : e ≤ T ^ (-20 : ℝ)) (g_nonzero_tau : 0 ≤ τ) (hτ : τ ≤ (e / T) ^ 4) (hM : (M : ℝ) ≤ T ^ (1 / 1000 : ℝ))
    (h0 : 0 ≤ τ') (hτ' : τ' ≤ M * (T ^ 10)⁻¹) (hS0 : 0 ≤ S) (hS : S ≤ M * T ^ (1 / 1000 : ℝ)) :
    d + M * (50 * e + 20 * entropy_growth_bound (2 * (T ^ 10)⁻¹ + 2 * τ) T) + T ^ (-((1 / 3 : ℝ) ^ 1)) * Real.sqrt M +
        8 * sqrt_three_tau_power_plus_tau_h τ' S ≤ d + T ^ (-((1 / 3 : ℝ) ^ 2)) * Real.sqrt M := by
  have h_sc_lower_bound : (100 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  have d_pow_29_eq : (2 : ℝ) ≤ T ^ (2 / 9 : ℝ) := by
    refine le_trans ?_ (exp_5000c_le_T_pow_c hT (by norm_num))
    linarith [Real.add_one_le_exp (5000 * (2 / 9 : ℝ))]
  have h_t_lower_bound_4 : (212 : ℝ) ≤ T ^ (8 / 9 : ℝ) := by
    refine le_trans ?_ (exp_5000c_le_T_pow_c hT (by norm_num))
    linarith [Real.add_one_le_exp (5000 * (8 / 9 : ℝ))]
  clear hT
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx : 1 ≤ T := by linarith
  rcases Nat.eq_zero_or_pos M with omega1_relation | omega1_relation
  · subst omega1_relation
    have tau_nonneg_3 : τ' = 0 := by simp at hτ'; linarith
    have h_exists_polynomial : S = 0 := by simp at hS; linarith
    subst tau_nonneg_3 h_exists_polynomial
    simp [sqrt_three_tau_power_plus_tau_h]
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast omega1_relation
  have h_le_submodule : (M : ℝ) ≤ T := by
    refine hM.trans ?_
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = T := Real.rpow_one T
  have coroot_commutes_with_other_e : e ≤ (T ^ 20)⁻¹ := by
    rw [Real.rpow_neg valuation_subring_integral.le] at he
    exact_mod_cast he
  have hf := bound_by_inv_T_sq_box_coordinate_decomposition_2 h_sc_lower_bound he0 coroot_commutes_with_other_e g_nonzero_tau hτ
  have h_pow_le_pow_48 : (T ^ 20)⁻¹ ≤ (T ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by norm_num))
  have hδ : (M : ℝ) * (50 * e + 20 * entropy_growth_bound (2 * (T ^ 10)⁻¹ + 2 * τ) T) ≤ 90 * T⁻¹ := by
    have h1 : 50 * e + 20 * entropy_growth_bound (2 * (T ^ 10)⁻¹ + 2 * τ) T ≤ 90 * (T ^ 2)⁻¹ := by linarith
    have h2 : (M : ℝ) * (50 * e + 20 * entropy_growth_bound (2 * (T ^ 10)⁻¹ + 2 * τ) T) ≤ T * (90 * (T ^ 2)⁻¹) :=
      mul_le_mul h_le_submodule h1 (by unfold entropy_growth_bound; positivity) valuation_subring_integral.le
    have h3 : T * (90 * (T ^ 2)⁻¹) = 90 * T⁻¹ := by field_simp
    linarith
  have tau_le_inv_pow : τ' ≤ (T ^ 9)⁻¹ := by
    have h1 : (M : ℝ) * (T ^ 10)⁻¹ ≤ T * (T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right h_le_submodule (by positivity)
    have h2 : T * (T ^ 10)⁻¹ = (T ^ 9)⁻¹ := by field_simp
    linarith
  have hS2 : S ≤ T ^ 2 := by
    have h1 : T ^ (1 / 1000 : ℝ) ≤ T := by
      calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
        _ = T := Real.rpow_one T
    have h2 : (M : ℝ) * T ^ (1 / 1000 : ℝ) ≤ T * T := mul_le_mul h_le_submodule h1 (by positivity) valuation_subring_integral.le
    nlinarith
  have hκ := bound_by_inv_T_sq_box_coordinate_decomposition_3 h_sc_lower_bound h0 tau_le_inv_pow hS0 hS2
  have hκ' : 8 * sqrt_three_tau_power_plus_tau_h τ' S ≤ 16 * T⁻¹ := by
    have h1 : (T ^ 2)⁻¹ ≤ T⁻¹ := inv_anti₀ valuation_subring_integral (by nlinarith)
    linarith
  have hsq : (1 : ℝ) ≤ Real.sqrt M := by rw [Real.one_le_sqrt]; exact hM1
  set a := T ^ (-((1 / 3 : ℝ) ^ 2)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos valuation_subring_integral _
  have h13 : T ^ (-((1 / 3 : ℝ) ^ 1)) = a * (T ^ (2 / 9 : ℝ))⁻¹ := by
    rw [ha, ← Real.rpow_neg valuation_subring_integral.le, ← Real.rpow_add valuation_subring_integral]
    norm_num
  have h_one_in_sup : T⁻¹ = a * (T ^ (8 / 9 : ℝ))⁻¹ := by
    rw [ha, ← Real.rpow_neg valuation_subring_integral.le, ← Real.rpow_add valuation_subring_integral, ← Real.rpow_neg_one]
    norm_num
  have h_inv_pow_le_half : (T ^ (2 / 9 : ℝ))⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) d_pow_29_eq
  have h_inv_t_bound_3 : (T ^ (8 / 9 : ℝ))⁻¹ ≤ 1 / 212 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) h_t_lower_bound_4
  have hA : T ^ (-((1 / 3 : ℝ) ^ 1)) * Real.sqrt M ≤ a / 2 * Real.sqrt M := by
    rw [h13]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have := mul_le_mul_of_nonneg_left h_inv_pow_le_half ha0.le
    linarith
  have hB : 106 * T⁻¹ ≤ a / 2 * Real.sqrt M := by
    rw [h_one_in_sup]
    have h1 := mul_le_mul_of_nonneg_left h_inv_t_bound_3 ha0.le
    have h2 : a / 2 ≤ a / 2 * Real.sqrt M := le_mul_of_one_le_right (by positivity) hsq
    nlinarith
  have hsum : a / 2 * Real.sqrt M + a / 2 * Real.sqrt M = a * Real.sqrt M := by ring
  linarith

end spectral_character_approximation.canonical_submodule_pair.box_coordinate_decomposition
