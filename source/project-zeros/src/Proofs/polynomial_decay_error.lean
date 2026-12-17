module

public import Proofs.entropy_sqrt_inequalities
public import Proofs.weighted_entropy_defs

@[expose] public section

noncomputable section

namespace spectral_character_approximation.smooth_number_approximation.polynomial_decay_error_bounds

open additive_combinatorics_sieve

theorem bound_on_for_small_v {v p T : ℝ} (cons_le_sum_pairs : 0 < v) (boolean_component_weight : v ≤ 1 / 10) (h_moller_condition : T * v ^ 2 = 1) (hp0 : 0 ≤ p)
    (hp : p ≤ 101 / 50 * v ^ 20) : entropy_growth_bound p (4 * T) ≤ 4 * v ^ 9 := by
  have coeff_ne_zero_2 : 0 < v ^ 20 := pow_pos cons_le_sum_pairs 20
  have hv1 : v ≤ 1 := by linarith
  have h_pow_le_pow_48 : v ^ 20 ≤ v ^ 18 := pow_le_pow_of_le_one cons_le_sum_pairs.le hv1 (by norm_num)
  have one_le_pow_eighteen : v ^ 18 ≤ 1 / 100 := by
    have h2 : v ^ 18 ≤ v ^ 2 := pow_le_pow_of_le_one cons_le_sum_pairs.le hv1 (by norm_num)
    nlinarith
  set p₀ : ℝ := 101 / 50 * v ^ 20 with hp₀
  have h_p0_prop : 0 < p₀ := by positivity
  have h_p0_le_half : p₀ ≤ 2⁻¹ := by rw [hp₀]; norm_num; nlinarith
  have hmono : Real.binEntropy p ≤ Real.binEntropy p₀ :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, hp.trans h_p0_le_half⟩ ⟨h_p0_prop.le, h_p0_le_half⟩ hp
  have hb2 : (1 - p₀) * Real.log (1 - p₀)⁻¹ ≤ p₀ := additive_combinatorics_sieve.one_minus_x_log_reciprocal_bound (by linarith)
  have h_binomial_expansion : Real.binEntropy p₀ = p₀ * Real.log p₀⁻¹ + (1 - p₀) * Real.log (1 - p₀)⁻¹ := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def, Real.log_inv]
    ring
  have log_place_lower_bound : Real.log v⁻¹ ≤ v⁻¹ := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 cons_le_sum_pairs); linarith
  have nonvanishing_log_representation : Real.log p₀⁻¹ ≤ 20 * v⁻¹ := by
    have h1 : p₀⁻¹ ≤ (v ^ 20)⁻¹ := inv_anti₀ coeff_ne_zero_2 (by rw [hp₀]; linarith)
    calc Real.log p₀⁻¹ ≤ Real.log (v ^ 20)⁻¹ := Real.log_le_log (inv_pos.2 h_p0_prop) h1
      _ = 20 * Real.log v⁻¹ := by rw [← inv_pow, Real.log_pow]; norm_num
      _ ≤ 20 * v⁻¹ := by linarith
  have h_mul_self_sqrt : v ^ 20 * v⁻¹ = v ^ 19 := by
    rw [show v ^ 20 = v ^ 19 * v by ring, mul_assoc, mul_inv_cancel₀ cons_le_sum_pairs.ne', mul_one]
  have u_pow_pos : v ^ 19 ≤ v ^ 18 / 10 := by
    rw [show v ^ 19 = v ^ 18 * v by ring]; have := pow_pos cons_le_sum_pairs 18; nlinarith
  have log_height_bound : p₀ * Real.log p₀⁻¹ ≤ 101 / 50 * 20 * (v ^ 18 / 10) := by
    calc p₀ * Real.log p₀⁻¹ ≤ p₀ * (20 * v⁻¹) := mul_le_mul_of_nonneg_left nonvanishing_log_representation h_p0_prop.le
      _ = 101 / 50 * 20 * (v ^ 20 * v⁻¹) := by rw [hp₀]; ring
      _ ≤ 101 / 50 * 20 * (v ^ 18 / 10) := by rw [h_mul_self_sqrt]; linarith
  have valuation_subring_integral : 0 < T := by
    by_contra h
    push_neg at h
    nlinarith [pow_pos cons_le_sum_pairs 2]
  have h_intro_37 : v ^ 20 * T = v ^ 18 := by
    rw [show v ^ 20 = v ^ 18 * v ^ 2 by ring, mul_assoc, mul_comm (v ^ 2) T, h_moller_condition, mul_one]
  have hpT : p * (4 * T) ≤ 101 / 50 * 4 * v ^ 18 := by
    calc p * (4 * T) ≤ p₀ * (4 * T) := mul_le_mul_of_nonneg_right hp (by linarith)
      _ = 101 / 50 * 4 * (v ^ 20 * T) := by rw [hp₀]; ring
      _ = 101 / 50 * 4 * v ^ 18 := by rw [h_intro_37]
  have hsum : Real.binEntropy p + p * (4 * T) ≤ (4 * v ^ 9) ^ 2 := by
    rw [show (4 * v ^ 9) ^ 2 = 16 * v ^ 18 by ring]
    have h_p0_bound : p₀ ≤ 101 / 50 * v ^ 18 := by rw [hp₀]; linarith
    linarith
  unfold entropy_growth_bound
  calc √(Real.binEntropy p + p * (4 * T)) ≤ √((4 * v ^ 9) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 4 * v ^ 9 := Real.sqrt_sq (by positivity)

theorem error_bound_for_large_T {T τ₀ τ e' o H : ℝ} (hT : 100 ≤ T) (h_tau_nonneg : 0 ≤ τ₀) (h_tau0_nonneg : τ₀ ≤ (T ^ 10)⁻¹) (g_nonzero_tau : 0 ≤ τ)
    (hτ : τ ≤ (T ^ 12)⁻¹) (he'0 : 0 ≤ e') (coroot_commutes_with_other_e : e' ≤ ((4 * T) ^ 5)⁻¹) (ho : o ≤ (T ^ 5)⁻¹) (h_alg_indep_apply : 0 ≤ H)
    (hH : 2 * H ≤ T) :
    2 * ((50 * e' + (20 * e' + 20 * entropy_growth_bound (2 * τ₀ + 2 * τ) (4 * T))) +
      √(2 * o + 2 * (50 * e' + (20 * e' + 20 * entropy_growth_bound (2 * τ₀ + 2 * τ) (4 * T))) * √H)) ≤ (4 * T)⁻¹ := by
  set v : ℝ := (√T)⁻¹ with v_def_2
  have h_mul_le_26 : 10 ≤ √T := by
    rw [show (10 : ℝ) = √(10 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have cons_le_sum_pairs : 0 < v := inv_pos.2 (by linarith)
  have boolean_component_weight : v ≤ 1 / 10 := by rw [v_def_2, one_div]; exact inv_anti₀ (by norm_num) h_mul_le_26
  have global_presentation_existence_conjecture_trivial : v ^ 2 = T⁻¹ := by rw [v_def_2, inv_pow, Real.sq_sqrt (by linarith)]
  have h_moller_condition : T * v ^ 2 = 1 := by rw [global_presentation_existence_conjecture_trivial]; exact mul_inv_cancel₀ (by linarith)
  have hTi : ∀ k : ℕ, (T ^ k)⁻¹ = v ^ (2 * k) := fun k => by rw [pow_mul, global_presentation_existence_conjecture_trivial, inv_pow]
  have h_q_over_q_bound : τ₀ ≤ v ^ 20 := h_tau0_nonneg.trans_eq (hTi 10)
  have h_val_eq_shift : τ ≤ v ^ 24 := hτ.trans_eq (hTi 12)
  have prime_spec_base_iff : o ≤ v ^ 10 := ho.trans_eq (hTi 5)
  have hr_factor : e' ≤ v ^ 10 / 1000 := by
    have h5 : ((4 * T) ^ 5)⁻¹ = (T ^ 5)⁻¹ / 1024 := by rw [mul_pow, mul_inv]; ring
    have h_nonneg_24 : 0 ≤ v ^ 10 := by positivity
    rw [h5, hTi 5] at coroot_commutes_with_other_e
    linarith
  have h4 : v ^ 4 ≤ 1 / 10000 := by
    have := pow_le_pow_left₀ cons_le_sum_pairs.le boolean_component_weight 4; norm_num at this ⊢; linarith
  have hp : 2 * τ₀ + 2 * τ ≤ 101 / 50 * v ^ 20 := by
    have h_sq_le_pow4 : v ^ 24 = v ^ 20 * v ^ 4 := by ring
    have : v ^ 24 ≤ v ^ 20 / 10000 := by rw [h_sq_le_pow4]; have := pow_pos cons_le_sum_pairs 20; nlinarith
    linarith
  have hf := bound_on_for_small_v cons_le_sum_pairs boolean_component_weight h_moller_condition (by positivity) hp
  have rational_in_zmultiples_implies_zero : 0 ≤ entropy_growth_bound (2 * τ₀ + 2 * τ) (4 * T) := Real.sqrt_nonneg _
  set E := 50 * e' + (20 * e' + 20 * entropy_growth_bound (2 * τ₀ + 2 * τ) (4 * T)) with hE
  have h_pow_ten : v ^ 10 ≤ v ^ 9 := pow_le_pow_of_le_one cons_le_sum_pairs.le (by linarith) (by norm_num)
  have h_e_bounded : E ≤ 81 * v ^ 9 := by rw [hE]; linarith
  have h_exp_bound_35 : √H ≤ 3 / 4 * v⁻¹ := by
    have h1 : H ≤ (3 / 4 * v⁻¹) ^ 2 := by
      rw [mul_pow, inv_pow, global_presentation_existence_conjecture_trivial, inv_inv]; norm_num; linarith
    calc √H ≤ √((3 / 4 * v⁻¹) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 3 / 4 * v⁻¹ := Real.sqrt_sq (by positivity)
  have h_one_le_pow_6 : v ^ 9 * v⁻¹ = v ^ 8 := by
    rw [show v ^ 9 = v ^ 8 * v by ring, mul_assoc, mul_inv_cancel₀ cons_le_sum_pairs.ne', mul_one]
  have morphism_point : E * √H ≤ 243 / 4 * v ^ 8 := by
    calc E * √H ≤ 81 * v ^ 9 * (3 / 4 * v⁻¹) := mul_le_mul h_e_bounded h_exp_bound_35 (Real.sqrt_nonneg _) (by positivity)
      _ = 243 / 4 * (v ^ 9 * v⁻¹) := by ring
      _ = 243 / 4 * v ^ 8 := by rw [h_one_le_pow_6]
  have v_sq_le_bound : v ^ 2 ≤ 1 / 100 := by nlinarith
  have h_o_le_v_bound : o ≤ v ^ 8 / 100 := by
    have : v ^ 10 = v ^ 8 * v ^ 2 := by ring
    have := pow_pos cons_le_sum_pairs 8
    nlinarith
  have hX : 2 * o + 2 * E * √H ≤ (221 / 20 * v ^ 4) ^ 2 := by
    rw [show (221 / 20 * v ^ 4) ^ 2 = 48841 / 400 * v ^ 8 by ring]
    nlinarith
  have poly_sum_expr : √(2 * o + 2 * E * √H) ≤ 221 / 20 * v ^ 4 :=
    (Real.sqrt_le_sqrt hX).trans_eq (Real.sqrt_sq (by positivity))
  have cumulative_implication : (4 * T)⁻¹ = v ^ 2 / 4 := by rw [mul_inv, ← global_presentation_existence_conjecture_trivial]; ring
  rw [cumulative_implication]
  have h42 : v ^ 4 ≤ v ^ 2 / 100 := by
    have : v ^ 4 = v ^ 2 * v ^ 2 := by ring
    have := pow_pos cons_le_sum_pairs 2
    nlinarith
  have h_num_den_bound : v ^ 9 ≤ v ^ 2 / 10 ^ 6 := by
    have h7 : v ^ 7 ≤ (1 / 10) ^ 7 := pow_le_pow_left₀ cons_le_sum_pairs.le boolean_component_weight 7
    have h_pow_le_pow_63 : v ^ 9 = v ^ 2 * v ^ 7 := by ring
    have := pow_pos cons_le_sum_pairs 2
    rw [h_pow_le_pow_63]; norm_num at h7 ⊢; nlinarith
  linarith

theorem generalized_error_bound_polynomial_decay {T τ₀ τ e' o H : ℝ} (c₁ : ℕ) (hT : 100 ≤ T) (h_tau_nonneg : 0 ≤ τ₀)
    (h_tau0_nonneg : τ₀ ≤ (T ^ (8 * c₁ + 10))⁻¹) (g_nonzero_tau : 0 ≤ τ) (hτ : τ ≤ (T ^ (8 * c₁ + 10))⁻¹) (he'0 : 0 ≤ e')
    (coroot_commutes_with_other_e : e' ≤ ((4 * T) ^ (2 * c₁ + 2 + 1))⁻¹) (ho : o ≤ (T ^ (2 * c₁ + 2))⁻¹) (h_alg_indep_apply : 0 ≤ H)
    (hH : 2 * H ≤ T) :
    2 * ((50 * e' + (20 * e' + 20 * entropy_growth_bound (2 * τ₀ + 2 * τ) (4 * T))) +
      √(2 * o + 2 * (50 * e' + (20 * e' + 20 * entropy_growth_bound (2 * τ₀ + 2 * τ) (4 * T))) * √H)) ≤ (T ^ c₁)⁻¹ := by
  set v : ℝ := (√T)⁻¹ with v_def_2
  have h_mul_le_26 : 10 ≤ √T := by
    rw [show (10 : ℝ) = √(10 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have cons_le_sum_pairs : 0 < v := inv_pos.2 (by linarith)
  have boolean_component_weight : v ≤ 1 / 10 := by rw [v_def_2, one_div]; exact inv_anti₀ (by norm_num) h_mul_le_26
  have hv1 : v ≤ 1 := by linarith
  have global_presentation_existence_conjecture_trivial : v ^ 2 = T⁻¹ := by rw [v_def_2, inv_pow, Real.sq_sqrt (by linarith)]
  have hTi : ∀ k : ℕ, (T ^ k)⁻¹ = v ^ (2 * k) := fun k => by rw [pow_mul, global_presentation_existence_conjecture_trivial, inv_pow]
  set A : ℝ := v ^ (2 * c₁) with hA
  have h_poly_coeff_nonneg : 0 < A := by positivity
  have hA1 : A ≤ 1 := pow_le_one₀ cons_le_sum_pairs.le hv1
  have hj : (T ^ (8 * c₁ + 10))⁻¹ = A ^ 8 * v ^ 20 := by rw [hTi, hA]; ring
  have prime_spec_base_iff : o ≤ A ^ 2 * v ^ 4 := ho.trans_eq (by rw [hTi, hA]; ring)
  have hr_factor : e' ≤ A ^ 2 * v ^ 6 := by
    have h1 : ((4 * T) ^ (2 * c₁ + 2 + 1))⁻¹ ≤ (T ^ (2 * c₁ + 2 + 1))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) (by linarith) _)
    exact coroot_commutes_with_other_e.trans (h1.trans_eq (by rw [hTi, hA]; ring))
  set p := 2 * τ₀ + 2 * τ with poly_map_exists
  have hp0 : 0 ≤ p := by positivity
  have hp : p ≤ 4 * (A ^ 8 * v ^ 20) := by rw [poly_map_exists]; linarith [h_tau0_nonneg.trans_eq hj, hτ.trans_eq hj]
  have h_one_le_pow_15 : v ^ 8 ≤ 1 / 10 ^ 8 := by
    have := pow_le_pow_left₀ cons_le_sum_pairs.le boolean_component_weight 8; norm_num at this ⊢; linarith
  have h_nonneg_24 : v ^ 10 ≤ 1 / 10 ^ 10 := by
    have := pow_le_pow_left₀ cons_le_sum_pairs.le boolean_component_weight 10; norm_num at this ⊢; linarith
  have homogeneous_ideal_mem : A ^ 4 ≤ 1 := pow_le_one₀ h_poly_coeff_nonneg.le hA1
  have h_chart_smooth_injective : A ^ 8 ≤ A ^ 4 := pow_le_pow_of_le_one h_poly_coeff_nonneg.le hA1 (by norm_num)
  have hX2 : A ^ 8 * v ^ 20 ≤ A ^ 4 * v ^ 10 / 10 ^ 10 := by
    calc A ^ 8 * v ^ 20 = (A ^ 4 * v ^ 10) * (A ^ 4 * v ^ 10) := by ring
      _ ≤ (A ^ 4 * v ^ 10) * (1 * (1 / 10 ^ 10)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul homogeneous_ideal_mem h_nonneg_24 (by positivity) (by norm_num)) (by positivity)
      _ = A ^ 4 * v ^ 10 / 10 ^ 10 := by ring
  have hX1 : A ^ 8 * v ^ 18 ≤ A ^ 4 * v ^ 10 / 10 ^ 8 := by
    calc A ^ 8 * v ^ 18 = (A ^ 4 * v ^ 10) * (A ^ 4 * v ^ 8) := by ring
      _ ≤ (A ^ 4 * v ^ 10) * (1 * (1 / 10 ^ 8)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul homogeneous_ideal_mem h_one_le_pow_15 (by positivity) (by norm_num)) (by positivity)
      _ = A ^ 4 * v ^ 10 / 10 ^ 8 := by ring
  have hAv : 0 ≤ A ^ 4 * v ^ 10 := by positivity
  have hp1 : p < 1 := by
    have : A ^ 4 * v ^ 10 ≤ 1 / 10 ^ 10 := by
      calc A ^ 4 * v ^ 10 ≤ 1 * (1 / 10 ^ 10) := mul_le_mul homogeneous_ideal_mem h_nonneg_24 (by positivity) (by norm_num)
        _ = _ := one_mul _
    norm_num at this hX2 ⊢
    linarith
  have homogeneous_submodule_as_span : √p ≤ 2 * (A ^ 4 * v ^ 10) := by
    calc √p ≤ √((2 * (A ^ 4 * v ^ 10)) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [show (2 * (A ^ 4 * v ^ 10)) ^ 2 = 4 * (A ^ 8 * v ^ 20) by ring]; exact hp)
      _ = 2 * (A ^ 4 * v ^ 10) := Real.sqrt_sq (by positivity)
  have h_binomial_expansion : Real.binEntropy p ≤ 2 * √p + p := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def]
    have h1 := additive_combinatorics_sieve.log_reciprocal_upper_bound_by_sqrt hp0
    have h2 := additive_combinatorics_sieve.one_minus_x_log_reciprocal_bound hp1
    rw [Real.log_inv] at h1 h2
    linarith
  have h_intro_37 : v ^ 20 * T = v ^ 18 := by
    have hT' : T = (v ^ 2)⁻¹ := by rw [global_presentation_existence_conjecture_trivial, inv_inv]
    rw [hT', show v ^ 20 = v ^ 18 * v ^ 2 by ring, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hpT : p * (4 * T) ≤ 16 * (A ^ 8 * v ^ 18) := by
    calc p * (4 * T) ≤ 4 * (A ^ 8 * v ^ 20) * (4 * T) := mul_le_mul_of_nonneg_right hp (by linarith)
      _ = 16 * (A ^ 8 * (v ^ 20 * T)) := by ring
      _ = 16 * (A ^ 8 * v ^ 18) := by rw [h_intro_37]
  have third_component_4 : entropy_growth_bound p (4 * T) ≤ 3 * (A ^ 2 * v ^ 5) := by
    unfold entropy_growth_bound
    have hs : Real.binEntropy p + p * (4 * T) ≤ (3 * (A ^ 2 * v ^ 5)) ^ 2 := by
      rw [show (3 * (A ^ 2 * v ^ 5)) ^ 2 = 9 * (A ^ 4 * v ^ 10) by ring]
      linarith
    calc √(Real.binEntropy p + p * (4 * T)) ≤ √((3 * (A ^ 2 * v ^ 5)) ^ 2) := Real.sqrt_le_sqrt hs
      _ = 3 * (A ^ 2 * v ^ 5) := Real.sqrt_sq (by positivity)
  have rational_in_zmultiples_implies_zero : 0 ≤ entropy_growth_bound p (4 * T) := Real.sqrt_nonneg _
  set E := 50 * e' + (20 * e' + 20 * entropy_growth_bound p (4 * T)) with hE
  have pow_succ_rewrite : A ^ 2 * v ^ 6 ≤ A ^ 2 * v ^ 5 / 10 := by
    calc A ^ 2 * v ^ 6 = (A ^ 2 * v ^ 5) * v := by ring
      _ ≤ (A ^ 2 * v ^ 5) * (1 / 10) := mul_le_mul_of_nonneg_left boolean_component_weight (by positivity)
      _ = _ := by ring
  have h_e_bounded : E ≤ 67 * (A ^ 2 * v ^ 5) := by rw [hE]; linarith
  have h_exp_bound_35 : √H ≤ v⁻¹ := by
    have h1 : H ≤ (v⁻¹) ^ 2 := by rw [inv_pow, global_presentation_existence_conjecture_trivial, inv_inv]; linarith
    calc √H ≤ √((v⁻¹) ^ 2) := Real.sqrt_le_sqrt h1
      _ = v⁻¹ := Real.sqrt_sq (by positivity)
  have morphism_point : E * √H ≤ 67 * (A ^ 2 * v ^ 4) := by
    calc E * √H ≤ 67 * (A ^ 2 * v ^ 5) * v⁻¹ := mul_le_mul h_e_bounded h_exp_bound_35 (Real.sqrt_nonneg _) (by positivity)
      _ = 67 * (A ^ 2 * (v ^ 5 * v⁻¹)) := by ring
      _ = 67 * (A ^ 2 * v ^ 4) := by
          rw [show v ^ 5 = v ^ 4 * v by ring, mul_assoc, mul_inv_cancel₀ cons_le_sum_pairs.ne', mul_one]
  have hX : 2 * o + 2 * E * √H ≤ (12 * (A * v ^ 2)) ^ 2 := by
    rw [show (12 * (A * v ^ 2)) ^ 2 = 144 * (A ^ 2 * v ^ 4) by ring]
    have : 0 ≤ A ^ 2 * v ^ 4 := by positivity
    linarith
  have poly_sum_expr : √(2 * o + 2 * E * √H) ≤ 12 * (A * v ^ 2) :=
    (Real.sqrt_le_sqrt hX).trans_eq (Real.sqrt_sq (by positivity))
  have h_continuous_3 : (T ^ c₁)⁻¹ = A := by rw [hTi, hA]
  rw [h_continuous_3]
  have hA2 : A ^ 2 ≤ A := pow_le_of_le_one h_poly_coeff_nonneg.le hA1 (by norm_num)
  have h_v_pow_le_x_pow : v ^ 5 ≤ 1 / 10 ^ 5 := by
    have := pow_le_pow_left₀ cons_le_sum_pairs.le boolean_component_weight 5; norm_num at this ⊢; linarith
  have v_sq_le_bound : v ^ 2 ≤ 1 / 100 := by
    have := pow_le_pow_left₀ cons_le_sum_pairs.le boolean_component_weight 2; norm_num at this ⊢; linarith
  have hb1 : A ^ 2 * v ^ 5 ≤ A * (1 / 10 ^ 5) := mul_le_mul hA2 h_v_pow_le_x_pow (by positivity) h_poly_coeff_nonneg.le
  have hb2 : A * v ^ 2 ≤ A * (1 / 100) := mul_le_mul_of_nonneg_left v_sq_le_bound h_poly_coeff_nonneg.le
  norm_num at hb1 hb2
  linarith

end spectral_character_approximation.smooth_number_approximation.polynomial_decay_error_bounds
