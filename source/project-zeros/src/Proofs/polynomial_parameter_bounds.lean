module
public import Proofs.spectral_gap_equidistribution
public import Proofs.monotone_sieve_bounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.bounded_index_compression.combined_power_sqrt_bounds

open additive_combinatorics_sieve spectral_character_approximation.main_sieve_estimate

theorem polynomial_bound_by_half_hT2 {valuation_and_derivative_properties D C h W ρ E T Θ : ℝ} {K : ℕ} (h_weight_nonneg : 0 ≤ valuation_and_derivative_properties) (h_tendsto_3 : valuation_and_derivative_properties ≤ Θ) (hD0 : 0 ≤ D) (hD : D ≤ h * Θ)
    (valuation_compat_3 : 0 ≤ C) (hC : C ≤ Θ ^ K) (h_w_nonneg_2 : 0 ≤ W) (hW : W ≤ Θ ^ 2) (h_delta_bound_3 : 0 ≤ ρ) (hρ : ρ ≤ 2 * Θ)
    (h_e_eq_zero : 0 ≤ E) (hE : E ≤ Θ) (hΘ : 100 ≤ Θ) (hTK : Θ ^ (K + 20) ≤ T) (hh : T ^ 8 ≤ h)
    (nonvanishing_log_representation : Real.log (h * T ^ 2) ≤ 2 * Θ) :
    valuation_and_derivative_properties * D + C * h * W * ρ * (E + 1) + T ^ 6 * Real.log (h * T ^ 2) ≤ h * T ^ 2 / 10 ^ 9 := by
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have hP1 : (1 : ℝ) ≤ Θ ^ K := one_le_pow₀ h_defect_lower_bound
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ h_defect_lower_bound) hTK
  have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) ≤ h := le_trans (by positivity) hh
  set H := h * Θ ^ 4 * Θ ^ K with hH
  have a1 : valuation_and_derivative_properties * D ≤ H := by
    calc valuation_and_derivative_properties * D ≤ Θ * (h * Θ) := mul_le_mul h_tendsto_3 hD hD0 (by linarith)
      _ = h * Θ ^ 2 * 1 := by ring
      _ ≤ h * Θ ^ 4 * Θ ^ K := by
        apply mul_le_mul _ hP1 (by norm_num) (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_defect_lower_bound (by norm_num)) height_bound_with_discriminant_height_and_lattice_definitions
  have a2 : C * h * W * ρ * (E + 1) ≤ 4 * H := by
    have e1 : C * h * W ≤ Θ ^ K * h * Θ ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hC height_bound_with_discriminant_height_and_lattice_definitions) hW h_w_nonneg_2 (by positivity)
    have e2 : C * h * W * ρ ≤ Θ ^ K * h * Θ ^ 2 * (2 * Θ) := mul_le_mul e1 hρ h_delta_bound_3 (by positivity)
    have eval_rename_sum_inr_eq_aeval_map : C * h * W * ρ * (E + 1) ≤ Θ ^ K * h * Θ ^ 2 * (2 * Θ) * (2 * Θ) :=
      mul_le_mul e2 (by linarith) (by linarith) (by positivity)
    calc _ ≤ Θ ^ K * h * Θ ^ 2 * (2 * Θ) * (2 * Θ) := eval_rename_sum_inr_eq_aeval_map
      _ = 4 * H := by rw [hH]; ring
  have h_t_le_sq : Θ ^ K * Θ ^ 20 ≤ T := by rw [← pow_add]; exact hTK
  have pow_k_eq_16 : (10 : ℝ) ^ 32 ≤ Θ ^ 16 := by
    calc (10 : ℝ) ^ 32 = 100 ^ 16 := by norm_num
      _ ≤ Θ ^ 16 := pow_le_pow_left₀ (by norm_num) hΘ 16
  have hHT : 10 ^ 32 * H ≤ h * T ^ 2 := by
    have choice_2_aI1_n1_le_k0_2T : H * Θ ^ 16 ≤ h * T := by
      calc H * Θ ^ 16 = h * (Θ ^ K * Θ ^ 20) := by rw [hH]; ring
        _ ≤ h * T := mul_le_mul_of_nonneg_left h_t_le_sq height_bound_with_discriminant_height_and_lattice_definitions
    have choice_a_n1_bound : h * T ≤ h * T ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) height_bound_with_discriminant_height_and_lattice_definitions
    have h_alg_indep_apply : 0 ≤ H := by positivity
    nlinarith
  have valuation_power_ratio_2 : T ^ 6 * Real.log (h * T ^ 2) ≤ T ^ 6 * (2 * Θ) := mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity)
  have h_scaled_bound_le_threshold : 2 * Θ * 10 ^ 10 ≤ T ^ 4 := by
    have c1 : Θ ^ 20 ≤ T := le_trans (le_mul_of_one_le_left (by positivity) hP1) h_t_le_sq
    have c2 : 2 * Θ * 10 ^ 10 ≤ Θ ^ 20 := by
      have : (10 : ℝ) ^ 10 * 2 ≤ Θ ^ 19 := by
        calc (10 : ℝ) ^ 10 * 2 ≤ 100 ^ 19 := by norm_num
          _ ≤ Θ ^ 19 := pow_le_pow_left₀ (by norm_num) hΘ 19
      have e : Θ ^ 20 = Θ * Θ ^ 19 := by ring
      rw [e]; nlinarith
    have matrix_divisibility_implies_subspace_preservation : T ≤ T ^ 4 := le_self_pow₀ analytic_approx (by norm_num)
    linarith
  have t_plus_s1_ne : T ^ 6 * (2 * Θ) * 10 ^ 10 ≤ h * T ^ 2 := by
    calc T ^ 6 * (2 * Θ) * 10 ^ 10 = T ^ 6 * (2 * Θ * 10 ^ 10) := by ring
      _ ≤ T ^ 6 * T ^ 4 := mul_le_mul_of_nonneg_left h_scaled_bound_le_threshold (by positivity)
      _ = T ^ 8 * T ^ 2 := by ring
      _ ≤ h * T ^ 2 := mul_le_mul_of_nonneg_right hh (by positivity)
  have h_alg_indep_apply : 0 ≤ H := by positivity
  have hx : 0 ≤ h * T ^ 2 := by positivity
  nlinarith

theorem monotone_increase_bound {valuation_and_derivative_properties geometric_fiber_pullbacks D C h W ρ E T Θ : ℝ} (h_tendsto_3 : valuation_and_derivative_properties ≤ geometric_fiber_pullbacks) (hD0 : 0 ≤ D) (hC : 0 ≤ C) (hW : 1 ≤ W)
    (hρ : 1 ≤ ρ) (h_e_eq_zero : 0 ≤ E) (hΘ : 100 ≤ Θ) (exp_lower_bound : Θ ^ 2 ≤ T) (hh : T ^ 8 ≤ h)
    (nonvanishing_log_representation : Real.log (h * T ^ 2) ≤ 2 * Θ) :
    valuation_and_derivative_properties * D + C * h * W * ρ * (E + 1) + 3 * T ^ 6 * Real.log (h * T ^ 2) ≤
      geometric_fiber_pullbacks * D + (C + 1) * h * W * ρ * (E + 1) := by
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (by nlinarith) exp_lower_bound
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := le_trans (by positivity) hh
  have a1 : valuation_and_derivative_properties * D ≤ geometric_fiber_pullbacks * D := mul_le_mul_of_nonneg_right h_tendsto_3 hD0
  have a2 : h ≤ h * W * ρ * (E + 1) := by
    have : (1 : ℝ) ≤ W * ρ * (E + 1) := by
      have := mul_le_mul hW hρ (by norm_num) (by linarith)
      nlinarith
    nlinarith
  have a3 : 3 * T ^ 6 * Real.log (h * T ^ 2) ≤ h := by
    have choice_2_aI1_n1_le_k0_2T : 3 * T ^ 6 * Real.log (h * T ^ 2) ≤ 3 * T ^ 6 * (2 * Θ) :=
      mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity)
    have choice_a_n1_bound : 6 * Θ ≤ T ^ 2 := by nlinarith
    have card_le_two_pow_T : 3 * T ^ 6 * (2 * Θ) ≤ T ^ 8 := by
      calc 3 * T ^ 6 * (2 * Θ) = T ^ 6 * (6 * Θ) := by ring
        _ ≤ T ^ 6 * T ^ 2 := mul_le_mul_of_nonneg_left choice_a_n1_bound (by positivity)
        _ = T ^ 8 := by ring
    linarith
  nlinarith

theorem inverse_power_bound {T : ℝ} (hT : 1 ≤ T) (ht : 10 ≤ T ^ (1 / 1000 : ℝ)) : 10 * T⁻¹ ≤ T ^ (-(9 / 10 : ℝ)) := by
  have valuation_subring_integral : 0 < T := by linarith
  have h1 : T ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have e : T ^ (-(9 / 10 : ℝ)) = T ^ (1 / 10 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add valuation_subring_integral]; norm_num
  rw [e]
  exact mul_le_mul_of_nonneg_right (ht.trans h1) (inv_nonneg.mpr valuation_subring_integral.le)

theorem combined_term_bound {tiling_type o θ T : ℝ} (hθ : θ ≤ 1) (hT : 1 ≤ T) (ht : 10 ≤ T ^ (1 / 1000 : ℝ)) :
    tiling_type * o + T ^ (-(9 / 10 : ℝ)) + (2 * θ + 8) * T⁻¹ ≤ tiling_type * o + 2 * T ^ (-(9 / 10 : ℝ)) := by
  have h1 := inverse_power_bound hT ht
  have h0 : 0 ≤ T⁻¹ := inv_nonneg.mpr (by linarith)
  nlinarith

theorem power_20_lower_bound {U Θ h_lattice_le_t : ℝ} (hl : h_lattice_le_t ≤ Θ) (hΘ : 100 ≤ Θ) : U - Θ ^ 20 ≤ U - 3 * Θ ^ 2 - 20 * h_lattice_le_t := by
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h3 : Θ ^ 3 ≤ Θ ^ 20 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
  have h2 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
    have e : Θ ^ 3 = Θ * Θ ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right hΘ (by positivity)
  nlinarith


theorem sqrt_bound_with_coefficients {G M height_cardinality_instances δ a c e b : ℝ} (hM : 1 ≤ M) (h_min_spec : 0 ≤ G) (hG : G ≤ M * height_cardinality_instances ^ 2) (h_sc_reaches : 1 ≤ height_cardinality_instances)
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hc : 0 ≤ c) (he : 0 ≤ e) (hb : 0 ≤ b) (ht : a + c + e + b ≤ 10) :
    (Real.sqrt G + ((a + c) * Real.sqrt M + e + b)) ^ 2 - G + 20 * (δ + c) * M * height_cardinality_instances ≤
      M * (height_cardinality_instances * (12 * (a + c + e + b) + 20 * (δ + c))) := by
  have omega1_relation : 0 ≤ M := by linarith
  have b_mem_m : 1 ≤ Real.sqrt M := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hM
  have sqrt_sq_card : Real.sqrt M ^ 2 = M := Real.sq_sqrt omega1_relation
  have hsG : Real.sqrt G ≤ Real.sqrt M * height_cardinality_instances := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ height_cardinality_instances), ← Real.sqrt_mul omega1_relation]; exact Real.sqrt_le_sqrt hG
  have h_le_self_pow_5 : Real.sqrt G ^ 2 = G := Real.sq_sqrt h_min_spec
  have sqrt_nonneg_6 : 0 ≤ Real.sqrt G := Real.sqrt_nonneg G
  set s := a + c + e + b with hs
  have hs0 : 0 ≤ s := by positivity
  have hx0 : 0 ≤ (a + c) * Real.sqrt M + e + b := by positivity
  have hx : (a + c) * Real.sqrt M + e + b ≤ s * Real.sqrt M := by rw [hs]; nlinarith
  have e1 : (Real.sqrt G + ((a + c) * Real.sqrt M + e + b)) ^ 2 - G =
      2 * Real.sqrt G * ((a + c) * Real.sqrt M + e + b) + ((a + c) * Real.sqrt M + e + b) ^ 2 := by
    linear_combination h_le_self_pow_5
  have e2 : 2 * Real.sqrt G * ((a + c) * Real.sqrt M + e + b) ≤ 2 * M * height_cardinality_instances * s := by
    calc 2 * Real.sqrt G * ((a + c) * Real.sqrt M + e + b)
        ≤ 2 * (Real.sqrt M * height_cardinality_instances) * (s * Real.sqrt M) := by gcongr
      _ = 2 * Real.sqrt M ^ 2 * height_cardinality_instances * s := by ring
      _ = 2 * M * height_cardinality_instances * s := by rw [sqrt_sq_card]
  have eval_rename_sum_inr_eq_aeval_map : ((a + c) * Real.sqrt M + e + b) ^ 2 ≤ 10 * M * height_cardinality_instances * s := by
    calc ((a + c) * Real.sqrt M + e + b) ^ 2 ≤ (s * Real.sqrt M) ^ 2 := by gcongr
      _ = s * s * Real.sqrt M ^ 2 := by ring
      _ ≤ s * 10 * M := by rw [sqrt_sq_card]; gcongr
      _ ≤ 10 * M * height_cardinality_instances * s := by nlinarith [mul_nonneg (mul_nonneg omega1_relation hs0) (sub_nonneg.mpr h_sc_reaches)]
  rw [e1]
  nlinarith

theorem sqrt_three_tau_power_bound {M T S s0 : ℝ} (hT : 1 ≤ T) (omega1_relation : 0 ≤ M) (hM : M ≤ T) (hS0 : 0 ≤ S) (hS : S ≤ T)
    (hs0 : 0 ≤ s0) (h1 : 4 * T ^ (-(3 / 4 : ℝ)) ≤ s0 ^ 2) : sqrt_three_tau_power_plus_tau_h (M * (T ^ 4)⁻¹) S ≤ s0 := by
  have valuation_subring_integral : 0 < T := by linarith
  have hTi : T⁻¹ ≤ T ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hx0 : 0 ≤ M * (T ^ 4)⁻¹ := by positivity
  have hx1 : M * (T ^ 4)⁻¹ ≤ T⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc M ≤ T := hM
      _ ≤ T⁻¹ * T ^ 4 := by
        rw [show T⁻¹ * T ^ 4 = T ^ 3 by field_simp]; exact le_self_pow₀ hT (by norm_num)
  have hx2 : M * (T ^ 4)⁻¹ * S ≤ T⁻¹ := by
    have : M * (T ^ 4)⁻¹ * S ≤ T * (T ^ 4)⁻¹ * T := by gcongr
    calc M * (T ^ 4)⁻¹ * S ≤ T * (T ^ 4)⁻¹ * T := this
      _ = (T ^ 2)⁻¹ := by field_simp
      _ ≤ T⁻¹ := inv_anti₀ valuation_subring_integral (le_self_pow₀ hT (by norm_num))
  have hx3 : (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ T ^ (-(3 / 4 : ℝ)) := by
    calc (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ T⁻¹ ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow hx0 hx1 (by norm_num)
      _ = T ^ (-(3 / 4 : ℝ)) := by rw [Real.inv_rpow valuation_subring_integral.le, Real.rpow_neg valuation_subring_integral.le]
  unfold sqrt_three_tau_power_plus_tau_h
  rw [show s0 = Real.sqrt (s0 ^ 2) from (Real.sqrt_sq hs0).symm]
  apply Real.sqrt_le_sqrt
  linarith

theorem thirty_over_T_bound {sc : sieve_parameter_context} {η P : ℝ} (hT : 1 ≤ sc.T) (h_cc_nonzero : 0 < η) (eta_le_one : η ≤ 1) (hP : 160000 ≤ P)
    (hP' : P * zmod_equidistribution_main.sieve_decay_power sc 9 ≤ η) :
    zmod_equidistribution_main.sieve_decay_power sc 4 ≤ Real.sqrt η / 200 ∧ zmod_equidistribution_main.sieve_decay_level3 sc ≤ Real.sqrt η / 200 ∧ sc.T⁻¹ ≤ Real.sqrt η / 200 ∧
      4 * sc.T ^ (-(3 / 4 : ℝ)) ≤ (Real.sqrt η / 200) ^ 2 := by
  have valuation_subring_integral : 0 < sc.T := by linarith
  have he0 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := by unfold zmod_equidistribution_main.sieve_decay_power; positivity
  have exp_neg9_bound : zmod_equidistribution_main.sieve_decay_power sc 9 ≤ η / 160000 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have hsq : Real.sqrt η ^ 2 = η := Real.sq_sqrt h_cc_nonzero.le
  have h_theta_bound_12 : η ≤ Real.sqrt η := by
    have h1 : Real.sqrt η ≤ 1 := by rw [Real.sqrt_le_one]; exact eta_le_one
    have h0 := Real.sqrt_nonneg η
    nlinarith
  have im_lower_bound_relaxation : sc.T ^ (-(3 / 4 : ℝ)) ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := by
    unfold zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hTi : sc.T⁻¹ ≤ sc.T ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have h4 : zmod_equidistribution_main.sieve_decay_power sc 4 ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := truncated_sequence_sieve_bounds.sieve_auxiliary_monotone_in_k hT (by norm_num)
  have h3 : zmod_equidistribution_main.sieve_decay_level3 sc ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := truncated_sequence_sieve_bounds.sieve_auxiliary_monotone_in_k hT (by norm_num)
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  rw [div_pow, hsq]
  linarith

theorem linear_combination_bound_combined_power_sqrt_bounds {height_cardinality_instances n δ δ₁ η x₁ x₂ x₃ x₄ : ℝ} (abs_norm_ne_zero : 0 ≤ height_cardinality_instances) (h_sc_reaches : height_cardinality_instances ≤ n) (hδ : 0 ≤ δ) (hδ₁ : 0 ≤ δ₁)
    (hη : 0 ≤ η) (h₁ : x₁ ≤ Real.sqrt η / 200) (h₂ : x₂ ≤ Real.sqrt η / 200) (h₃ : x₃ ≤ Real.sqrt η / 200)
    (h₄ : x₄ ≤ Real.sqrt η / 200) :
    height_cardinality_instances * (12 * ((8 * δ₁ + Real.sqrt η + 4 * x₁) + x₂ + x₃ + 2 * x₄) + 20 * ((δ + Real.sqrt η + 3 * x₁) + x₂)) ≤
      400 * n * (δ + δ₁ + Real.sqrt η) := by
  have hs := Real.sqrt_nonneg η
  have opaque_X_property_from_group_data : 12 * ((8 * δ₁ + Real.sqrt η + 4 * x₁) + x₂ + x₃ + 2 * x₄) + 20 * ((δ + Real.sqrt η + 3 * x₁) + x₂) ≤
      100 * (δ + δ₁ + Real.sqrt η) := by linarith
  have h_analytic_closure : 0 ≤ 100 * (δ + δ₁ + Real.sqrt η) := by positivity
  calc _ ≤ height_cardinality_instances * (100 * (δ + δ₁ + Real.sqrt η)) := mul_le_mul_of_nonneg_left opaque_X_property_from_group_data abs_norm_ne_zero
    _ ≤ n * (100 * (δ + δ₁ + Real.sqrt η)) := mul_le_mul_of_nonneg_right h_sc_reaches h_analytic_closure
    _ ≤ 400 * n * (δ + δ₁ + Real.sqrt η) := by nlinarith

end spectral_character_approximation.main_sieve_estimate.bounded_index_compression.combined_power_sqrt_bounds

end
