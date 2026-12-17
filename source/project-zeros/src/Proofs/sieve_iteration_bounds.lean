module
public import Proofs.sieve_parameter_constraints
public import Proofs.admissible_function_sieve

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.subexponential_matrix.construction_threshold_bounds
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.sieve_bootstrap_existence spectral_character_approximation.subexponential_matrix

theorem exp_times_eta_le_two {η : ℝ} (hη : 0 < η) (h_theta_bound_12 : η ≤ 100⁻¹) : Real.exp (log_threshold_exponent η * η) ≤ 1.9 := by
  have h1 : (log_threshold_exponent η : ℝ) * η ≤ Real.log 1.8 + η := by
    unfold log_threshold_exponent
    have h3 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (Real.log 1.8 / η)) hη
    have h2 : Real.log 1.8 / η * η = Real.log 1.8 := div_mul_cancel₀ _ hη.ne'
    nlinarith
  have h3 : Real.exp (log_threshold_exponent η * η) ≤ 1.8 * Real.exp η := by
    calc Real.exp (log_threshold_exponent η * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr h1
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
  have he : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
  have hA := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-η)) (Real.exp_pos η).le
  have hB := mul_le_mul_of_nonneg_left h_theta_bound_12 (Real.exp_pos η).le
  norm_num at hA hB h3 ⊢
  nlinarith

theorem power_divisibility_condition {ω : prime_weight_structure} {h T : ℝ} (norm_le_one_2 : 1 ≤ h) (h_t_sq_ge_9 : 10 ^ 9 ≤ T) (sc_threshold_lower : T ^ 15 ≤ h)
    (hΛ : (h * T) ^ 420 ≤ ω.Λ) : matrix_word_data.parameter_constraints_predicate_height_bounds ((h * T) ^ 3) (T ^ 2) (T ^ 2)⁻¹ := by
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have h_mem_t : T ≤ h * T := le_mul_of_one_le_left valuation_subring_integral.le norm_le_one_2
  have one_le_ht : (1 : ℝ) ≤ h * T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
  have h_sixteen_le_t : T ^ 16 ≤ h * T := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right sc_threshold_lower valuation_subring_integral.le
  have h_pow_le_31 : h * T ≤ (h * T) ^ 3 := le_self_pow₀ one_le_ht (by norm_num)
  have iterated_tower_bounds_2 : T ≤ T ^ 2 := le_self_pow₀ analytic_approx (by norm_num)
  have h_t2_le_t16 : T ^ 2 ≤ T ^ 16 := pow_le_pow_right₀ analytic_approx (by norm_num)
  exact
    { s_lower_bound_2 := by linarith
      h_height_lower_bound_2 := by  linarith
      s_one_le_s := by  linarith
      s1_pow_eight_le_s := by
        calc (T ^    2) ^ 8 = T ^ 16 := by ring
          _ ≤ _ :=   by linarith
      delta_lower_bound := by rw [one_div]
      delta_le_one_3 := inv_le_one_of_one_le₀ (by linarith)
      leaf_x := ⟨ω, by
        calc ((h *   T) ^ 3) ^ 140 = (h * T) ^ 420 := by ring
          _ ≤ _ :=   hΛ⟩ }

theorem product_bound_le_one {Θ k ϖ : ℝ} {supported_by_K_only c : ℕ} (hΘ : 2 ≤ Θ) (transition_matrix_existence : 0 ≤ k)
    (hk : k ≤ 2 * ((Θ ^ 4) ^ supported_by_K_only * Θ ^ 20)) (h_varpi_ne_zero : 0 ≤ ϖ) (hϖ : ϖ ≤ Θ ^ (-((c : ℝ) / 10)))
    (hc : (8 * supported_by_K_only + 21) * 10 ≤ c) : k * (Θ ^ 4) ^ supported_by_K_only * ϖ ≤ 1 := by
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith
  have hA : k * (Θ ^ 4) ^ supported_by_K_only ≤ Θ ^ (8 * supported_by_K_only + 21) := by
    calc k * (Θ ^ 4) ^ supported_by_K_only ≤ 2 * ((Θ ^ 4) ^ supported_by_K_only * Θ ^ 20) * (Θ ^ 4) ^ supported_by_K_only := by gcongr
      _ = 2 * Θ ^ (8 * supported_by_K_only + 20) := by rw [← pow_mul]; ring
      _ ≤ Θ * Θ ^ (8 * supported_by_K_only + 20) := by gcongr
      _ = Θ ^ (8 * supported_by_K_only + 21) := by ring
  have hB : Θ ^ (8 * supported_by_K_only + 21) * Θ ^ (-((c : ℝ) / 10)) ≤ 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add h_cast_nonneg_4]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    have : ((8 * supported_by_K_only + 21 : ℕ) : ℝ) * 10 ≤ c := by exact_mod_cast hc
    push_cast at this ⊢
    linarith
  calc k * (Θ ^ 4) ^ supported_by_K_only * ϖ ≤ Θ ^ (8 * supported_by_K_only + 21) * Θ ^ (-((c : ℝ) / 10)) :=
        mul_le_mul hA hϖ h_varpi_ne_zero (by positivity)
    _ ≤ 1 := hB

theorem log_bound_by_power_sieve_complexity_parameter_bounds {Θ k : ℝ} {K : ℕ} (hΘ : 2 ≤ Θ) (hk : 0 < k) (h_log_le_sub_one_2 : 2 * k ≤ Θ ^ K)
    (hK : (K : ℝ) ≤ 3 * Θ) : Real.log (2 * k) ≤ Θ ^ 4 := by
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith
  have h_log_le_theta_3 : Real.log Θ ≤ Θ := by have := Real.log_le_sub_one_of_pos h_cast_nonneg_4; linarith
  have h_log_theta_nonneg : 0 ≤ Real.log Θ := Real.log_nonneg (by linarith)
  have mf_height_exponent_bound : (3 : ℝ) ≤ Θ ^ 2 := by nlinarith
  calc Real.log (2 * k) ≤ Real.log (Θ ^ K) := Real.log_le_log (by linarith) h_log_le_sub_one_2
    _ = (K : ℝ) * Real.log Θ := Real.log_pow _ _
    _ ≤ (3 * Θ) * Θ := mul_le_mul hK h_log_le_theta_3 h_log_theta_nonneg (by positivity)
    _ ≤ Θ ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left mf_height_exponent_bound (sq_nonneg Θ)]

theorem sieve_condition_transfer {supported_by_K_only c : ℕ} {Θ : ℝ} {sc : sieve_parameter_context} {h η : ℝ} {M : ℕ} (h_defect_lower_bound : 1 ≤ Θ) (hc : 4 * supported_by_K_only ≤ c)
    (hE : filter_condition_structure c Θ sc h η M) : filter_condition_structure supported_by_K_only (Θ ^ 4) sc h η M := by
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith
  have theta_pow_four_pos : Θ ≤ Θ ^ 4 := le_self_pow₀ h_defect_lower_bound (by norm_num)
  have modular_form_fourier_parity := spectral_character_approximation.canonical_submodule_pair.filter_condition_structure.mono (show supported_by_K_only ≤ c by omega) hE
  have weight_decomposition_proximity := spectral_character_approximation.canonical_submodule_pair.filter_condition_structure.mono hc hE
  exact { modular_form_fourier_parity with
    theta_power_bound_5 := by rw [← pow_mul]; exact weight_decomposition_proximity.theta_power_bound_5
    eta_bound_7 := by
      have h := weight_decomposition_proximity.eta_bound_7
      have hh : (Θ ^ 4) ^ (-(supported_by_K_only : ℝ)) = Θ ^ (-((4 * supported_by_K_only : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast Θ 4, ← Real.rpow_mul h_cast_nonneg_4.le]; congr 1; push_cast; ring
      rw [hh]; exact h
    base_log_T_leq_log_hT := modular_form_fourier_parity.base_log_T_leq_log_hT.trans theta_pow_four_pos
    log_y_bound_3 := modular_form_fourier_parity.log_y_bound_3.trans theta_pow_four_pos
    h_log_bound_137 := modular_form_fourier_parity.h_log_bound_137.trans theta_pow_four_pos }

theorem sieve_iteration_step_sieve_complexity_parameter_bounds (supported_by_K_only nat_matrix_to_real cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * supported_by_K_only + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (supported_by_K_only + nat_matrix_to_real + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : base_parameter_constraints (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (F : parameter_constraints_sieve_complexity_parameter_bounds supported_by_K_only c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    main_hypothesis_bundle_gap_condition_sieve_construction supported_by_K_only (Θ ^ 4) w sc h η m f (small_power_threshold Θ) (fin_succ_embedding (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ)) (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) (capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ))
    (sqrt_log_ratio (capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ))) (linear_scale_factor h Θ) (ratio_scale_factor supported_by_K_only h Θ) lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3)
    (sc.T ^ 2) (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) (o + sc.T⁻¹ / 4)
    (Θ ^ (-c₁) / 4) := by
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := by have := F.hundred_le_Theta; norm_num at this; linarith
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have norm_le_one_2 : (1 : ℝ) ≤ h := by simpa using F.T_pow 0 (Nat.zero_le _)
  have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) < h := by linarith
  have h_scaled_bound_le_threshold : Θ ≤ sc.T := by simpa using F.theta_power_le_threshold 1 (by omega)
  have theta_pow_four_pos : Θ ≤ Θ ^ 4 := le_self_pow₀ h_defect_lower_bound (by norm_num)
  have theta_cubed_bound : (4 : ℝ) ≤ Θ ^ 3 := le_trans (by linarith) (le_self_pow₀ h_defect_lower_bound (by norm_num))
  have four_theta_le_t : 4 * Θ ≤ Θ ^ 4 := by nlinarith only [theta_cubed_bound, h_cast_nonneg_4]
  have h_theta_ge_ten : (8 : ℝ) ≤ Θ ^ 10 := le_trans (by linarith) (le_self_pow₀ h_defect_lower_bound (by norm_num))
  have hcR : (10 ^ 6 : ℝ) ≤ c := by exact_mod_cast (by omega : 10 ^ 6 ≤ c)
  have h_log_nonneg_30 : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have log_ge_one : 1 ≤ Real.log sc.T := by
    have h1 := Real.exp_one_lt_d9
    norm_num at h1
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 1) (by linarith)
  have h_bound_78 : (c : ℝ) ≤ 3 * Θ := by
    linarith only [F.log_bound_4, mul_le_mul_of_nonneg_left log_ge_one (Nat.cast_nonneg (α := ℝ) c)]
  have linear_le_tower : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have h_log_two_nonneg_3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_z_support : (Θ + 2) * Real.log 2 + 1 ≤ 4 * Θ := by
    linarith only [mul_le_mul_of_nonneg_left linear_le_tower.le (by linarith : (0 : ℝ) ≤ Θ + 2), h_theta_ge_100]
  have hM2 : (2 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := F.m_lower_bound_3
  have root_le_t : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num : (1 / 1000 : ℝ) ≤ 1)
  have h_le_submodule : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T := by
    have h1 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) * (4 * Θ) :=
      le_mul_of_one_le_right (by linarith) (by linarith)
    linarith only [h1, F.size_le_t_pow, root_le_t]
  have k_at_least_three : (3 : ℝ) ≤ (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Θ ^ 4) ^ supported_by_K_only := one_le_pow₀ (one_le_pow₀ h_defect_lower_bound)
    have h2 : Θ ≤ Θ ^ 20 := le_self_pow₀ h_defect_lower_bound (by norm_num)
    have h3 := mul_le_mul h1 h2 h_cast_nonneg_4.le (by positivity)
    linarith only [h3, F.cur_k_pow_60_le_T, h_theta_ge_100]
  have h_cubic_bound_12 : (Θ ^ 4) ^ supported_by_K_only * Θ ^ 20 = Θ ^ (4 * supported_by_K_only + 20) := by rw [← pow_mul, ← pow_add]
  have transfer_prop_a : (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ : ℝ) ≤ 2 * Θ ^ (4 * supported_by_K_only + 20) := h_cubic_bound_12 ▸ F.tail_span_le_full_span
  have h_log_le_sub_one_2 : 2 * (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ : ℝ) ≤ Θ ^ (4 * supported_by_K_only + 21) := by
    calc 2 * (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ : ℝ) ≤ 4 * Θ ^ (4 * supported_by_K_only + 20) := by linarith
      _ ≤ Θ * Θ ^ (4 * supported_by_K_only + 20) := by gcongr; linarith
      _ = Θ ^ (4 * supported_by_K_only + 21) := by ring
  have h_length_bound_2 : (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hK : Θ ^ (4 * supported_by_K_only + 21) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      calc Θ ^ (4 * supported_by_K_only + 21) = Θ ^ (((1000 * (4 * supported_by_K_only + 21) : ℕ) : ℝ) * (1 / 1000 : ℝ)) := by
            rw [← Real.rpow_natCast]; congr 1; push_cast; ring
        _ = (Θ ^ (1000 * (4 * supported_by_K_only + 21))) ^ (1 / 1000 : ℝ) := by
            rw [Real.rpow_mul h_cast_nonneg_4.le, Real.rpow_natCast]
        _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) (F.theta_power_le_threshold _ (by omega)) (by norm_num)
    linarith
  have h_upper_tail : sc.T ^ supported_by_K_only ≤ (ratio_scale_factor supported_by_K_only h Θ : ℝ) := by
    calc sc.T ^ supported_by_K_only = sc.T ^ (supported_by_K_only + 1) / sc.T := by rw [pow_succ]; field_simp
      _ ≤ h / Θ ^ (4 * supported_by_K_only + 10) :=
          div_le_div₀ height_bound_with_discriminant_height_and_lattice_definitions.le (F.T_pow _ (by omega))      (by positivity) (F.theta_power_le_threshold _ (by omega))
      _ ≤ _ := F.t_lower_bound
  have hθ : (small_power_threshold Θ : ℝ) = (Θ ^ 10)⁻¹ := by
    rw [small_power_threshold, Real.coe_toNNReal _ (by positivity), Real.rpow_neg h_cast_nonneg_4.le,
      show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have conjecture_main_2 : (4 : ℝ) ≤ capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) := by
    have h1 : Θ ^ (1 : ℝ) ≤ Θ ^ ((c : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound (by linarith)
    rw [Real.rpow_one] at h1
    linarith [F.U36_one_plus_U_bound]
  have h_theta_bound_12 : η ≤ 100⁻¹ := by
    have h1 : Θ ^ (-(c : ℝ)) ≤ Θ ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound (by linarith)
    rw [Real.rpow_neg_one] at h1
    exact F.eta_bound_7.trans (h1.trans (inv_anti₀ (by norm_num) h_theta_ge_100))
  have b_mem_m : Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    have hsq : ∀ x : ℝ, 1 ≤ x → Real.sqrt x ≤ x := fun x hx =>
      (Real.sqrt_le_sqrt (by nlinarith only [hx] : x ≤ x ^ 2)).trans_eq (Real.sqrt_sq (by linarith))
    exact hsq _ (by linarith)
  have iterated_tower_bounds_2 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ analytic_approx (by norm_num)
  have quadratic_fourier_bound : Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T ^ 2 := by
    calc Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)
        ≤ Θ ^ 3 * (Fintype.card (Λ × Fin (m + 1)) : ℝ) := mul_le_mul_of_nonneg_left b_mem_m (by positivity)
      _ ≤ sc.T * sc.T := mul_le_mul (F.theta_power_le_threshold 3 (by omega)) h_le_submodule (by positivity) (by positivity)
      _ = sc.T ^ 2 := by ring
  have coeff_bound_4 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (mul_le_mul_of_nonneg_left h_z_support (by positivity)).trans F.size_le_t_pow
  have hf_component := H.log_bound_29 0 (Nat.zero_le _)
  rw [Real.log_pow] at hf_component
  have hcc : (supported_by_K_only : ℝ) + 1 ≤ c := by exact_mod_cast (by omega : supported_by_K_only + 1 ≤ c)
  have hl : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  exact {
    ne := inferInstance
    env := by rw [Fintype.card_prod, Fintype.card_fin]; exact sieve_condition_transfer h_defect_lower_bound (by omega) H.env
    t_lower_bound := h_upper_tail
    theorem_sieve_with_prime_q0 := H.theorem_sieve_with_prime_q0
    shift_join := H.shift_join
    f_eval_valuation_le_one := H.f_eval_valuation_le_one
    ratio := exp_times_eta_le_two F.h_eta_pos_4 h_theta_bound_12
    h_theta_bound_11 := by
      have h_nonvanishing_8 : h ≠ 0 := height_bound_with_discriminant_height_and_lattice_definitions.ne'
      have theta_ne_zero : Θ ≠ 0 := h_cast_nonneg_4.ne'
      rw [hθ, linear_scale_factor]; exact le_of_eq (by field_simp)
    theta_norm_bound_smooth_fiber_analysis := by
      have z_sub_x_ne_zero : (small_power_threshold Θ : ℝ) ≤ 1 / 8 := by rw [hθ, one_div]; exact inv_anti₀ (by norm_num) h_theta_ge_ten
      exact_mod_cast z_sub_x_ne_zero
    cur_k_pow_60_le_T := by exact_mod_cast k_at_least_three
    tail_span_le_full_span := h_length_bound_2
    inj := by
      intro a b hab
      apply Fin.ext
      simp only [fin_succ_embedding, add_left_inj] at hab
      exact_mod_cast hab
    nodes := by
      intro v
      refine ⟨?_, ?_⟩
      · simp only [fin_succ_embedding]; omega
      · simp only [fin_succ_embedding]; push_cast
        exact_mod_cast (by have := v.isLt; omega : (v : ℕ) + 1 ≤ ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ)
    log_hn_bound_2 := by
      have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ)
      have h2 := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 100)
      linarith
    good_regime_t_positive := NNReal.coe_pos.mp (lt_of_lt_of_le (by positivity) h_upper_tail)
    log_sum_expansion := by rw [F.t_eq]; field_simp
    group_order_times_T_power_bound := by rw [linear_scale_factor]; nlinarith only [h_theta_ge_ten, height_bound_with_discriminant_height_and_lattice_definitions]
    neighborhood_ordering_transitivity := by
      have h2 : (2 : ℝ) ≤ Θ ^ (4 * supported_by_K_only + 10) := le_trans (by linarith) (le_self_pow₀ h_defect_lower_bound (by omega))
      calc (ratio_scale_factor supported_by_K_only h Θ : ℝ) ≤ 2 * h / Θ ^ (4 * supported_by_K_only + 10) := F.neighborhood_ordering_transitivity
        _ ≤ h := by rw [div_le_iff₀ (by positivity)]; nlinarith only [h2, height_bound_with_discriminant_height_and_lattice_definitions]
    U36_one_plus_U_bound := conjecture_main_2
    j_filtration_decreasing := F.j_filtration_decreasing
    quadratic_form_eq := by
      rw [sqrt_log_ratio, Real.sq_sqrt]
      exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) (by linarith)
    weight_nonneg_x := F.weight_nonneg_x
    gap_bound_2 := product_bound_le_one (by linarith) (Nat.cast_nonneg _) F.tail_span_le_full_span F.weight_nonneg_x F.sqrt_log_ratio_bound (by omega)
    m_le_n := H.m_leq_D_n
    zc_nonneg := H.zc_nonneg
    n_lq_plus_cw_le_3nY := H.n_lq_plus_cw_le_3nY
    floor := by linarith only [hf_component, hl, mul_le_mul_of_nonneg_right hcc h_log_nonneg_30]
    h_log_bound_161 := by
      have h2 : (supported_by_K_only : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
        mul_le_mul_of_nonneg_right (by linarith) h_log_nonneg_30
      linarith only [H.floor, h2]
    ceil := by linarith
    h_z_lower_bound := by
      have : 0 ≤ (Θ + 2) * Real.log 2 := mul_nonneg (by linarith) h_log_two_nonneg_3.le
      linarith
    kappa_z_bound := coeff_bound_4
    m_leq_D_n := by
      have h_abs_m_eq : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith only [F.polynomial_inequality_bound_bounded_growth_height_transcendence, h_abs_m_eq, theta_pow_four_pos]
    h_z_le_theta := by linarith
    h_log_bound_148 := log_bound_by_power_sieve_complexity_parameter_bounds (by linarith) (by linarith) h_log_le_sub_one_2
      (le_trans (by exact_mod_cast (by omega : 4 * supported_by_K_only + 21 ≤ c)) h_bound_78)
    rat := power_divisibility_condition norm_le_one_2 (by have := F.hundred_le_Theta; linarith) (F.T_pow 15 (by omega))
      ((pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx) (by omega)).trans H.env.scale_bound)
    h_lower_bound_35 := inv_anti₀ valuation_subring_integral iterated_tower_bounds_2
    h_sieve_bound_12 := by linarith only [quadratic_fourier_bound, sq_nonneg sc.T]
    h_gap_condition_2 := by
      have implication_chain_2 : sc.T ^ 5 ≤ sc.G ^ 5 := pow_le_pow_left₀ valuation_subring_integral.le sc.t_upper_bound 5
      have linear_bound_sq : sc.T ^ 2 ≤ sc.T ^ 5 := pow_le_pow_right₀ analytic_approx (by norm_num)
      linarith only [implication_chain_2, linear_bound_sq, quadratic_fourier_bound, iterated_tower_bounds_2, h_sc_lower_bound]
    gap_bound := by
      have hs : 0 < Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := Real.sqrt_pos.mpr (by linarith)
      rw [mul_div_right_comm, mul_div_assoc, div_self hs.ne', mul_one]
      have h3 := mul_le_mul_of_nonneg_right h_defect_lower_bound (by positivity : (0 : ℝ) ≤ Θ ^ 3)
      linarith only [h3, theta_cubed_bound]
    card_times_z_le_s1 := by linarith only [coeff_bound_4, root_le_t, iterated_tower_bounds_2]
    log_bound_38 := by
      rw [Real.log_pow]; push_cast
      linarith only [H.env.base_log_T_leq_log_hT, four_theta_le_t, h_cast_nonneg_4]
    h_gap_bound := by
      have t_inv_span_singleton : sc.T⁻¹ ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      have : 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := by positivity
      linarith only [t_inv_span_singleton, H.bound_20beta_times_pow, this]
    gap_le_one := by
      have : Θ ^ (-c₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h_defect_lower_bound
        (by have : (0 : ℝ) ≤ supported_by_K_only := Nat.cast_nonneg _; linarith)
      linarith
    lo_le := by linarith [H.lo_le]
    upper_monotone_in_level := H.upper_monotone_in_level }

theorem sieve_iteration_secondary (supported_by_K_only nat_matrix_to_real cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * supported_by_K_only + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (supported_by_K_only + nat_matrix_to_real + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : base_parameter_constraints (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (F : parameter_constraints_sieve_complexity_parameter_bounds supported_by_K_only c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    simplified_hypothesis_bundle nat_matrix_to_real w sc h η m f lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3) (sc.T ^ 2)
    (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) := by
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := by have := F.hundred_le_Theta; norm_num at this; linarith
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have norm_le_one_2 : (1 : ℝ) ≤ h := by simpa using F.T_pow 0 (Nat.zero_le _)
  have linear_le_tower : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have h_log_two_nonneg_3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_z_support : (Θ + 2) * Real.log 2 + 1 ≤ 4 * Θ := by
    linarith only [mul_le_mul_of_nonneg_left linear_le_tower.le (by linarith : (0 : ℝ) ≤ Θ + 2), h_theta_ge_100]
  have hM2 : (2 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := F.m_lower_bound_3
  have root_le_t : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num : (1 / 1000 : ℝ) ≤ 1)
  have h_le_submodule : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T := by
    have h1 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) * (4 * Θ) :=
      le_mul_of_one_le_right (by linarith) (by linarith)
    linarith only [h1, F.size_le_t_pow, root_le_t]
  have b_mem_m : Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    have hsq : ∀ x : ℝ, 1 ≤ x → Real.sqrt x ≤ x := fun x hx =>
      (Real.sqrt_le_sqrt (by nlinarith only [hx] : x ≤ x ^ 2)).trans_eq (Real.sqrt_sq (by linarith))
    exact hsq _ (by linarith)
  have iterated_tower_bounds_2 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ analytic_approx (by norm_num)
  have quadratic_fourier_bound : Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T ^ 2 := by
    calc Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)
        ≤ Θ ^ 3 * (Fintype.card (Λ × Fin (m + 1)) : ℝ) := mul_le_mul_of_nonneg_left b_mem_m (by positivity)
      _ ≤ sc.T * sc.T := mul_le_mul (F.theta_power_le_threshold 3 (by omega)) h_le_submodule (by positivity) (by positivity)
      _ = sc.T ^ 2 := by ring
  have coeff_bound_4 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (mul_le_mul_of_nonneg_left h_z_support (by positivity)).trans F.size_le_t_pow
  have hf_component := H.log_bound_29 0 (Nat.zero_le _)
  rw [Real.log_pow] at hf_component
  exact {
    h_eta_pos_4 := F.h_eta_pos_4
    lo_nonneg := H.zc_nonneg.trans H.n_lq_plus_cw_le_3nY
    n_lq_plus_cw_le_3nY := H.n_lq_plus_cw_le_3nY
    main_hypothesis_implies_conclusion_main_hypothesis_bundle := H.env.main_hypothesis_implies_conclusion_main_hypothesis_bundle
    linear_log_cubic_bound := H.env.linear_log_cubic_bound.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by omega)))
    theorem_sieve_with_prime_q0 := H.theorem_sieve_with_prime_q0
    shift_join := H.shift_join
    f_eval_valuation_le_one := H.f_eval_valuation_le_one
    floor := by
      have : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg analytic_approx)
      linarith only [hf_component, this, h_log_two_nonneg_3]
    ceil := by linarith
    h_z_lower_bound := by
      have : 0 ≤ (Θ + 2) * Real.log 2 := mul_nonneg (by linarith) h_log_two_nonneg_3.le
      linarith
    kappa_z_bound := coeff_bound_4
    rat := power_divisibility_condition norm_le_one_2 (by have := F.hundred_le_Theta; have := F.theta_power_le_threshold 1 (by omega); simp at this; linarith)
      (F.T_pow 15 (by omega))
      ((pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx) (by omega)).trans H.env.scale_bound)
    h_sieve_bound_12 := by linarith only [quadratic_fourier_bound, sq_nonneg sc.T]
    card_times_z_le_s1 := by linarith only [coeff_bound_4, root_le_t, iterated_tower_bounds_2]
    upper_monotone_in_level := H.upper_monotone_in_level }

theorem sieve_iteration_combined (supported_by_K_only nat_matrix_to_real cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * supported_by_K_only + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (supported_by_K_only + nat_matrix_to_real + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : base_parameter_constraints (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m) (hN : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s))
    (F : parameter_constraints_sieve_complexity_parameter_bounds supported_by_K_only c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    (main_hypothesis_bundle_gap_condition_sieve_construction supported_by_K_only (Θ ^ 4) w sc h η m f (small_power_threshold Θ) (fin_succ_embedding (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ)) (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) (capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ))
    (sqrt_log_ratio (capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ))) (linear_scale_factor h Θ) (ratio_scale_factor supported_by_K_only h Θ) lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3)
    (sc.T ^ 2) (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) (o + sc.T⁻¹ / 4)
    (Θ ^ (-c₁) / 4)) ∧
    (simplified_hypothesis_bundle nat_matrix_to_real w sc h η m f lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3) (sc.T ^ 2)
    (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4)) :=
  ⟨sieve_iteration_step_sieve_complexity_parameter_bounds supported_by_K_only nat_matrix_to_real cS c₁ hc₁ c hc hm H F, sieve_iteration_secondary supported_by_K_only nat_matrix_to_real cS c₁ hc₁ c hc hm H F⟩

end spectral_character_approximation.subexponential_matrix.construction_threshold_bounds
