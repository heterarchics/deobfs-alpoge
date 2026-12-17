module

public import Proofs.log_derivative_integral_bound
public import Proofs.laplace_autocorrelation_identities
public import Proofs.integral_bounding_lemmas
public import Proofs.integral_lower_bound
public import Proofs.bounded_variation_integral_2
public import Proofs.series_majorant_nonneg
public import Proofs.fourier_energy_bounds
public import Proofs.bounded_decay_existence
public import Proofs.sieve_decomposition_bound
public import Proofs.exp_growth_bounds

@[expose] public section

namespace spectral_character_approximation

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem analytic_input_data.sum_zero_implies_bound (D : analytic_input_data sh) (hq : group_action_approximation_property sh) (h_approx_cond_14 : additive_combinatorics_sieve.valid_smoothing_weights sh)
    (h0 : ∑ σ : G, D.average_gap 0 σ = 0) (γ : ℝ) : positive_definite (D.average_gap γ) := by
  by_contra hγ
  obtain ⟨ψ, hψ, κ, hκ, eval_to_pair_zmod, T1, hT⟩ := D.exists_bounded_function_with_decay h0 hγ
  obtain ⟨C0, valuation_compat_3, h_sieve_bound_11⟩ := sieve_decomposition_bound hq h_approx_cond_14 γ ψ hψ
  obtain ⟨C_normalized, index_membership⟩ := integral_lower_bound_constant (G := G)
  have hA : 0 ≤ D.total_coefficient_norm :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun σ _ => norm_nonneg _
  obtain ⟨product_triple_homomorphism, h_delta_bound_3, h_delta_cond⟩ := existence_of_constant_for_ennreal_bound hκ D.total_coefficient_norm eval_to_pair_zmod hA
  have h_gamma_bound_4 : 0 < 1 + |γ| := by positivity
  obtain ⟨e2, e2_intertwining, size_lower_bound⟩ :=
    D.energy_bound_exists_eps0 (product_triple_homomorphism / (4 * (C0 * (1 + |γ|)) ^ 2)) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (max 4 (1 / e2))
  have h_m_gt_four : (4 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
  have floor_log_pos : (0 : ℝ) < m := by linarith
  have exp_inv_level_two : 4 ≤ m := by exact_mod_cast h_m_gt_four.le
  have h_inv_m_le_e2 : 1 / (m : ℝ) ≤ e2 := by
    have h1 : 1 / e2 < m := lt_of_le_of_lt (le_max_right _ _) hm
    rw [div_lt_iff₀ e2_intertwining] at h1
    rw [div_le_iff₀ floor_log_pos]
    linarith
  obtain ⟨e1, he1, shift_join_component⟩ := D.energy_bound_exists_eps0 (product_triple_homomorphism / (4 * (C0 * m) ^ 2)) (by positivity)
  have prime_factor_result : 0 < min e1 (1 / (4 * (m : ℝ))) := lt_min he1 (by positivity)
  obtain ⟨K0, A', C1, hK⟩ := h_sieve_bound_11 m (min e1 (1 / (4 * (m : ℝ)))) exp_inv_level_two prime_factor_result (min_le_right _ _)
  obtain ⟨computable_function_closure_3, h_aeval_eq_2⟩ := main_estimate_with_error_term h_approx_cond_14 K0
  obtain ⟨ε, hε, h_eps_lt, δ, hδ, T_ge_ten_pow_eight, h_prob_bounds, hfin⟩ :=
    existence_of_small_parameters_for_growth_bound hκ eval_to_pair_zmod A' C1 ((|computable_function_closure_3| + 1 / (2 * Real.pi) * |C_normalized|) * C0)
  obtain ⟨T, h_indep_family_2, F, valuation_subring_matrix_transfer, lie_adjoint_and_bilinear_forms, chi_in_weighted_set, hF0, zmod_two_2, h_frobenius_defect_eq, hPi, hP1, hP2, vec_dot_prop⟩ :=
    hK ε δ (max T_ge_ten_pow_eight T1) hε h_eps_lt hδ
  have valuation_subring_integral : T_ge_ten_pow_eight ≤ T := le_trans (le_max_left _ _) h_indep_family_2
  have analytic_approx : T1 ≤ T := le_trans (le_max_right _ _) h_indep_family_2
  obtain ⟨u_zero_one_zero, h_det_norm_lower_bound⟩ := hfin T valuation_subring_integral
  have h_t_pos_2 : 0 < T := by linarith
  have h_eps_bound : 2 * ε * T ≤ T := by
    have h2 : 2 * ε ≤ 1 := by linarith
    calc 2 * ε * T ≤ 1 * T := mul_le_mul_of_nonneg_right h2 h_t_pos_2.le
      _ = T := one_mul T
  obtain ⟨hint, ⟨δ0, h_delta_nonneg_3, h_z_nonneg⟩, h_coeff_bounded_3⟩ := hT T (2 * ε * T) analytic_approx u_zero_one_zero h_eps_bound
  set u0 := 2 * ε * T with hu0
  set homogeneous_approximation := logarithmic_main_term u0 T with b_le_approximation
  have h_approx_nonneg : 0 ≤ homogeneous_approximation := by
    rw [b_le_approximation]
    unfold logarithmic_main_term
    have : 0 ≤ T / u0 := div_nonneg h_t_pos_2.le (by linarith)
    exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  set over_valuation_bound := weighted_integral_sum_spectral_character_approximation T (exponentially_weighted_function F) * top_val T (exponentially_weighted_function F) / Fintype.card G with h_result_6
  have delta_prime_pos : 0 < min (min δ0 (1 / 4)) (1 / (T * (|over_valuation_bound| + 1))) :=
    lt_min (lt_min h_delta_nonneg_3 (by norm_num)) (by positivity)
  set δ' := min (min δ0 (1 / 4)) (1 / (T * (|over_valuation_bound| + 1))) with set_delta_prime
  have delta_nonneg : δ' ≤ δ0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have delta_le_quarter : δ' ≤ 1 / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have h_delta_le_half : δ' ≤ 1 := by linarith
  have h_delta_t_bound : δ' * T * |over_valuation_bound| ≤ 1 := by
    have h1 : δ' ≤ 1 / (T * (|over_valuation_bound| + 1)) := min_le_right _ _
    have h2 : δ' * (T * (|over_valuation_bound| + 1)) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at h1
    have h3 : 0 ≤ δ' * T := by positivity
    nlinarith [abs_nonneg over_valuation_bound]
  have hE := D.main_integral_decomposition h_approx_cond_14 h_t_pos_2 delta_prime_pos delta_le_quarter chi_in_weighted_set
  have h_t_2 := h_aeval_eq_2 T δ' F h_t_pos_2 delta_prime_pos.le chi_in_weighted_set hF0
  have h_card_bound_14 := index_membership T δ' F h_t_pos_2 delta_prime_pos delta_le_quarter chi_in_weighted_set
  have h_prop_3 := exponential_integral_inequality h_t_pos_2.le delta_prime_pos.le chi_in_weighted_set hF0
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h_exp_times_bound : Real.exp (-(δ' * T)) * over_valuation_bound ≤
      (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-((1 / 2 - δ') * u))) *
        (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp ((1 / 2 - δ') * u)) / Fintype.card G := by
    rw [h_result_6, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h_prop_3 hG.le
  have exp_nilpotent_intertiner := exp_lower_bound_linear (x := δ' * T) (r := over_valuation_bound) (by positivity) h_delta_t_bound
  have sum_integral_nonneg : 0 ≤ ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2 :=
    Finset.sum_nonneg fun τ _ =>
      intervalIntegral.integral_nonneg h_t_pos_2.le fun u _ => sq_nonneg _
  have hM1 : 0 ≤ C0 * m * homogeneous_approximation := by positivity
  have h_approximation_13 := shift_join_component (min e1 (1 / (4 * (m : ℝ)))) (C0 * m * homogeneous_approximation) T δ' valuation_subring_matrix_transfer prime_factor_result (min_le_left _ _)
    hM1 delta_prime_pos h_delta_le_half (fun τ t => hP1 τ t)
  have hM2 : 0 ≤ C0 * (1 + |γ|) * homogeneous_approximation := by positivity
  have h_approximation_6 := size_lower_bound (1 / (m : ℝ)) (C0 * (1 + |γ|) * homogeneous_approximation) T δ' lie_adjoint_and_bilinear_forms (by positivity) h_inv_m_le_e2 hM2
    delta_prime_pos h_delta_le_half (fun τ t => ⟨by rw [mul_one_div]; exact (hP2 τ t).1, (hP2 τ t).2⟩)
  have integral_valued_implies_bounded_denominator : product_triple_homomorphism / (4 * (C0 * m) ^ 2) * (C0 * m * homogeneous_approximation) ^ 2 = product_triple_homomorphism / 4 * homogeneous_approximation ^ 2 := by
    field_simp
  have norm_inv_two_rat_le_one : product_triple_homomorphism / (4 * (C0 * (1 + |γ|)) ^ 2) * (C0 * (1 + |γ|) * homogeneous_approximation) ^ 2 = product_triple_homomorphism / 4 * homogeneous_approximation ^ 2 := by
    field_simp
  rw [integral_valued_implies_bounded_denominator] at h_approximation_13
  rw [norm_inv_two_rat_le_one] at h_approximation_6
  have h_bound_42 : D.enreal_integral_bound T δ' (valuation_subring_matrix_transfer + lie_adjoint_and_bilinear_forms) ≤
      2 * ENNReal.ofReal (product_triple_homomorphism / 4 * homogeneous_approximation ^ 2) + 2 * ENNReal.ofReal (product_triple_homomorphism / 4 * homogeneous_approximation ^ 2) :=
    le_trans (D.energy_subadditivity_spectral_character_approximation (fun τ => (hPi τ).1) (fun τ => (hPi τ).2)) (by gcongr)
  have h_witness_36 := h_coeff_bounded_3 δ' delta_prime_pos h_delta_le_half
  have existence_special_eigenvector := h_delta_cond homogeneous_approximation _ _ h_witness_36 h_bound_42
  have hne1 : D.enreal_integral_bound T δ' (target γ ψ u0 T) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_witness_36
  have hne2 : D.enreal_integral_bound T δ' (valuation_subring_matrix_transfer + lie_adjoint_and_bilinear_forms) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [ENNReal.mul_eq_top]) h_bound_42
  have h_f_eq_enreal : F = target γ ψ u0 T + (valuation_subring_matrix_transfer + lie_adjoint_and_bilinear_forms) := by
    funext τ u
    simp only [Pi.add_apply]
    rw [h_frobenius_defect_eq τ u]
    ring
  have h_delta_additivity := D.delta_perturbation_additivity_bound (P := valuation_subring_matrix_transfer + lie_adjoint_and_bilinear_forms) delta_prime_pos hint (fun τ => (hPi τ).1.add (hPi τ).2) hne1 hne2
  rw [← h_f_eq_enreal] at h_delta_additivity
  have h_lower_bound_30 : D.weighted_integral_sum_dirichlet_series_integral_coefficient_bounds T δ' F ≤ -(κ * homogeneous_approximation ^ 2) + eval_to_pair_zmod * (homogeneous_approximation + u0) + κ / 4 * homogeneous_approximation ^ 2 := by
    have h1 := (abs_le.mp h_delta_additivity).2
    have h2 := h_z_nonneg δ' delta_prime_pos delta_nonneg
    linarith
  have h_two_pi_i_ne_zero : 0 < 1 / (2 * Real.pi) := by positivity
  have hA1 := mul_le_mul_of_nonneg_left h_card_bound_14 h_two_pi_i_ne_zero.le
  have hA2 := mul_le_mul_of_nonneg_left h_lower_bound_30 h_two_pi_i_ne_zero.le
  have hS : computable_function_closure_3 * (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) +
      1 / (2 * Real.pi) * (C_normalized * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) ≤
      (|computable_function_closure_3| + 1 / (2 * Real.pi) * |C_normalized|) * C0 * u0 := by
    have e1 : computable_function_closure_3 * (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) ≤ |computable_function_closure_3| * (C0 * u0) :=
      le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) sum_integral_nonneg)
        (mul_le_mul_of_nonneg_left zmod_two_2 (abs_nonneg _))
    have e2 : C_normalized * (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) ≤ |C_normalized| * (C0 * u0) :=
      le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) sum_integral_nonneg)
        (mul_le_mul_of_nonneg_left zmod_two_2 (abs_nonneg _))
    have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_left e2 h_two_pi_i_ne_zero.le
    linarith
  have s1 : over_valuation_bound - 1 + 1 / (2 * Real.pi) * -(C_normalized * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) -
      1 / (2 * Real.pi) * (-(κ * homogeneous_approximation ^ 2) + eval_to_pair_zmod * (homogeneous_approximation + u0) + κ / 4 * homogeneous_approximation ^ 2) ≤
      prime_sum_integral_expression sh 0 T δ' (exponentially_weighted_function F) := by
    rw [hE]
    linarith [h_exp_times_bound, exp_nilpotent_intertiner, hA1, hA2]
  have s2 : 1 / (2 * Real.pi) * (3 / 4 * κ) * homogeneous_approximation ^ 2 ≤ 1 + 1 / (2 * Real.pi) * eval_to_pair_zmod * (homogeneous_approximation + u0) +
      (prime_expansion_integral sh K0 T (exponentially_weighted_function F) - over_valuation_bound) +
      (computable_function_closure_3 * (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) +
        1 / (2 * Real.pi) * (C_normalized * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2)) := by
    linarith [s1, h_t_2]
  linarith [s2, vec_dot_prop, hS, h_det_norm_lower_bound]

end spectral_character_approximation
