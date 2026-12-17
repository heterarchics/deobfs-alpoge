module

public import Proofs.lattice_encoding_bounds
public import Proofs.coefficient_lattice_bounds
public import Proofs.weight_profile_sieve
public import Proofs.upper_bound_rat_estimate
public import Proofs.predicate_height_bounds
public import Proofs.valuation_ordering_property
public import Proofs.approximation_transfer
public import Proofs.zmod_equidistribution_projection
public import Proofs.independent_product_pairing
public import Proofs.sieved_vector_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.iterative_approximation_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main spectral_character_approximation.sieve_construction_estimates spectral_character_approximation.Filter

theorem main_iterative_estimate_iterative_approximation_estimates (hH : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η ε Θ : ℝ) (m κ kl uniform_zero_bound N R : ℕ) [NeZero N],
    lattice_parameter_constraints ce C c B x sc h η ε Θ m κ kl uniform_zero_bound N R →
    ∀ (W q q₁ : ℕ) [NeZero W] [NeZero q] [NeZero q₁], (W : ℝ) * sc.T ^ 10 ≤ N → (q : ℝ) * sc.T ^ 10 ≤ W →
      (q₁ : ℝ) * sc.T ^ 10 ≤ q → (16 / ε) ^ m * sc.T ^ c ≤ q₁ →
    ∀ (y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : is_norm_on_R2 κ m => N)) (R' D o U δ e₁ Λ e : ℝ),
      0 ≤ R' → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → R' + o ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      shift_invariance_bounds y R' D o → valuation_ordering_property y (sc.T ^ (1 / 1000 : ℝ)) Λ e →
      lwe_rounding_error_bound sc (fun α : is_norm_on_R2 κ m => (masked_matrix_lattice_encoding_matrix_bounds η m α.2).iterative_join h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc W ((op_a m η (-(kl : ℤ)) α.2).iterative_join h η), (∀ α, approximation_structure_zmod_equidistribution_main (ζ α)) →
        Le zmod_shift_add y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) e₁) →
      shift_invariance_bounds (injective_reindex 1 (fun _ : is_norm_on_R2 κ m => q) y) (R' + Θ ^ C) (D + sc.T ^ c) (o + sc.T ^ (-(49 / 50 : ℝ))) := by
  refine ⟨0, fun ce _ => ⟨4, 280, ?_⟩⟩
  intro C c hC hc B x w sc h η ε Θ m κ kl uniform_zero_bound N R _ hS W q q₁ _ _ _ h_size_component_2 hqW h_q1_le_q_3 hq₁ y R' D o U δ e₁ Λ e h_r_ne_zero hD0
    h_derivative_extension ho h_val_zero hδ he₁ he hΛ h_trivial_implies_inclusion extension_defect threshold_bound_indexing_construction log_height_rational_bound infimum_related_value h_valuation_iff bound_monotone_exponent
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hS.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h_t_sq_ge_9 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  have cumulative_implication : (4 : ℝ) ≤ sc.T := le_trans (by norm_num) h_t_sq_ge_9
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) cumulative_implication
  have scaled_lambda_le : (10 : ℝ) ^ (50 : ℕ) ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  clear hT
  have hΘ : (100 : ℝ) ≤ Θ := hS.hundred_le_Theta
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := by linarith
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have theta_pow_le_sc : Θ ^ 5 ≤ sc.T := le_trans (pow_le_pow_right₀ h_defect_lower_bound (by omega)) hS.theta_c_le_t
  have theta_pow_four_pos : 100 * Θ ^ 4 ≤ sc.T := by
    have h' : 100 * Θ ^ 4 ≤ Θ ^ 5 := by
      rw [show Θ ^ 5 = Θ * Θ ^ 4 by ring]
      exact mul_le_mul_of_nonneg_right hΘ (pow_nonneg h_cast_nonneg_4 4)
    linarith
  have threshold_x : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ h_defect_lower_bound (by norm_num)) theta_pow_le_sc
  have hσ1 : (1 : ℝ) ≤ Θ ^ 2 := one_le_pow₀ h_defect_lower_bound
  have h_continuous_3 : ∀ k : ℕ, k ≤ c → sc.T ^ k ≤ sc.T ^ c := fun k hk => pow_le_pow_right₀ analytic_approx hk
  have hh : sc.T ^ c ≤ h := hS.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have norm_le_one_2 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ analytic_approx) hh
  have valuation_power_ratio_2 : sc.T ^ 6 ≤ h := le_trans (h_continuous_3 6 (by omega)) hh
  have log_bound_30 : Real.log (h * sc.T) ≤ Θ := hS.log_scale_bound
  have ht_pow_le_omega : (h * sc.T) ^ c ≤ sc.ω.Λ := hS.transcendental_adjoin_dedekind_finite.scale_bound
  set H := h * sc.T with h_height_def
  have mult_eval_graded_ideal : sc.T ≤ H := by rw [h_height_def]; exact le_mul_of_one_le_left valuation_subring_integral.le norm_le_one_2
  have one_le_h : (1 : ℝ) ≤ H := le_trans analytic_approx mult_eval_graded_ideal
  have h_alg_indep_apply : 0 < H := by linarith
  have h_ten_pow_le_h : (10 : ℝ) ^ 9 ≤ H := le_trans h_t_sq_ge_9 mult_eval_graded_ideal
  have h_pow_le_t_2 : (10 : ℝ) ≤ H := le_trans (by norm_num) h_ten_pow_le_h
  have hr : parameter_constraints_predicate_height_bounds (H ^ 2) sc.T (1 / sc.T) :=
    { s_lower_bound_2 := le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 2) (pow_le_pow_left₀ (by norm_num) h_pow_le_t_2 2)
      h_height_lower_bound_2 := h_t_sq_ge_9
      s_one_le_s := le_trans mult_eval_graded_ideal (le_self_pow₀ one_le_h (by norm_num))
      s1_pow_eight_le_s := by
        calc sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
          _ ≤ h * sc.T ^ 2 := mul_le_mul_of_nonneg_right valuation_power_ratio_2 (by positivity)
          _ ≤ h ^ 2 * sc.T ^ 2 := mul_le_mul_of_nonneg_right (le_self_pow₀ norm_le_one_2 (by norm_num)) (by positivity)
          _ = H ^ 2 := by rw [h_height_def]; ring
      delta_lower_bound := le_rfl
      delta_le_one_3 := by rw [div_le_one valuation_subring_integral]; exact analytic_approx
      leaf_x := ⟨sc.ω, by
        calc (H ^ 2) ^ 140 = H ^ 280 := by ring
          _ ≤ H ^ c := pow_le_pow_right₀ one_le_h (by omega)
          _ ≤ sc.ω.Λ := ht_pow_le_omega⟩ }
  have hcard : (Fintype.card (is_norm_on_R2 κ m) : ℝ) = κ * (m + 1) := by
    simp [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]
  have log_bound_26 : 0 ≤ Real.log N :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have H_product_rule : Real.log (∏ _α : is_norm_on_R2 κ m, (N : ℝ)) ≤ (Θ ^ 2) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hcard]
    have kappa_le_theta : (κ : ℝ) ≤ Θ := hS.kappa_le_theta_2
    have h_m_le_theta : (m : ℝ) + 1 ≤ 2 * Θ := by linarith [hS.m_le_theta]
    calc (κ : ℝ) * (m + 1) * Real.log N ≤ Θ * (2 * Θ) * Θ := by
          apply mul_le_mul _ hS.lattice_norm_exp_bound log_bound_26 (mul_nonneg h_cast_nonneg_4 (by linarith))
          exact mul_le_mul kappa_le_theta h_m_le_theta (by positivity) h_cast_nonneg_4
      _ ≤ (Θ ^ 2) ^ 2 := by
          rw [show Θ * (2 * Θ) * Θ = 2 * Θ ^ 3 by ring, show (Θ ^ 2) ^ 2 = Θ * Θ ^ 3 by ring]
          exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h_cast_nonneg_4 3)
  set s := sc.T ^ (1 / 2 : ℝ) with h_sigma_over_sqrt_m
  have hs0 : 0 ≤ s := Real.rpow_nonneg valuation_subring_integral.le _
  have hss : s * s = sc.T := by rw [h_sigma_over_sqrt_m, ← Real.rpow_add valuation_subring_integral]; norm_num
  have pfaffian_as_determinant_of_submatrix : 2 ≤ s := by
    by_contra hlt
    push_neg at hlt
    have : s * s < 2 * 2 := mul_self_lt_mul_self hs0 hlt
    linarith
  have h_mul_le_26 : s ≤ sc.T / 2 := by
    have : 2 * s ≤ s * s := mul_le_mul_of_nonneg_right pfaffian_as_determinant_of_submatrix hs0
    linarith
  have le_s : R' ≤ s := by linarith
  have h_log_abs_norm : Real.log sc.T ≤ Θ := le_trans (Real.log_le_log valuation_subring_integral mult_eval_graded_ideal) log_bound_30
  have log_bound_15 : Real.log Θ ≤ Θ := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Θ)
    linarith
  have hK : 20 * ((1 : ℝ≥0) : ℝ) * Θ ^ 2 * (1 + Real.log (Θ ^ 2 / (1 / sc.T))) + 2 ≤ Θ ^ 4 := by
    rw [NNReal.coe_one, one_div, div_inv_eq_mul, Real.log_mul (pow_pos (by linarith) 2).ne' valuation_subring_integral.ne',
      Real.log_pow]
    have hA : 1 + (((2 : ℕ) : ℝ) * Real.log Θ + Real.log sc.T) ≤ 4 * Θ := by push_cast; linarith
    have hQ : 100 * Θ ^ 3 ≤ Θ ^ 4 := by
      calc 100 * Θ ^ 3 = Θ ^ 3 * 100 := by ring
        _ ≤ Θ ^ 3 * Θ := mul_le_mul_of_nonneg_left hΘ (pow_nonneg h_cast_nonneg_4 3)
        _ = Θ ^ 4 := by ring
    have valuation_compat_expansion : (1 : ℝ) ≤ Θ ^ 3 := one_le_pow₀ h_defect_lower_bound
    calc 20 * 1 * Θ ^ 2 * (1 + (((2 : ℕ) : ℝ) * Real.log Θ + Real.log sc.T)) + 2
        ≤ 20 * 1 * Θ ^ 2 * (4 * Θ) + 2 := by gcongr
      _ = 80 * Θ ^ 3 + 2 := by ring
      _ ≤ Θ ^ 4 := by linarith
  have hρ : ((1 : ℝ≥0) : ℝ) ≤ sc.T := by rw [NNReal.coe_one]; exact analytic_approx
  have hRT : R' ≤ sc.T := by linarith
  have hR'' : R' + 20 * ((1 : ℝ≥0) : ℝ) * Θ ^ 2 * (1 + Real.log (Θ ^ 2 / (1 / sc.T))) + 2 ≤ sc.T := by
    linarith
  have hD' : D ≤ H ^ 2 / 10 ^ 9 := by
    rw [le_div_iff₀ (by positivity)]
    calc D * 10 ^ 9 ≤ D * H := mul_le_mul_of_nonneg_left h_ten_pow_le_h hD0
      _ ≤ H * H := mul_le_mul_of_nonneg_right h_derivative_extension h_alg_indep_apply.le
      _ = H ^ 2 := by ring
  have key := predicate_zmod_transform_bound hr 1 hρ (fun _ : is_norm_on_R2 κ m => q) hσ1 threshold_x H_product_rule hRT hR'' hD' log_height_rational_bound
  refine predicate_monotone_upper_predicate_height_bounds key ?_ ?_ ?_
  ·
    have : Θ ^ 4 ≤ Θ ^ C := pow_le_pow_right₀ h_defect_lower_bound (by omega)
    linarith
  ·
    rw [Real.log_pow]
    have four_theta_le_t : 4 * Θ ≤ sc.T := by
      calc 4 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right (by linarith) h_cast_nonneg_4
        _ = Θ ^ 2 := by ring
        _ ≤ sc.T := threshold_x
    have aw_sq_bound : sc.T ^ 7 ≤ sc.T ^ c := h_continuous_3 7 (by omega)
    have reduction_coordinate_height_dichotomy : 0 ≤ sc.T ^ 6 := by positivity
    have h' : 2 * sc.T ^ 6 * (((2 : ℕ) : ℝ) * Real.log H) ≤ sc.T ^ 7 := by
      push_cast
      calc 2 * sc.T ^ 6 * (2 * Real.log H) = sc.T ^ 6 * (4 * Real.log H) := by ring
        _ ≤ sc.T ^ 6 * sc.T := mul_le_mul_of_nonneg_left (by linarith) reduction_coordinate_height_dichotomy
        _ = sc.T ^ 7 := by ring
    linarith
  ·
    have eval_sum_result : (10 : ℝ) ≤ sc.T ^ (1 / 50 : ℝ) := by
      calc (10 : ℝ) = ((10 : ℝ) ^ (50 : ℕ)) ^ (1 / 50 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ sc.T ^ (1 / 50 : ℝ) := Real.rpow_le_rpow (by positivity) scaled_lambda_le (by norm_num)
    have h_e_sq_le_iterate : (2 * ((1 : ℝ≥0) : ℝ) + 3) * (1 / sc.T) ≤ sc.T ^ (-(49 / 50 : ℝ)) := by
      calc (2 * ((1 : ℝ≥0) : ℝ) + 3) * (1 / sc.T) = 5 * sc.T ^ (-1 : ℝ) := by
            rw [NNReal.coe_one, Real.rpow_neg_one]
            ring
        _ ≤ sc.T ^ (1 / 50 : ℝ) * sc.T ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg valuation_subring_integral.le _)
        _ = sc.T ^ (-(49 / 50 : ℝ)) := by
            rw [← Real.rpow_add valuation_subring_integral]
            norm_num
    linarith

end spectral_character_approximation.Base.iterative_approximation_estimates
