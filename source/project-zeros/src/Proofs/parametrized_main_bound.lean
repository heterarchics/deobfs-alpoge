module

public import Proofs.lattice_encoding_bounds
public import Proofs.step_matrix_transform
public import Proofs.coefficient_lattice_bounds
public import Proofs.predicate_height_bounds
public import Proofs.valuation_ordering_property
public import Proofs.predicate_log_transfer
public import Proofs.sieve_truncation_bounds
public import Proofs.lwe_rounding_error_bound
public import Proofs.zmod_equidistribution_projection
public import Proofs.sieve_gauss_sum_distance

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.large_sieve_decoupling

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main spectral_character_approximation.sieve_construction_estimates spectral_character_approximation.Filter spectral_character_approximation.Base

theorem main_theorem_parametrized (hH : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η ε Θ : ℝ) (m κ kl uniform_zero_bound N R : ℕ) [NeZero N],
    lattice_parameter_constraints ce C c B x sc h η ε Θ m κ kl uniform_zero_bound N R →
    ∀ (W : ℕ) [NeZero W], (W : ℝ) * sc.T ^ 10 ≤ N → (16 / ε) ^ m * sc.T ^ c ≤ W →
    ∀ (y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : is_norm_on_R2 κ m => N)) (R' D o U δ e₁ S Λ e : ℝ),
      1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → S ≤ sc.T ^ (1 / 1000 : ℝ) →
      sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      shift_invariance_bounds y R' D o → valuation_ordering_property y S Λ e →
      lwe_rounding_error_bound sc (fun α : is_norm_on_R2 κ m => (scaled_masked_matrix η m α.2).iterative_join h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc W ((mixed_block_matrix kl uniform_zero_bound m α.2).iterative_join h η), (∀ α, approximation_structure_zmod_equidistribution_main (ζ α)) →
        Le zmod_shift_add y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) e₁) →
      shift_invariance_bounds (approximation_data_field_sieve_construction.smul 5 (push_product_fst_snd (1 / 5) (fun _ : is_norm_on_R2 κ m => W) y)) (5 * R' + Θ ^ C) (5 * D + sc.T ^ c) (5 * o + sc.T ^ (-(49 / 50 : ℝ))) := by
  refine ⟨0, fun ce _ => ⟨5, 300, fun C c hC hc => ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl uniform_zero_bound N R _ hSt W _ h_size_component_2 w_continuous_on y R' D o U δ e₁ S Λ e choose_r_prime h_remaining_28 hD0 h_d_in_adjoin h_o_nonneg h_delta_nonneg_3 he₁ he0
    h_norm_nonzero h_trivial_implies_inclusion hST extension_defect threshold_bound_indexing_construction hy hMod h_threshold_bound_9 h_measure_bound_4
  have hs := hSt.transcendental_adjoin_dedekind_finite
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_t_pos_2 : 0 < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hSt.hundred_le_Theta
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := by linarith
  have theta_pos_x : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ h_defect_lower_bound hk).trans hSt.theta_c_le_t
  have h_cd_positive : ∀ k : ℕ, k ≤ c → sc.T ^ k ≤ h := fun k hk => (pow_le_pow_right₀ analytic_approx hk).trans hs.t_pow_le_h
  have h_theta_ge_ten : Θ ^ 10 ≤ sc.T := theta_pos_x 10 (by omega)
  have aw_sq_bound : sc.T ^ 7 ≤ h := h_cd_positive 7 (by omega)
  have norm_le_one_2 : 1 ≤ h := le_trans (one_le_pow₀ analytic_approx) aw_sq_bound
  have h_nonneg_7 : 0 < h := by linarith
  have mf_height_exponent_bound : (10000 : ℝ) ≤ Θ ^ 2 := by
    have := mul_le_mul hΘ hΘ (by norm_num) h_cast_nonneg_4; linarith
  have theta_le_theta_sq : 100 * Θ ≤ Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hΘ h_cast_nonneg_4; linarith
  have obtain_hyp : (10000000000 : ℝ) ≤ sc.T := by
    have a : (100 : ℝ) ^ 5 ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hΘ 5
    have b := theta_pos_x 5 (by omega)
    norm_num at a
    linarith
  have h_log_abs_norm : Real.log sc.T ≤ Θ := by
    have : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log h_t_pos_2 (le_mul_of_one_le_left h_t_pos_2.le norm_le_one_2)
    linarith [hSt.log_scale_bound]
  have log_bound_12 : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
    have : h * sc.T ^ 2 = (h * sc.T) * sc.T := by ring
    rw [this, Real.log_mul (by positivity) (by positivity)]
    linarith [hSt.log_scale_bound]
  have theta_sq_le : 2 * Θ ≤ sc.T := by
    have := theta_pos_x 2 (by omega)
    linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have implies_sum_bounds : (1 : ℝ) ≤ W := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne W)
  have log_nonneg_9 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have h_log_nonneg_8 : 0 ≤ Real.log W := Real.log_nonneg implies_sum_bounds
  have h_growth_bound_4 : (W : ℝ) ≤ N := by
    have a : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
    have b := mul_le_mul_of_nonneg_left a (by linarith : (0 : ℝ) ≤ W)
    linarith
  have h_log_bound_27 : Real.log W ≤ Θ := (Real.log_le_log (by linarith) h_growth_bound_4).trans hSt.lattice_norm_exp_bound
  have h_kernel_bound : sc.T ≤ W := by
    have pow_k_eq_16 : (1 : ℝ) ≤ (16 / ε) ^ m :=
      one_le_pow₀ (by rw [le_div_iff₀ hSt.ε_pos]; linarith [hSt.epsilon_upper_bound_one_over_hundred])
    have a : sc.T ≤ sc.T ^ c := le_self_pow₀ analytic_approx (by omega)
    have b := mul_le_mul_of_nonneg_right pow_k_eq_16 (pow_nonneg h_t_pos_2.le c)
    linarith
  have h_log_ge_one_3 : 1 ≤ Real.log W := by
    have he : Real.exp 1 ≤ W := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hM : (Fintype.card (is_norm_on_R2 κ m) : ℝ) = κ * (m + 1) := by simp [is_norm_on_R2]
  have h_kappa_ge_one : (1 : ℝ) ≤ κ := by
    have : 0 < κ := by
      rw [hSt.kappa_threshold]
      exact Nat.ceil_pos.mpr (by have := hSt.ε_pos; positivity)
    exact_mod_cast this
  have hm0 : (0 : ℝ) ≤ m := by positivity
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = Real.sqrt ((Fintype.card (is_norm_on_R2 κ m) : ℝ) * (Real.log N + Real.log W)) :=
    ⟨_, rfl⟩
  have h_sigma_sq_eq : σ ^ 2 = (Fintype.card (is_norm_on_R2 κ m) : ℝ) * (Real.log N + Real.log W) := by
    rw [hσ, Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))]
  have h_sigma_exists : 0 ≤ σ := by rw [hσ]; exact Real.sqrt_nonneg _
  have hσ1 : 1 ≤ σ := by
    have hk : (1 : ℝ) ≤ κ * (m + 1) := by
      have := mul_le_mul h_kappa_ge_one (by linarith : (1 : ℝ) ≤ m + 1) zero_le_one (by linarith); linarith
    have hsum : (1 : ℝ) ≤ Real.log N + Real.log W := by linarith
    have : 1 ≤ σ ^ 2 := by
      rw [h_sigma_sq_eq, hM]
      have := mul_le_mul hk hsum zero_le_one (by linarith)
      linarith
    by_contra hlt
    push_neg at hlt
    have := mul_self_lt_mul_self h_sigma_exists hlt
    linarith
  have h_sigma_theta_unit : σ ≤ Θ ^ 2 := by
    have a1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hSt.kappa_le_theta_2 (by linarith [hSt.m_le_theta]) (by positivity) h_cast_nonneg_4
    have a2 : Real.log N + Real.log W ≤ 2 * Θ := by linarith [hSt.lattice_norm_exp_bound]
    have a3 : (κ : ℝ) * (m + 1) * (Real.log N + Real.log W) ≤ Θ * (Θ + 1) * (2 * Θ) :=
      mul_le_mul a1 a2 (by linarith) (by positivity)
    have a_le_t_minus_invR_times_J_with_Q : 0 ≤ Θ ^ 2 * (Θ ^ 2 - 2 * Θ - 2) := mul_nonneg (by positivity) (by linarith)
    have : σ ^ 2 ≤ (Θ ^ 2) ^ 2 := by rw [h_sigma_sq_eq, hM]; linarith
    by_contra hlt
    push_neg at hlt
    have := mul_self_lt_mul_self (by positivity) hlt
    linarith
  have threshold_x : σ ≤ sc.T := h_sigma_theta_unit.trans (theta_pos_x 2 (by omega))
  have h_height_def_2 : Real.log ((∏ _α : is_norm_on_R2 κ m, (N : ℝ)) * ∏ _α : is_norm_on_R2 κ m, (W : ℝ)) ≤ σ ^ 2 := by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ,
      Real.log_mul (pow_ne_zero _ (ne_of_gt (by linarith))) (pow_ne_zero _ (ne_of_gt (by linarith))),
      Real.log_pow, Real.log_pow, h_sigma_sq_eq]
    exact le_of_eq (by ring)
  have l_pos : 0 ≤ Real.log (σ / sc.T⁻¹) := by
    rw [div_inv_eq_mul]; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hσ1 analytic_approx)
  have hL : Real.log (σ / sc.T⁻¹) ≤ 2 * Θ := by
    rw [div_inv_eq_mul]
    have : Real.log (σ * sc.T) ≤ Real.log (sc.T ^ 2) :=
      Real.log_le_log (mul_pos (by linarith) h_t_pos_2) (by rw [sq]; exact mul_le_mul_of_nonneg_right threshold_x h_t_pos_2.le)
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hA : 220 * σ * (1 + Real.log (σ / sc.T⁻¹)) + 10 ≤ 661 * Θ ^ 3 := by
    have h1 : σ * (1 + Real.log (σ / sc.T⁻¹)) ≤ Θ ^ 2 * (1 + 2 * Θ) :=
      mul_le_mul h_sigma_theta_unit (by linarith) (by linarith) (by positivity)
    have t2 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
      have := mul_le_mul_of_nonneg_right hΘ (sq_nonneg Θ); linarith
    linarith
  have height_decrease_and_nor_bound_conclusion : 3306 * Θ ^ 3 ≤ Θ ^ 5 := by
    have := mul_le_mul_of_nonneg_right mf_height_exponent_bound (pow_nonneg h_cast_nonneg_4 3)
    have := pow_nonneg h_cast_nonneg_4 3
    linarith
  have theta_cubed_bound : 1 ≤ Θ ^ 3 := one_le_pow₀ h_defect_lower_bound
  have hsq : sc.T ^ (1 / 2 : ℝ) * sc.T ^ (1 / 2 : ℝ) = sc.T := by
    rw [← Real.rpow_add h_t_pos_2]; norm_num
  have hs0 : 0 ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_nonneg h_t_pos_2.le _
  have h_nonzero_action : 10 ≤ sc.T ^ (1 / 2 : ℝ) := by
    by_contra hlt
    push_neg at hlt
    have := mul_self_lt_mul_self hs0 hlt
    linarith
  have hss : 10 * sc.T ^ (1 / 2 : ℝ) ≤ sc.T := by
    have := mul_le_mul_of_nonneg_right h_nonzero_action hs0; linarith
  have theta_pow_le_sc : Θ ^ 5 ≤ sc.T ^ (1 / 2 : ℝ) := by
    have : Θ ^ 5 * Θ ^ 5 ≤ sc.T := by linarith [h_theta_ge_ten]
    by_contra hlt
    push_neg at hlt
    have := mul_self_lt_mul_self hs0 hlt
    linarith
  have iterated_tower_bounds_2 : (100 : ℝ) ≤ sc.T ^ 2 := by
    have := mul_le_mul analytic_approx h_sc_lower_bound (by norm_num) h_t_pos_2.le; linarith
  have h_indep_family_2 : sc.T ≤ sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_right analytic_approx h_t_pos_2.le; linarith
  have sc_t_sq_le_h : sc.T ^ 2 ≤ h * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_right norm_le_one_2 (sq_nonneg sc.T); linarith
  have hr : parameter_constraints_predicate_height_bounds (h * sc.T ^ 2) sc.T sc.T⁻¹ := by
    refine ⟨?_, by linarith, ?_, ?_, le_of_eq (one_div _), inv_le_one_of_one_le₀ analytic_approx, ⟨sc.ω, ?_⟩⟩
    · linarith
    · linarith
    · have reduction_coordinate_height_dichotomy : sc.T ^ 6 ≤ h := h_cd_positive 6 (by omega)
      have : sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right reduction_coordinate_height_dichotomy (by positivity)
    · have h_mem_t : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
      have h_shifted_eval : h * sc.T ^ 2 ≤ (h * sc.T) ^ 2 := by
        have := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left h_nonneg_7.le norm_le_one_2) (sq_nonneg sc.T); linarith
      calc (h * sc.T ^ 2) ^ 140 ≤ ((h * sc.T) ^ 2) ^ 140 :=
            pow_le_pow_left₀ (by positivity) h_shifted_eval 140
        _ = (h * sc.T) ^ 280 := by ring
        _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_mem_t (by omega)
        _ ≤ sc.ω.Λ := hs.scale_bound
  have sc_t_le_h : 0 ≤ h * sc.T := by positivity
  have a1 : h * sc.T * 10000000000 ≤ h * sc.T * sc.T := mul_le_mul_of_nonneg_left obtain_hyp sc_t_le_h
  have a2 : sc.T ^ 8 ≤ h * sc.T := by
    have := mul_le_mul_of_nonneg_right aw_sq_bound h_t_pos_2.le; linarith
  have a3 : 100 * sc.T ^ 7 ≤ sc.T ^ 8 := by
    have := mul_le_mul_of_nonneg_right h_sc_lower_bound (pow_nonneg h_t_pos_2.le 7); linarith
  have hP : sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 7 := by
    have := mul_le_mul_of_nonneg_left (log_bound_12.trans theta_sq_le) (pow_nonneg h_t_pos_2.le 6); linarith
  have h_t_pow_ineq : sc.T ^ 8 ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx (by omega)
  have h_obtain_mid : D ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have hD1 : D + 10 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have h_pow_nonneg_5 : 0 ≤ sc.T ^ 7 := pow_nonneg h_t_pos_2.le 7
  have h_pow_le_pow_22 : (53 : ℝ) ≤ sc.T ^ (1 / 50 : ℝ) := by
    have b : (53 : ℝ) ^ 50 ≤ sc.T := by
      have a : (53 : ℝ) ^ 50 ≤ Θ ^ 50 := pow_le_pow_left₀ (by norm_num) (by linarith) 50
      linarith [theta_pos_x 50 (by omega)]
    calc (53 : ℝ) = ((53 : ℝ) ^ (50 : ℕ)) ^ (1 / 50 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ sc.T ^ (1 / 50 : ℝ) := Real.rpow_le_rpow (by positivity) b (by norm_num)
  have h_inv_t_bound_4 : 53 * sc.T⁻¹ ≤ sc.T ^ (-(49 / 50 : ℝ)) := by
    have hsplit : sc.T ^ (-(49 / 50 : ℝ)) = sc.T⁻¹ * sc.T ^ (1 / 50 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add h_t_pos_2]; norm_num
    rw [hsplit]
    have : 0 < sc.T⁻¹ := inv_pos.mpr h_t_pos_2
    have := mul_le_mul_of_nonneg_left h_pow_le_pow_22 this.le
    linarith
  have t_inv_span_singleton : sc.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ analytic_approx
  have h_cs_plus_le_theta : Θ ^ 5 ≤ Θ ^ C := pow_le_pow_right₀ h_defect_lower_bound hC
  have h_eventually_bound_2 : R' ≤ sc.T := by linarith
  have hR1 : R' + 100 * (((1 / 5 : ℝ≥0) : ℝ) + 2) * σ * (1 + Real.log (σ / sc.T⁻¹)) + 10 ≤ sc.T := by
    push_cast; linarith
  have third_component_5 := predicate_zmod_theta_transform_bound (q := fun _ : is_norm_on_R2 κ m => N) (y := y) hr (1 / 5)
    (by exact_mod_cast (by linarith : (1 / 5 : ℝ) ≤ sc.T)) (fun _ : is_norm_on_R2 κ m => W) hσ1 threshold_x h_height_def_2 h_eventually_bound_2 hR1 h_obtain_mid hy
  have aeval_homogeneous_scaling_span_integrality_transcendence := predicate_smul_bound hr 5 (by exact_mod_cast (by linarith : (5 : ℝ) ≤ sc.T)) hR1 hD1 third_component_5
  refine predicate_monotone_upper_predicate_height_bounds aeval_homogeneous_scaling_span_integrality_transcendence ?_ ?_ ?_
  · push_cast; linarith
  · push_cast; linarith
  · push_cast; linarith

end spectral_character_approximation.Base.large_sieve_decoupling
