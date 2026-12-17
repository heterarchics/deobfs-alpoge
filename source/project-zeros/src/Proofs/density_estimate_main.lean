module

public import Proofs.sqrt_norm_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main spectral_character_approximation.canonical_submodule_pair

set_option maxHeartbeats 800000 in
theorem main_density_estimate_diophantine_approximation_main_results (hS : uniform_nonempty_property) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : root_continuity_and_factorization Pl h_pl_type σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.rescale_modulus a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {D R o ε S S₁ radius_val : ℝ}
    (hH : hypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    filter_condition_structure c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    (∀ α, zc + c * Real.log sc.T ≤ Real.log (e.rescale_modulus a q α) ∧ Real.log (q α) ≤ z ∧ Real.log (e.rescale_modulus a q α) ≤ z) →
    1 ≤ z → (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (m : ℝ) ≤ Θ → z ≤ Θ → R / Real.sqrt (Fintype.card σ : ℝ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    matrix_word_data.parameter_constraints_predicate_height_bounds S S₁ radius_val → radius_val ≤ (sc.T)⁻¹ → R ≤ S₁ / 2 → (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 →
    Real.log S₁ ≤ Θ → 1 ≤ Fintype.card σ →
    (∀ v v', (a : ℤ) * (ν v - ν v') + 1 ≠ 0) → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.rescale_modulus a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (s : approximation_data_admissible_function_sieve w sc h η (step_indicator_matrix A f) q D R o ε) (R' : ℕ),
      (t : ℝ) * (R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5) ≤ R' →
      (R' : ℝ) ≤ (t : ℝ) * (R + 200 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 6) →
    ∀ (X₀ : product_finite_type → Box q), uniform_random_variable X₀ → ∀ (shifted_argument : Fin k → w.A.M.F) (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (shifted_argument v) R'),
      (∀ v, dist (shifted_argument v) (t • (e.x_implies_M (ν v) s.y).Y X₀) ≤ t * (o + 3 * radius_val) + 4) →
      (∀ v, norm_from_origin (shifted_argument v) ≤ t * (Real.sqrt (global_zeta_properties.sum_st_diagonal sc.n (approx_bound_fn h η (step_indicator_matrix A f))) +
          (ε + 2 * ϖ + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ))) ∧
      lam * (Real.sqrt (global_zeta_properties.sum_st_diagonal sc.n (approx_bound_fn h η (construct_energy_bound e h η lam A f))) -
          (ε + Θ ^ c₀ * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc))) * Real.sqrt (Fintype.card σ : ℝ)) ≤
        norm_from_origin ((mk_configured_data hH.inj shifted_argument R' hz).mk_step_function_data.support_pair ((1 : ℚ), 0)) := by
  obtain ⟨nat_seq_to_real_seq, hI⟩ := main_structured_bound hS
  refine ⟨nat_seq_to_real_seq + 2, fun c hc => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_pl_type h_sigma_isometry_2 h_hypothesis_2 h_proof_var h_extra_41 e f A q iq a h_aux_param_2 k ν Hn J ϖ lam t D R o ε S S₁ radius_val
    hH h_infimum_bound_2 h_tendsto_2 hSup hlo tail_in_u hqz coordinate_satisfies_H h_m_le_z h_m_le_theta h_sqrt_le_theta_2 h_poly_eval_zero_2 h_fl_apply h_r_le_r_prime hδr hRS bounded_lie_approx h_last_hyp_2 h_coord_result hM1 existence_special_eigenvector h_o_nonneg ho hε0 epsilon_minus_one_mem
    six_fifths_q_le_pow5 h_fiber_data neg_log_finite_place hU s R' choose_r_prime h_r_prime_ge_two X₀ h_x_nonneg shifted_argument hzI h_extra_34
  classical
  have hT : zmod_equidistribution_main.sieve_condition sc := hH.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_log_nonneg_30 : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have h_continuous_3 : sc.T ≤ sc.T ^ c := le_self_pow₀ analytic_approx (by omega)
  have ht : sc.T ≤ (t : ℝ) := h_continuous_3.trans h_tendsto_2
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by linarith
  have t_ne_zero : (0 : ℝ≥0) < t := by exact_mod_cast height_of_finite_family_nonneg
  have transition_matrix_existence : 0 < k := by have := hH.cur_k_pow_60_le_T; omega
  have h_m_ge_one : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hM1
  have b_mem_m : 1 ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt h_m_ge_one
  have sqrt_sq_card : Real.sqrt (Fintype.card σ : ℝ) ^ 2 = Fintype.card σ := Real.sq_sqrt (by positivity)
  set s2 : ℝ := sc.T ^ (-(1 / 2 : ℝ)) with pfaffian_as_determinant_of_submatrix
  have h_s2_nonneg : 0 ≤ s2 := by positivity
  have h_s2_sq_eq : s2 ^ 2 = sc.T⁻¹ := by
    rw [pfaffian_as_determinant_of_submatrix, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num [Real.rpow_neg_one]
  have lam_ge_hundred : 100 * s2 ≤ o₁ sc := sqrt_norm_bounds.o_one_lower_bound_sqrt_norm_bounds hT
  have h_o_nonneg_3 : 0 ≤ o₁ sc := by unfold o₁ zmod_equidistribution_main.sieve_decay_power; positivity
  have order_le_one : o₁ sc ≤ 1 := by
    unfold o₁ zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num)
  have sc_le_sqrt : o₁ sc ≤ Real.sqrt (o₁ sc) := by
    have h1 := Real.sqrt_le_sqrt order_le_one
    rw [Real.sqrt_one] at h1
    calc o₁ sc = Real.sqrt (o₁ sc) * Real.sqrt (o₁ sc) := (Real.mul_self_sqrt h_o_nonneg_3).symm
      _ ≤ Real.sqrt (o₁ sc) * 1 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = Real.sqrt (o₁ sc) := mul_one _
  have habs : 300 * sc.T⁻¹ ≤ o₁ sc := o_one_lower_bound_admissible_function_sieve hT le_rfl
  have h_delta_nonneg_2 : 0 ≤ sc.T⁻¹ := by positivity
  have h_smooth_scale_invariant : (t : ℝ)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ valuation_subring_integral ht
  have h_inv_nonneg_3 : 0 ≤ (t : ℝ)⁻¹ := by positivity
  have h_norm_sq_nonneg : (t : ℝ) * (t : ℝ)⁻¹ = 1 := mul_inv_cancel₀ height_of_finite_family_nonneg.ne'
  have h_le_submodule : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by positivity) coordinate_satisfies_H) h_m_le_z
  have root_le_t : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_card_le_t : (Fintype.card σ : ℝ) ≤ sc.T := h_le_submodule.trans root_le_t
  have h_sqrt_card_mul_s2_le_one : Real.sqrt (Fintype.card σ : ℝ) * s2 ≤ 1 := by
    have h1 : (Real.sqrt (Fintype.card σ : ℝ) * s2) ^ 2 ≤ 1 := by
      rw [mul_pow, sqrt_sq_card, h_s2_sq_eq, ← div_eq_mul_inv, div_le_one valuation_subring_integral]; exact h_card_le_t
    by_contra hc
    push_neg at hc
    have h2 := mul_lt_mul'' hc hc zero_le_one zero_le_one
    rw [sq] at h1
    linarith
  have card_t_inv_bound : (Fintype.card σ : ℝ) * sc.T⁻¹ ≤ Real.sqrt (Fintype.card σ : ℝ) * s2 := by
    have h1 : (Fintype.card σ : ℝ) * sc.T⁻¹ = (Real.sqrt (Fintype.card σ : ℝ) * s2) ^ 2 := by
      rw [mul_pow, sqrt_sq_card, h_s2_sq_eq]
    rw [h1, sq]
    exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) h_s2_nonneg) h_sqrt_card_mul_s2_le_one
  have h_exists_element := sqrt_norm_bounds.varpi_le_two_sqrt_varpi hH.U36_one_plus_U_bound hH.quadratic_form_eq hH.weight_nonneg_x
  have hPl := sqrt_norm_bounds.card_pl_le_half_card_sigma e
  have h_ramification_2 : Real.sqrt (2 * Fintype.card Pl : ℝ) ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_le_sqrt hPl

  have sqrt_norm_bound_fn := fun v => sqrt_norm_bounds.norm_bound_via_sqrt_expression hH ht h_m_ge_one ho hδr s X₀ h_x_nonneg shifted_argument h_extra_34 v
  have h_alg_indep_apply := hH.nodes ⟨0, transition_matrix_existence⟩
  set wi : ℤ := ν ⟨0, transition_matrix_existence⟩ with hwi
  have h_weight_eq_one : 0 ≤ wi := by have := h_alg_indep_apply.1; omega
  have wi_le_hn_2 : (wi : ℝ) ≤ Hn := h_alg_indep_apply.2
  have hn_ge_one : (1 : ℝ) ≤ Hn := le_trans (by exact_mod_cast h_alg_indep_apply.1) wi_le_hn_2
  have h_bound_65 : weight_nonvanishing_condition_admissible_function_sieve a ν Hn wi := ⟨h_weight_eq_one, wi_le_hn_2, fun v => existence_special_eigenvector _ v⟩
  have norm_le_one_2 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ analytic_approx) h_infimum_bound_2.t_upper_bound
  have h_mem_t : h * sc.T ≤ sc.G :=
    le_trans (le_self_pow₀ (one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx) (by omega)) h_infimum_bound_2.threshold_bound_5
  have h_ideal_gen_prop : sc.T ≤ sc.G := le_trans (le_mul_of_one_le_left valuation_subring_integral.le norm_le_one_2) h_mem_t
  have h_maps_to_set : h ≤ sc.G := le_trans (le_mul_of_one_le_right (by linarith) analytic_approx) h_mem_t
  have g_le_t : (t : ℝ) ≤ sc.G := hH.neighborhood_ordering_transitivity.trans h_maps_to_set
  have h_g_le_iterate : (10 : ℝ) ≤ sc.G :=
    le_trans (le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 5000 ≠ 0)) hT.1) h_ideal_gen_prop
  have field_descent_to_valuation : (1000 : ℝ) ≤ sc.G ^ 3 := by
    calc (1000 : ℝ) = 10 ^ 3 := by norm_num
      _ ≤ sc.G ^ 3 := pow_le_pow_left₀ (by norm_num) h_g_le_iterate 3
  have implication_chain_2 : 1000 * sc.G ^ 2 ≤ sc.G ^ 5 := by
    have : sc.G ^ 5 = sc.G ^ 2 * sc.G ^ 3 := by ring
    rw [this, mul_comm (1000 : ℝ)]; exact mul_le_mul_of_nonneg_left field_descent_to_valuation (sq_nonneg _)
  set R'' : ℕ := ⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 with hR''
  have h_finite_family_nonneg : 0 ≤ (t : ℝ) * sc.G ^ 5 := by positivity
  have h_t_bound_2 : (t : ℝ) * sc.G ^ 5 + 2 ≤ R'' := by
    rw [hR'']; push_cast; linarith [Nat.le_ceil ((t : ℝ) * sc.G ^ 5)]
  have h_rpp_bound : (R'' : ℝ) ≤ t * sc.G ^ 5 + 3 := by
    rw [hR'']; push_cast; linarith [Nat.ceil_lt_add_one h_finite_family_nonneg]
  have h_rpp_le_g_pow7 : (R'' : ℝ) ≤ sc.G ^ 7 := by
    have reduction_coordinate_height_dichotomy : (t : ℝ) * sc.G ^ 5 ≤ sc.G ^ 6 := by
      have := mul_le_mul_of_nonneg_right g_le_t (by positivity : (0 : ℝ) ≤ sc.G ^ 5)
      calc (t : ℝ) * sc.G ^ 5 ≤ sc.G * sc.G ^ 5 := this
        _ = sc.G ^ 6 := by ring
    have h_q_pow_le_t_2 : (1 : ℝ) ≤ sc.G ^ 6 := one_le_pow₀ (by linarith)
    have h7 : sc.G ^ 7 = sc.G * sc.G ^ 6 := by ring
    have z_sub_x_ne_zero : 10 * sc.G ^ 6 ≤ sc.G * sc.G ^ 6 := mul_le_mul_of_nonneg_right h_g_le_iterate (by positivity)
    linarith
  have h_pow_le_ratio_2 : sc.G ^ 5 ≤ (R'' : ℝ) / t := by
    rw [le_div_iff₀ height_of_finite_family_nonneg]; linarith
  have h_log_t_ge_three : (3 : ℝ) ≤ Real.log sc.T := by
    have h1 := Real.log_le_log (by positivity) hT.1
    rw [Real.log_pow] at h1
    have h2 : Real.log 2 ≤ Real.log 10 := Real.log_le_log (by norm_num) (by norm_num)
    have h3 := Real.log_two_gt_d9
    push_cast at h1
    linarith
  have theta_cubed_bound : (3 : ℝ) ≤ Θ := h_log_t_ge_three.trans h_infimum_bound_2.base_log_T_leq_log_hT
  have h_scaled_bound_le_threshold : Θ ≤ sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) h_infimum_bound_2.theta_power_bound_5
  have h_s_le_g_t : Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T :=
    (sqrt_norm_bounds.sqrt_le_self_sqrt_norm_bounds h_m_ge_one).trans h_card_le_t
  have h_sqrt_ge_one_4 : (1 : ℝ) ≤ (Fintype.card σ : ℝ) * z := one_le_mul_of_one_le_of_one_le h_m_ge_one coordinate_satisfies_H
  have h_sqrt_bound : Real.sqrt ((Fintype.card σ : ℝ) * z) ≤ sc.T :=
    (sqrt_norm_bounds.sqrt_le_self_sqrt_norm_bounds h_sqrt_ge_one_4).trans (h_m_le_z.trans root_le_t)
  have log_s1_nonneg_2 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have h_intro_14 : R ≤ Θ * Real.sqrt (Fintype.card σ : ℝ) := by
    rwa [div_le_iff₀ (by linarith)] at h_poly_eval_zero_2
  have h_det_norm_lower_bound : R + 200 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 6 ≤ sc.G ^ 5 := by
    have a1 : Θ * Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T * sc.T :=
      mul_le_mul h_scaled_bound_le_threshold h_s_le_g_t (Real.sqrt_nonneg _) valuation_subring_integral.le
    have a2 : Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ ≤ sc.T * sc.T :=
      mul_le_mul h_sqrt_bound (h_coord_result.trans h_scaled_bound_le_threshold) log_s1_nonneg_2 valuation_subring_integral.le
    have a3 : sc.T * sc.T ≤ sc.G ^ 2 := by rw [sq]; exact mul_le_mul h_ideal_gen_prop h_ideal_gen_prop valuation_subring_integral.le (by linarith)
    have a_le_t_minus_invR_times_J_with_Q : (1 : ℝ) ≤ sc.G ^ 2 := one_le_pow₀ (by linarith)
    linarith
  have r_le_r_double_prime : (R' : ℝ) ≤ R'' := by
    have := mul_le_mul_of_nonneg_left h_det_norm_lower_bound height_of_finite_family_nonneg.le
    linarith
  have degree_upper_bound : R' ≤ R'' := by exact_mod_cast r_le_r_double_prime

  have option_equiv_eq : R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ ≤ (R' : ℝ) / t := by
    rw [le_div_iff₀ height_of_finite_family_nonneg]; linarith
  have hyR : ∀ v, approximable_by_ball (e.x_implies_M (ν v) s.y) ((R' : ℝ) / t) (o + 3 * radius_val) := fun v =>
    spectral_character_approximation.main_sieve_estimate.monotone_approximability_radius.bounded_coeff_monotone_increasing (predicate_implies_scaled_inequality_component_bounds (embedding_preserves_admissible_function_sieve e (ν v) h_r_le_r_prime (fun α => (hqz α).2.1) coordinate_satisfies_H bounded_lie_approx hRS h_last_hyp_2 s.rat)) option_equiv_eq
  set o' : ℝ := o + 3 * radius_val + (Fintype.card σ + 3) / sc.T with ho'
  have h_bound_shift : o + 3 * radius_val ≤ o' := by rw [ho']; have : 0 ≤ ((Fintype.card σ : ℝ) + 3) / sc.T := by positivity
                                                     linarith
  have h_s1_nonneg : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) h_r_le_r_prime.h_height_lower_bound_2
  have h_delta_nonneg_3 : 0 ≤ radius_val := le_trans (by positivity) h_r_le_r_prime.delta_lower_bound
  have h_card_ratio : ((Fintype.card σ : ℝ) + 3) / sc.T ≤ o' := by rw [ho']; linarith
  have hy : ∀ v, approximable_by_ball (e.x_implies_M (ν v) s.y) ((R' : ℝ) / t) o' := fun v => sqrt_norm_bounds.upper_monotone (hyR v) h_bound_shift
  have all_evals_vanish_3 : sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1 ≤ (R'' : ℝ) / t := by
    have choice_2_aI1_n1_le_k0_2T : sc.G * Fintype.card σ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_left (h_card_le_t.trans h_ideal_gen_prop) (by linarith)
    have choice_a_n1_bound : Real.sqrt (Fintype.card σ) * Real.log sc.T ≤ sc.G * sc.G :=
      mul_le_mul (h_s_le_g_t.trans h_ideal_gen_prop) ((by linarith [Real.log_le_sub_one_of_pos valuation_subring_integral] : Real.log sc.T ≤ sc.T).trans h_ideal_gen_prop)
        h_log_nonneg_30 (by linarith)
    have a_le_t_minus_invR_times_J_with_Q : (1 : ℝ) ≤ sc.G ^ 2 := one_le_pow₀ (by linarith)
    linarith
  have hy' : ∀ v, approximable_by_ball (e.x_implies_M (ν v) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction)) ((R'' : ℝ) / t) o' := fun v =>
    sqrt_norm_bounds.upper_monotone (spectral_character_approximation.main_sieve_estimate.monotone_approximability_radius.bounded_coeff_monotone_increasing (embedding_satisfies e s.ζ s.good (ν v) hT h_le_submodule) all_evals_vanish_3) h_card_ratio
  obtain ⟨X, hX, -⟩ := exists_independent_rename (Box (e.rescale_modulus a q)) h_x_nonneg.1
  have struct_factor_bound_def := distance_bound_under_embedding hH.inj hH.field_holds_lipschitz_homomorphism_fiber_function wi transition_matrix_existence h_bound_65.2.2 t_ne_zero degree_upper_bound hy hy' s.Z_satisfies_relation X hX
  have hcell : ∀ α, ∃ ζ : structure_with_cell_distance_bound w sc (e.rescale_modulus a q α) ((construct_energy_bound e h η lam A f α).iterative_join h η), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := by
    intro α
    refine (hSup _ (constructed_energy_bound_satisfies_parameter_constraints hH α)).2 (e.rescale_modulus a q α) ?_ ?_
    · have := (hqz α).1
      have : 0 ≤ (c : ℝ) * Real.log sc.T := by positivity
      linarith
    · have h1 := (hqz α).2.2
      have h2 := neg_log_finite_place α
      have h3 : 0 ≤ Real.log (q α) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
      have h4 : 0 ≤ Real.log Hn := Real.log_nonneg hn_ge_one
      have h5 : 0 ≤ (c : ℝ) * Real.log sc.T := by positivity
      linarith
  choose ζ' hζ' using hcell
  have h_is_integral_16 : (nat_seq_to_real_seq : ℝ) + 1 ≤ c := by exact_mod_cast (by omega : nat_seq_to_real_seq + 1 ≤ c)
  have h_log_bound_120 : (nat_seq_to_real_seq : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by linarith) h_log_nonneg_30
  have h_q_bound_3 : ∀ α, zc + nat_seq_to_real_seq * Real.log sc.T ≤ Real.log (q α) ∧ zc + nat_seq_to_real_seq * Real.log sc.T ≤ Real.log (e.rescale_modulus a q α) ∧
      Real.log (q α) ≤ z ∧ Real.log (e.rescale_modulus a q α) ≤ z := by
    intro α
    have zero_character_bounded_denominator : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have semiconj_map_pos : (0 : ℝ) < e.rescale_modulus a q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hqa : Real.log (e.rescale_modulus a q α) ≤ Real.log 2 + Real.log (q α) := by
      rw [← Real.log_mul (by norm_num) zero_character_bounded_denominator.ne']
      exact Real.log_le_log semiconj_map_pos (by exact_mod_cast sqrt_norm_bounds.eval_bound_by_two_times_degree_sqrt_norm_bounds e hH.a_prime_bound q α)
    have linear_le_tower : Real.log 2 ≤ Real.log sc.T := by linarith [Real.log_two_lt_d9, h_log_t_ge_three]
    have h1 := (hqz α).1
    have h2 : ((nat_seq_to_real_seq : ℝ) + 1) * Real.log sc.T ≤ c * Real.log sc.T := mul_le_mul_of_nonneg_right h_is_integral_16 h_log_nonneg_30
    exact ⟨by linarith, by linarith, (hqz α).2.1, (hqz α).2.2⟩
  have h_log_upper_bound_5 : ∀ α, ((m : ℝ) + 1) * Real.log 5 + nat_seq_to_real_seq * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + nat_seq_to_real_seq * Real.log sc.T ≤ Real.log (e.rescale_modulus a q α) := fun α =>
    ⟨by linarith [(six_fifths_q_le_pow5 α).1], by linarith [(six_fifths_q_le_pow5 α).2]⟩
  have h_theta_log_bound : ∀ α, 20 * Θ + nat_seq_to_real_seq * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn := fun α => by
    linarith [neg_log_finite_place α]
  have pow_le_t : sc.T ^ nat_seq_to_real_seq ≤ (t : ℝ) := le_trans (pow_le_pow_right₀ analytic_approx (by omega)) h_tendsto_2
  have aux_hypothesis_2 : filter_condition_structure nat_seq_to_real_seq Θ sc h η (Fintype.card σ) := filter_condition_structure.mono (by omega) h_infimum_bound_2
  have hId := hI hH aux_hypothesis_2 pow_le_t h_m_le_theta hSup h_bound_65 h_t_bound_2 h_rpp_le_g_pow7 h_q_bound_3 h_m_le_z hlo tail_in_u h_log_upper_bound_5 h_fiber_data h_theta_log_bound hU hM1 s.ζ ζ' s.good hζ' X hX

  have term_vyzblb : global_zeta_properties.sum_st_diagonal sc.n (approx_bound_fn h η (construct_energy_bound e h η lam A f)) =
      ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n ((construct_energy_bound e h η lam A f α).iterative_join h η) ((construct_energy_bound e h η lam A f α).iterative_join h η) := rfl
  have sqrt_sum_bound_2 : Real.sqrt (global_zeta_properties.sum_st_diagonal sc.n (approx_bound_fn h η (construct_energy_bound e h η lam A f))) ≤
      norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).Y X) + Real.sqrt (Fintype.card σ : ℝ) * s2 := by
    have h1 := (abs_le.1 (sqrt_norm_bounds.squared_norm_minus_sum_bound hζ' hX)).1
    apply sqrt_norm_bounds.sqrt_le_add_r (norm_nonneg_normed_cone_structure_3 _) (by positivity)
    rw [mul_pow, sqrt_sq_card, h_s2_sq_eq, term_vyzblb]
    have : (Fintype.card σ : ℝ) * (1 / sc.T) = Fintype.card σ * sc.T⁻¹ := by ring
    linarith
  set pt : ℤ × ℤ := ((a : ℤ) * wi + 1, (a : ℤ)) with pt_def
  have imaginary_part_inequality : 1 ≤ a := hH.field_holds_lipschitz_homomorphism_fiber_function.1
  have h_height_bound_15 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h0
    have h1 : ((a : ℤ) : ℚ) = 0 := by simpa [pt_def] using congrArg Prod.snd h0
    have h2 : (a : ℤ) = 0 := by exact_mod_cast h1
    omega
  have h_intro_8 : norm_from_origin ((e.box_shift_injective_family hH.inj wi t R' hH.field_holds_lipschitz_homomorphism_fiber_function s.y).Y X) ≤
      norm_from_origin ((to_multilinear_map hH.inj pt t R' (fun v => e.x_implies_M (ν v) s.y)).Y fun o => e.ex a wi (X o)) + Real.sqrt (2 * Fintype.card Pl) * ϖ :=
    spectral_character_approximation.canonical_submodule_pair.box_projection_counting.box_counting_bound hH.field_holds_lipschitz_homomorphism_fiber_function hH.a_prime_bound h_weight_eq_one wi_le_hn_2 hn_ge_one hH.U36_one_plus_U_bound hH.distance_p1X_2L hH.quadratic_form_eq
    hH.weight_nonneg_x hH.inj t R' s.y X hX
  have h_generic := y_image_constant (to_multilinear_map hH.inj pt t R' (fun v => e.x_implies_M (ν v) s.y)) (fun o => e.ex a wi (X o)) X₀
    (composition_preserves_property_predicate_height_bounds (e.box_lifting_is_valid hH.field_holds_lipschitz_homomorphism_fiber_function wi) X hX) h_x_nonneg
  have h_hom_bound : ((k : ℝ) * t) * norm_from_origin ((to_multilinear_map hH.inj pt t R' (fun v => e.x_implies_M (ν v) s.y)).Y X₀) ≤
      norm_from_origin ((construct_approximating_family hH.inj t R' (fun v => e.x_implies_M (ν v) s.y) X₀).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))) := by
    change ((k : ℝ) * t) * norm_from_origin (((k : ℝ≥0) * t)⁻¹ •
      ((construct_approximating_family hH.inj t R' (fun v => e.x_implies_M (ν v) s.y) X₀).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))).is_rat_of) ≤ _
    rw [norm_smul_nnreal]
    have theorem_implies : ((k : ℝ) * t) ≠ 0 := by positivity
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ theorem_implies, one_mul]
    exact step_function_structure_entropy_decomposition_determinant.le_R (submodule_index_one w.A) _
  have log_height_bound : ∀ v, dist (shifted_argument v) (matrix_step_filtration_foundations.trunc_id_of_bounded R' (t • (e.x_implies_M (ν v) s.y).Y X₀)) ≤ 3 * (t * (o + 3 * radius_val)) + 5 := by
    intro v
    obtain ⟨u, hu, hdu⟩ := hyR v X₀ h_x_nonneg
    have h1 := spectral_character_approximation.scaled_lattice_approximation.truncation_vanishing_and_scaled_approximation.dist_scaled_approx_bound t_ne_zero hu hdu
    have h2 := h_extra_34 v
    linarith [dist_triangle (shifted_argument v) (t • (e.x_implies_M (ν v) s.y).Y X₀) (matrix_step_filtration_foundations.trunc_id_of_bounded R' (t • (e.x_implies_M (ν v) s.y).Y X₀))]
  have hdist : dist ((mk_configured_data hH.inj shifted_argument R' hzI).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ)))
      ((construct_approximating_family hH.inj t R' (fun v => e.x_implies_M (ν v) s.y) X₀).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))) ≤
      ∑ v, dist (shifted_argument v) (matrix_step_filtration_foundations.trunc_id_of_bounded R' (t • (e.x_implies_M (ν v) s.y).Y X₀)) :=
    matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances (mk_configured_data hH.inj shifted_argument R' hzI) (construct_approximating_family hH.inj t R' (fun v => e.x_implies_M (ν v) s.y) X₀) rfl _ h_height_bound_15
  have hsum : ∑ v, dist (shifted_argument v) (matrix_step_filtration_foundations.trunc_id_of_bounded R' (t • (e.x_implies_M (ν v) s.y).Y X₀)) ≤ k * (3 * (t * (o + 3 * radius_val)) + 5) := by
    refine (Finset.sum_le_sum fun v _ => log_height_bound v).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfeq : norm_from_origin ((mk_configured_data hH.inj shifted_argument R' hzI).mk_step_function_data.support_pair ((1 : ℚ), 0)) =
      norm_from_origin ((mk_configured_data hH.inj shifted_argument R' hzI).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))) := by
    rw [(mk_configured_data hH.inj shifted_argument R' hzI).mk_step_function_data.norm_of_nonzero_pair_eq_sqrt (p := ((1 : ℚ), 0)) (by simp),
      (mk_configured_data hH.inj shifted_argument R' hzI).mk_step_function_data.norm_of_nonzero_pair_eq_sqrt (p := ((pt.1 : ℚ), (pt.2 : ℚ))) h_height_bound_15]
  have last_component_7 := sqrt_norm_bounds.norm_le_norm_add_dist ((construct_approximating_family hH.inj t R' (fun v => e.x_implies_M (ν v) s.y) X₀).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ)))
    ((mk_configured_data hH.inj shifted_argument R' hzI).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ)))
  rw [dist_comm] at last_component_7
  have hc1 := sqrt_norm_bounds.norm_le_norm_add_dist ((e.box_shift_injective_family hH.inj wi t R'' hH.field_holds_lipschitz_homomorphism_fiber_function (approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction)).Y X)
    ((e.box_shift_injective_family hH.inj wi t R' hH.field_holds_lipschitz_homomorphism_fiber_function s.y).Y X)
  rw [dist_comm] at hc1
  have norm_inv_two_complex_le_one := sqrt_norm_bounds.norm_le_norm_add_dist ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction).Y X)
    ((e.box_shift_injective_family hH.inj wi t R'' hH.field_holds_lipschitz_homomorphism_fiber_function (approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction)).Y X)
  rw [dist_comm] at norm_inv_two_complex_le_one

  have h_log_height_nonneg_2 : 0 ≤ (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) * Real.sqrt (Fintype.card σ : ℝ) := by
    have : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg hH.h_eta_pos_4.le _
    positivity
  have h_sqrt_nonneg_10 := Real.sqrt_nonneg (Fintype.card σ : ℝ)
  have f1 : Real.sqrt (2 * Fintype.card Pl) * ϖ ≤ Real.sqrt (Fintype.card σ : ℝ) * ϖ :=
    mul_le_mul_of_nonneg_right h_ramification_2 hH.weight_nonneg_x
  have f2 : Real.sqrt (Fintype.card σ : ℝ) * ϖ ≤ Real.sqrt (Fintype.card σ : ℝ) * (2 * Real.sqrt ϖ) :=
    mul_le_mul_of_nonneg_left h_exists_element h_sqrt_nonneg_10
  have main_result_implication_chain_main_implication_chains : sc.T⁻¹ ≤ (Fintype.card σ : ℝ) * sc.T⁻¹ := le_mul_of_one_le_left h_delta_nonneg_2 h_m_ge_one
  have swap_first_second_components : ((Fintype.card σ : ℝ) + 3) / sc.T = (Fintype.card σ : ℝ) * sc.T⁻¹ + 3 * sc.T⁻¹ := by
    rw [div_eq_mul_inv]; ring
  have pair_four_eq_and : Real.sqrt (Fintype.card σ : ℝ) * s2 ≤ Real.sqrt (Fintype.card σ : ℝ) * (o₁ sc / 100) :=
    mul_le_mul_of_nonneg_left (by linarith) h_sqrt_nonneg_10
  have pair_five_eq_ex : Real.sqrt (Fintype.card σ : ℝ) * o₁ sc ≤ Real.sqrt (Fintype.card σ : ℝ) * Real.sqrt (o₁ sc) :=
    mul_le_mul_of_nonneg_left sc_le_sqrt h_sqrt_nonneg_10
  have G_property_6 : Real.sqrt (o₁ sc) ≤ Real.sqrt (Fintype.card σ : ℝ) * Real.sqrt (o₁ sc) :=
    le_mul_of_one_le_left (Real.sqrt_nonneg _) b_mem_m
  have G_property_7 : 0 ≤ Real.sqrt (Fintype.card σ : ℝ) * η ^ (1 / 4 : ℝ) :=
    mul_nonneg h_sqrt_nonneg_10 (Real.rpow_nonneg hH.h_eta_pos_4.le _)
  have h_third_3 : (1 : ℝ) ≤ Θ ^ nat_seq_to_real_seq := one_le_pow₀ (by linarith)
  have g_satisfies_property_8 : Θ ^ nat_seq_to_real_seq + 2 ≤ Θ ^ (nat_seq_to_real_seq + 2) := by
    have h_100_le_pow9 : 9 ≤ Θ ^ 2 := by have := mul_le_mul theta_cubed_bound theta_cubed_bound (by norm_num) (by linarith); rw [sq]; linarith
    have := mul_le_mul_of_nonneg_left h_100_le_pow9 (by linarith : (0 : ℝ) ≤ Θ ^ nat_seq_to_real_seq)
    rw [pow_add]; linarith
  have g_satisfies_property_9 := mul_le_mul_of_nonneg_right g_satisfies_property_8 h_log_height_nonneg_2
  have pair_product_some_none_is_coord : (10 : ℝ) / t = 10 * (t : ℝ)⁻¹ := div_eq_mul_inv _ _
  have h_copy := struct_factor_bound_def
  have hId' := hId
  have hC : Real.sqrt (global_zeta_properties.sum_st_diagonal sc.n (approx_bound_fn h η (construct_energy_bound e h η lam A f))) -
      (ε + Θ ^ (nat_seq_to_real_seq + 2) * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc))) * Real.sqrt (Fintype.card σ : ℝ) ≤
      norm_from_origin ((to_multilinear_map hH.inj pt t R' (fun v => e.x_implies_M (ν v) s.y)).Y X₀) - (3 * (o + 3 * radius_val) + 5 * (t : ℝ)⁻¹) := by
    rw [ho'] at h_copy
    rw [pair_product_some_none_is_coord] at h_copy
    rw [swap_first_second_components] at h_copy
    linarith only [sqrt_sum_bound_2, norm_inv_two_complex_le_one, hId', hc1, h_copy, h_intro_8, h_generic, f1, f2, main_result_implication_chain_main_implication_chains, card_t_inv_bound, pair_four_eq_and, pair_five_eq_ex, G_property_6, G_property_7, g_satisfies_property_9, ho, hδr, h_smooth_scale_invariant,
      habs, lam_ge_hundred, sc_le_sqrt, h_delta_nonneg_2, h_s2_nonneg, h_o_nonneg_3]
  have h_lam_nonneg : 0 ≤ lam := by rw [hH.log_sum_expansion]; positivity
  have hfin := mul_le_mul_of_nonneg_left hC h_lam_nonneg
  have h_l_ne_one : ∀ N : ℝ, lam * N = (k : ℝ) * t * N := fun N => by rw [hH.log_sum_expansion]
  have l_ne_one := h_l_ne_one (norm_from_origin ((to_multilinear_map hH.inj pt t R' (fun v => e.x_implies_M (ν v) s.y)).Y X₀))
  have linear_le_tower : lam * (3 * (o + 3 * radius_val) + 5 * (t : ℝ)⁻¹) = (k : ℝ) * (3 * (t * (o + 3 * radius_val)) + 5) := by
    rw [hH.log_sum_expansion]; linear_combination (5 * (k : ℝ)) * h_norm_sq_nonneg
  refine ⟨sqrt_norm_bound_fn, ?_⟩
  linarith only [hfin, l_ne_one, linear_le_tower, hfeq, last_component_7, hdist, hsum, h_hom_bound]

end spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results
