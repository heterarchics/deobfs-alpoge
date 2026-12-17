module

public import Proofs.zeta_approximation_bundle
public import Proofs.spectral_frame_parameters
public import Proofs.lwe_rounding_error
public import Proofs.zeta_approximation_sieve
public import Proofs.sieve_predicate_ops
public import Proofs.product_reindexing_sieve
public import Proofs.smooth_majorant_sieve
public import Proofs.admissible_function_sieve
public import Proofs.upper_bound_rat_estimate
public import Proofs.sieve_constant_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.sieve_iteration_core.sieve_iteration_step_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.sieve_construction_estimates

set_option maxHeartbeats 800000 in
theorem sieve_iteration_step (hH : uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
      [Nonempty τ] (M N e : ℕ) (P : τ → grid_function_type) (U : ℝ),
    iterative_zeta_approximation_assembly.main_hypothesis_bundle_iterative_zeta_approximation_assembly ce c Θ B x sc h η n m τ M N e P (fun _ => e) U →
    ∀ {D R o ε δ : ℝ}, 0 ≤ D → N * D ≤ h * sc.T → 0 ≤ R → R ≤ Θ ^ 2 → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) →
      0 ≤ ε → ε ≤ 1 → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ s : approximation_data_admissible_function_sieve w sc h η P (fun _ => 2 ^ e) D R o ε,
      zmod_equidistribution_main.lwe_rounding_error_bound sc (fun α => (P α).iterative_join h η) s.y (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) δ →
    ∃ s' : approximation_data_admissible_function_sieve w sc h η (fun p : Fin N × τ => P p.2) (fun _ => 2 ^ e) (N * D + h) (Θ ^ 5 * Real.sqrt N)
        (Real.sqrt N * o + 1 / sc.T) (ε + o₁ sc),
      s'.y = lift_box_to_sum N s.y ∧
      zmod_equidistribution_main.lwe_rounding_error_bound sc (fun p : Fin N × τ => (P p.2).iterative_join h η) s'.y (3 * sc.n * Real.log sc.Y)
        (U - 20 * Real.log sc.T) (δ + o₁ sc) := by
  obtain ⟨cm, filter_construction_sieve_constructions_2⟩ := canonical_submodule_pair.existence_of_enlarged_system
  obtain ⟨zeta_assembly_result, group_local_satisfiability⟩ := iterative_zeta_approximation_assembly.main_assembly_theorem_iterative_zeta_approximation_assembly 0
  obtain ⟨h_sieve_result_5, transcendence_flatness_framework⟩ := canonical_submodule_pair.theorem_sieve_with_fixed_prime_5 hH
  refine ⟨max (max zeta_assembly_result h_sieve_result_5) cm, fun ce hce => ?_⟩
  obtain ⟨nat_matrix_to_real, h_matrix_satisfiability⟩ := group_local_satisfiability ce ((le_max_left _ _).trans ((le_max_left _ _).trans hce))
  obtain ⟨cS, h_flatness⟩ := transcendence_flatness_framework ce ((le_max_right _ _).trans ((le_max_left _ _).trans hce))
  have coeff_nonzero_bound : cm ≤ ce := (le_max_right _ _).trans hce
  refine ⟨max (max nat_matrix_to_real cS) (1000 * (cm + 200)), fun c hc => ?_⟩
  have hcR : nat_matrix_to_real ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have imag_lower_bound : cS ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have h_alg_map_in_e : 1000 * (cm + 200) ≤ c := (le_max_right _ _).trans hc
  intro Θ B x w sc h η n m τ _ _ _ M N e P U hN D R o ε δ hD0 h_nonneg_product_15 r_nonneg h_poly_eval_zero_2 h_o_nonneg h_bound_127 hε0 epsilon_minus_one_mem h_delta_nonneg_3 hU s h_threshold_bound_9
  have hst := hN.step
  have orthogonal_bracket_yields_scalar := hN.transcendental_adjoin_dedekind_finite
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := hst.ge
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := by linarith
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have eta_pow_eq_scale : 0 < η := hst.coeff_at_shifted_index
  have h_bound_117 : η ≤ 1 / 10000 := hst.eta_le_s_neg_three
  have aw_sq_bound : sc.T ^ 7 ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx (by omega)
  have hh : sc.T ^ c ≤ h := orthogonal_bracket_yields_scalar.t_pow_le_h
  have t_pow_seventeen_bound : sc.T ≤ sc.T ^ 7 := by
    calc sc.T = sc.T ^ 1 := (pow_one _).symm
      _ ≤ sc.T ^ 7 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have norm_le_one_2 : 1 ≤ h := by linarith
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := by linarith
  have h_witness_24 : sc.T ≤ h * sc.T := by nlinarith
  have h_le_h_times_sc : h ≤ h * sc.T := by nlinarith
  have one_le_ht : 1 ≤ h * sc.T := by linarith
  have sc_t_le_h : 0 < h * sc.T := by linarith
  have l_pos : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have h_log_le_log_2 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log valuation_subring_integral h_witness_24
  have log_bound_43 : Real.log (h * sc.T) ≤ Θ := hst.hT
  have h_log_neg_2 : Real.log sc.T ≤ Θ := h_log_le_log_2.trans log_bound_43
  have h_pow_le_pow_33 : h * sc.T ≤ (h * sc.T) ^ c := by
    calc h * sc.T = (h * sc.T) ^ 1 := (pow_one _).symm
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ one_le_ht (by omega)
  have hTY : sc.T ≤ sc.Y := by
    have h1 := orthogonal_bracket_yields_scalar.lower_endpoint_bound
    have h2 := sieve_parameter_context.lo_bounded_by_Y sc
    linarith
  have log_height_nonneg : 0 < sc.Y := by linarith
  have h_log_lower_2 : 2 ≤ Real.log sc.T := by
    have he : Real.exp 2 ≤ sc.T := by
      have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h1 := Real.exp_one_lt_d9
      have h0 := Real.exp_pos 1
      rw [e2]
      nlinarith
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 2) he
  have h_log_bound_70 : 2 ≤ Real.log sc.Y := h_log_lower_2.trans (Real.log_le_log valuation_subring_integral hTY)
  have hnn : sc.n = n := hN.n_eq
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hst.h_threshold_8
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := by linarith
  have hm : m ≤ sc.n := by
    have h1 : (m : ℝ) ≤ n := hN.m_leq_D_n
    rw [hnn]; exact_mod_cast h1
  have hm' : (m : ℝ) ≤ sc.n := by exact_mod_cast hm
  have log_norm_sub_log_two : (c : ℝ) * Real.log (h * sc.T) ≤ sc.n := by rw [hnn]; exact hN.log_bound_9
  have h_inv_in_s : (cS : ℝ) ≤ c := by exact_mod_cast imag_lower_bound
  have support_bound_2 : (cS : ℝ) * Real.log sc.T ≤ c * Real.log (h * sc.T) :=
    mul_le_mul h_inv_in_s h_log_le_log_2 l_pos (Nat.cast_nonneg c)
  have h_sep : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hst.param_b_n_k_product
  have h_n_times_two_le : (sc.n : ℝ) * 2 ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h_log_bound_70 quadratic_form_real_part_nonnegativity
  have hV : Θ ^ (cm + 200) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ (cm + 200)) ^ (1000 : ℕ) ≤ sc.T := by
      rw [← pow_mul, mul_comm]
      exact (pow_le_pow_right₀ h_defect_lower_bound h_alg_map_in_e).trans hst.pow_le
    have h2 := Real.rpow_le_rpow (pow_nonneg (pow_nonneg h_cast_nonneg_4 _) _) h1
      (by positivity : (0 : ℝ) ≤ ((1000 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (pow_nonneg h_cast_nonneg_4 _) (by norm_num)] at h2
    have e : ((1000 : ℕ) : ℝ)⁻¹ = (1 / 1000 : ℝ) := by norm_num
    rwa [e] at h2
  have hsq : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt valuation_subring_integral.le
  have h_nonzero_action : (10 : ℝ) ≤ Real.sqrt sc.T := by nlinarith [Real.sqrt_nonneg sc.T]
  have hTs : sc.T ^ (1 / 1000 : ℝ) ≤ Real.sqrt sc.T := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_witness_7 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 4 := by
    have h4 := mul_le_mul_of_nonneg_left h_nonzero_action (Real.sqrt_nonneg sc.T)
    linarith
  have mf_height_exponent_bound : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have theta_cubed_bound : 10000 * Θ ≤ Θ ^ 3 := by
    have := mul_le_mul_of_nonneg_left mf_height_exponent_bound h_cast_nonneg_4
    linarith
  have h_sq_le_cube_2 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
  have h_one_le_pow_2 : Θ ^ 3 ≤ Θ ^ (cm + 200) := pow_le_pow_right₀ h_defect_lower_bound (by omega)
  have h_det_norm_lower_bound : 10 * ((cm : ℝ) + 130) * Θ ≤ Θ ^ (cm + 200) := by
    have h1 : ((cm + 130 : ℕ) : ℝ) < (2 : ℝ) ^ (cm + 130) := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ (cm + 130) ≤ Θ ^ (cm + 130) := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h3 : Θ ^ (cm + 130) * Θ ^ 2 ≤ Θ ^ (cm + 200) := by
      rw [← pow_add]; exact pow_le_pow_right₀ h_defect_lower_bound (by omega)
    push_cast at h1
    have h4 : 10 * Θ ≤ Θ ^ 2 := by nlinarith
    have h5 := mul_le_mul (h1.le.trans h2) h4 (by linarith) (pow_nonneg h_cast_nonneg_4 _)
    linarith
  have cm_times_theta_nonneg : 0 ≤ (cm : ℝ) * Θ := mul_nonneg (Nat.cast_nonneg _) h_cast_nonneg_4
  have h_card_bound_44 : (Fintype.card τ : ℝ) ≤ 2 * Θ := hN.card_le
  have h_sigma_cond : (Fintype.card τ : ℝ) * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right h_card_bound_44 h_cast_nonneg_4
    have h2 := mul_le_mul_of_nonneg_left h_theta_ge_100 (sq_nonneg Θ)
    nlinarith [sq_nonneg Θ]
  have threshold_x : (Fintype.card τ : ℝ) * Θ ≤ sc.T := by linarith
  have hRT : R ≤ sc.T / 2 := by linarith
  have h_extra_12 : Θ ^ 25 ≤ (N : ℝ) := hN.n_at_least_eight
  have h_one_le_theta_sq : (1 : ℝ) ≤ Θ ^ 25 := one_le_pow₀ h_defect_lower_bound
  have hN1 : (1 : ℝ) ≤ N := h_one_le_theta_sq.trans h_extra_12
  have n_ge_one : 1 ≤ N := by exact_mod_cast hN1
  have h_meet_step : (N : ℝ) ≤ sc.T := hN.lattice_norm_exp_bound.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le analytic_approx (show (1 / 2000 : ℝ) ≤ 1 by norm_num))
  have r_sq_le_n : R ^ 2 ≤ N := by
    have h1 : R ^ 2 ≤ (Θ ^ 2) ^ 2 := pow_le_pow_left₀ r_nonneg h_poly_eval_zero_2 2
    have h2 : (Θ ^ 2) ^ 2 ≤ Θ ^ 25 := by rw [← pow_mul]; exact pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
    linarith
  have field_descent_to_polynomial : (10 : ℝ) ^ 10 ≤ sc.T ^ 5 := by
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ sc.T ^ 5 := pow_le_pow_left₀ (by norm_num) h_sc_lower_bound 5
  have h_t_pow_le_t_pow : sc.T ^ 5 ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx (by omega)
  have h_pow_ten_bound : (10 : ℝ) ^ 10 ≤ h * sc.T := by linarith
  have h_nd_bound : N * D ≤ (h * sc.T) ^ 2 / 10 ^ 10 := by
    rw [le_div_iff₀ (by norm_num)]
    have h1 := mul_le_mul_of_nonneg_left h_pow_ten_bound sc_t_le_h.le
    nlinarith
  have h_last_hyp_2 : D ≤ (h * sc.T) ^ 2 / 10 ^ 10 := (le_mul_of_one_le_left hD0 hN1).trans h_nd_bound
  have h_inv_eta_le_theta : η⁻¹ ≤ Θ := hst.eta
  have exp_nilpotent_intertiner : Real.exp η ≤ 101 / 100 := by
    have h1 := Real.add_one_le_exp (-η)
    have h2 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos η
    have h4 : Real.exp η * (-η + 1) ≤ Real.exp η * Real.exp (-η) :=
      mul_le_mul_of_nonneg_left h1 h3.le
    linarith [mul_le_mul_of_nonneg_right h_bound_117 h3.le]
  have h_log_bound_68 : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have h_log_nonneg_3 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have from_membership : ((subexponential_matrix.log_threshold_exponent η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    rw [subexponential_matrix.log_threshold_exponent]; exact Int.ceil_lt_add_one _
  have h_one_le_k : Real.log 1.8 / η ≤ ((subexponential_matrix.log_threshold_exponent η : ℤ) : ℝ) := by rw [subexponential_matrix.log_threshold_exponent]; exact Int.le_ceil _
  have h_eta_identity : ((subexponential_matrix.log_threshold_exponent η : ℤ) : ℝ) * η ≤ Real.log 1.8 + η := by
    have h1 := mul_lt_mul_of_pos_right from_membership eta_pow_eq_scale
    have e : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    linarith
  have h_k_pos : (0 : ℝ) < ((subexponential_matrix.log_threshold_exponent η : ℤ) : ℝ) := lt_of_lt_of_le (div_pos h_log_bound_68 eta_pow_eq_scale) h_one_le_k
  have h_witness_10 : (0 : ℤ) ≤ subexponential_matrix.log_threshold_exponent η := by
    have : (0 : ℤ) < subexponential_matrix.log_threshold_exponent η := by exact_mod_cast h_k_pos
    omega
  have h_exp_bound_26 : Real.exp (((subexponential_matrix.log_threshold_exponent η : ℤ) : ℝ) * η) ≤ 1.8 * (101 / 100) := by
    calc Real.exp (((subexponential_matrix.log_threshold_exponent η : ℤ) : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) :=
          Real.exp_le_exp.mpr h_eta_identity
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 1.8 * (101 / 100) := by linarith
  have h_k_le_card : ((subexponential_matrix.log_threshold_exponent η : ℤ) : ℝ) ≤ Θ + 1 := by
    have : Real.log 1.8 / η ≤ η⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr eta_pow_eq_scale.le) (by linarith)
    linarith
  obtain ⟨main_hypothesis_implies_conclusion_main_hypothesis_bundle, -, -, rat⟩ := h_matrix_satisfiability c hcR Θ B x w sc h η n m τ M N e P (fun _ => e) U height_bound_with_discriminant_height_and_lattice_definitions eta_pow_eq_scale (by linarith) hN
  have h_norm_bound_22 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5); linarith
  have log_five_nonneg : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hlo : ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by
    have h1 := mul_le_mul_of_nonneg_right hn2 (by linarith : (0 : ℝ) ≤ Real.log sc.Y)
    linarith
  have u_squared_lower : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_pow_le_pow_29 : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T / 4 := u_squared_lower.trans h_witness_7
  have sup := h_flatness c imag_lower_bound B x w sc h η m 0 (subexponential_matrix.log_threshold_exponent η) (3 * sc.n * Real.log sc.Y)
    (U - 10 * Real.log sc.T + 30 * Real.log sc.T) orthogonal_bracket_yields_scalar main_hypothesis_implies_conclusion_main_hypothesis_bundle eta_pow_eq_scale (by linarith) h_witness_10
    (by simp only [Int.cast_zero, sub_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact orthogonal_bracket_yields_scalar.h_inv_le_tau)
    (h_exp_bound_26.trans (by linarith))
    (by simp only [sub_zero]; linarith)
    hm hlo h_pow_le_pow_29
  obtain ⟨α₀⟩ := hN.nonempty
  have hE : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ (2 : ℝ) ^ e := hN.zeta_bound_3 α₀
  have log_e_eq_bx : 3 * (sc.n : ℝ) * Real.log sc.Y + c * Real.log (h * sc.T) ≤ e * Real.log 2 := by
    have h1 := Real.log_le_log (mul_pos (pow_pos log_height_nonneg _) (pow_pos sc_t_le_h _)) hE
    rw [Real.log_mul (pow_pos log_height_nonneg _).ne' (pow_pos sc_t_le_h _).ne'] at h1
    simp only [Real.log_pow] at h1
    push_cast at h1
    linarith
  have h_max_lt_chain : (m : ℝ) * Real.log 5 ≤ sc.n * 4 :=
    (mul_le_mul_of_nonneg_right hm' log_five_nonneg).trans (mul_le_mul_of_nonneg_left h_norm_bound_22 quadratic_form_real_part_nonnegativity)
  have linarith_step : (m : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by linarith
  have hlq : Real.log (((2 ^ e : ℕ)) : ℝ) = e * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hle : (e : ℝ) * Real.log 2 ≤ Θ := hN.h_log_bound_150
  have h_u_at_least_100 : sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U := hN.U_at_least_100
  have coroot_commutes_with_other_e : sc.e ≤ (sc.T ^ cm)⁻¹ := by
    rw [orthogonal_bracket_yields_scalar.minimal_poly_degree_equals_height]; exact inv_anti₀ (pow_pos valuation_subring_integral _) (pow_le_pow_right₀ analytic_approx coeff_nonzero_bound)
  have h_red : y_common_value s.y ≤ R + o + 1 := (rat_bound_upper_estimates.upper_bound_rat_bound_upper_estimates r_nonneg h_o_nonneg s.rat).trans (by linarith)
  have hσ1 : 1 ≤ Fintype.card τ := Fintype.card_pos
  have eighth_arg : 3 * sc.n * Real.log sc.Y + ((cm : ℝ) + 30) * Real.log sc.T ≤ U - 10 * Real.log sc.T := by
    have h1 := mul_le_mul_of_nonneg_left h_log_neg_2 (by positivity : (0 : ℝ) ≤ (cm : ℝ) + 40)
    linarith
  obtain ⟨s', h_sum_component_rat, hab⟩ := filter_construction_sieve_constructions_2 (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := 0)
    (k₁ := subexponential_matrix.log_threshold_exponent η) (lo := 3 * sc.n * Real.log sc.Y) (U := U - 10 * Real.log sc.T)
    (zc := (m : ℝ) * Real.log 5 + cS * Real.log sc.T) (z := Θ) (σ := τ) (P := P) (q := fun _ => 2 ^ e)
    (D := D) (R := R) (o := o) (ε := ε) (S := (h * sc.T) ^ 2) (S₁ := sc.T) (radius_val := 1 / sc.T) N
    (ν := R + o + 1) main_hypothesis_implies_conclusion_main_hypothesis_bundle coroot_commutes_with_other_e sup hN.encoding_cond
    (fun _ => by show _ ≤ Real.log (((2 ^ e : ℕ)) : ℝ); rw [hlq]; linarith)
    (fun _ => by show Real.log (((2 ^ e : ℕ)) : ℝ) ≤ Θ; rw [hlq]; exact hle) h_defect_lower_bound h_sigma_cond rat hRT threshold_x h_last_hyp_2
    (fun _ => by show Real.log (((2 ^ e : ℕ)) : ℝ) + _ ≤ _; rw [hlq]; linarith)
    eighth_arg (by linarith) u_squared_lower n_ge_one h_meet_step h_nd_bound r_sq_le_n (by linarith) hσ1 s h_red
  have hD' : (N : ℝ) * D + sc.T ^ 5 * Real.log ((h * sc.T) ^ 2) ≤ N * D + h := by
    have h1 : Real.log ((h * sc.T) ^ 2) ≤ 2 * sc.T := by
      rw [Real.log_pow]; push_cast; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg valuation_subring_integral.le 5)
    have h3 : sc.T ^ 5 * (2 * sc.T) ≤ sc.T ^ 7 := by
      have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ sc.T by linarith) (pow_nonneg valuation_subring_integral.le 6)
      linarith
    linarith
  have h_eq_image : o ≤ 1 := h_bound_127.trans (Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num))
  have hk : 10 * (R + o + 1 + o + 1) * Real.log sc.T ≤ Θ ^ 5 := by
    have h1 : R + o + 1 + o + 1 ≤ Θ ^ 2 + 4 := by linarith
    have h2 := mul_le_mul h1 h_log_neg_2 l_pos (by positivity)
    have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left mf_height_exponent_bound (pow_nonneg h_cast_nonneg_4 3)
    linarith
  have hR' : 10 * Real.sqrt N * (R + o + 1 + o + 1) * Real.log sc.T ≤ Θ ^ 5 * Real.sqrt N := by
    have := mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg (N : ℝ))
    linarith
  obtain ⟨s'', hs''⟩ := canonical_submodule_pair.approximation_data_admissible_function_sieve.mono hD' hR' le_rfl le_rfl s'
  have hab' := hab δ h_threshold_bound_9
  have C_eps_plus_T_pow_plus_r2_term_plus_exp : U - 10 * Real.log sc.T - 10 * Real.log sc.T = U - 20 * Real.log sc.T := by ring
  rw [C_eps_plus_T_pow_plus_r2_term_plus_exp] at hab'
  refine ⟨s'', by rw [hs'', h_sum_component_rat], ?_⟩
  rw [hs'']
  exact hab'

end spectral_character_approximation.sieve_construction_estimates.sieve_iteration_core.sieve_iteration_step_2
