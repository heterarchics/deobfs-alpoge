module
public import Proofs.diophantine_sieve_existence_2
public import Proofs.sieve_support_threshold
public import Proofs.root_monotonicity_diophantine
public import Proofs.sieve_existence_estimate
public import Proofs.sieve_hypothesis_bundle
public import Proofs.zeta_approximation_sieve
public import Proofs.admissible_function_sieve
public import Proofs.smooth_majorant_sieve
public import Proofs.predicate_height_bounds
public import Proofs.character_sum_smooth_bound
public import Proofs.bounded_index_compression_ratio
public import Proofs.rational_approx_bound_2
public import Proofs.logarithmic_bound_chain
public import Proofs.polynomial_parameter_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.bounded_index_compression

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence

open Classical

namespace crt_combining_and_approximation_framework

theorem decay_monotone_in_k {P : grid_function_type} {m : ℕ} {η : ℝ} (hη : 0 < η) {k₀ : ℤ} (hk₀ : k₀ ≤ 0)
    (h : P.valid_encoding_structure_conditional_midpoint_protocol m 0 (subexponential_matrix.log_threshold_exponent η)) : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ (log_two_over_eta_ceil η) := by
  unfold grid_function_type.valid_encoding_structure_conditional_midpoint_protocol at h ⊢
  refine ⟨h.1, h.2.1, h.2.2.1, fun j k kernel_nonzero_2 => ?_⟩
  obtain ⟨h0, h1⟩ := h.2.2.2 j k kernel_nonzero_2
  refine ⟨hk₀.trans h0, lt_of_lt_of_le h1 ?_⟩
  unfold subexponential_matrix.log_threshold_exponent log_two_over_eta_ceil
  apply Int.ceil_mono
  apply div_le_div_of_nonneg_right _ hη.le
  exact Real.log_le_log (by norm_num) (by norm_num)

end crt_combining_and_approximation_framework

set_option maxHeartbeats 800000 in
theorem main_existence_bound_bounded_index_compression (hH : uniform_nonempty_property) : ∃ (h_threshold C₀ : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ,
    ∀ {B x witt_vector_root_data Θ : ℝ} {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ]
      {local_embedding : Φ × Fin (sc.n + 1) → grid_function_type} {k₀ : ℤ} {eq eq₁ e'' : ℕ} {D R o ν r_real U δ δ₁ : ℝ},
    1 ≤ x → partial_rref_form ce c C₀ B x witt_vector_root_data Θ sc h η (Fintype.card (Φ × Fin (sc.n + 1))) →
    large_params_struct h η (1 / 20) sc.n k₀ → Real.exp (-(k₀ * η)) ≤ witt_vector_root_data →
    sieve_construction_estimates.weight_structure_sieve_construction_estimates w sc h η (1 / 20) sc.n Φ (2 ^ eq) (2 ^ eq₁) local_embedding k₀ D R o ν (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))) →
    sc.T ^ (1 / 1000 : ℝ) / 16 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(3 / 5 : ℝ)) →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 →
    0 ≤ ν → ν ^ 2 ≤ Fintype.card (Φ × Fin (sc.n + 1)) * r_real → r_real ≤ Θ →
    (eq : ℝ) * Real.log 2 ≤ witt_vector_root_data → eq₁ ≤ eq → e'' + 3 * ceiling_step_count (1 / 20) sc.n + 6 * sc.n ≤ eq₁ →
    sc.n * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ e'' * Real.log 2 →
    ∃ s : approximation_data_admissible_function_sieve w sc h η (compute_shifted_sequence (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) (fun _ => 2 ^ e'')
        ((ceiling_step_count (1 / 20) sc.n + 1) * D +
          C * h * Fintype.card (integral_section_main Φ (1 / 20) sc.n) * total_step_count (1 / 20) sc.n * (r_real + 1))
        (Θ ^ 40) (Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ))) (Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η))),
      zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (compute_shifted_sequence (Φ := Φ) (β := 1 / 20) (r := sc.n) h η)) s.y (3 * sc.n * Real.log sc.Y)
        (U - Θ ^ 20) (δ + 2 * Real.sqrt η) := by
  obtain ⟨param_zero, sieve_existence, C₁, hC₁, hrc⟩ := main_existence_theorem_diophantine_sieve_existence_3 hH
  obtain ⟨combined_param, hA⟩ := spectral_character_approximation.main_sieve_estimate.main_existence_theorem_main_sieve_estimate_3
  obtain ⟨term_coxbla, approximation_bound_transfer⟩ := existence_of_parameters_with_bounds_diophantine_sieve_existence (sieve_existence + combined_param + 8)
  obtain ⟨h_composition, hsup⟩ := spectral_character_approximation.canonical_submodule_pair.theorem_sieve_with_prime_q0 hH
  refine ⟨max param_zero (max term_coxbla h_composition), sieve_existence + combined_param + 8, C₁ + 1, by linarith, ?_⟩
  intro ce hce
  obtain ⟨c₁, r_c_one_le_a⟩ := hrc ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, hsf'⟩ := approximation_bound_transfer ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨cS, a_sup_morphism_eq_top⟩ := hsup ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  clear hrc approximation_bound_transfer hsup
  refine ⟨2 * (c₁ + c₂ + cS + combined_param + ⌈C₁⌉₊ + 100), ?_⟩
  intro B x witt_vector_root_data Θ w sc h η Φ _ _ _ local_embedding k₀ eq eq₁ e'' D R o ν r_real U δ δ₁ hx hS hN hX h_k_g_snd extension_defect threshold_bound_indexing_construction r_nonneg h_poly_eval_zero_2 hD0
    h_derivative_extension h_o_nonneg h_bound_127 h_delta_nonneg_3 hδ1 delta_sum_nonneg h_sqrt_bound_10 h_nonneg_12 h_sigma_nu_image product_le_theta heq h_ineq_3 he'' h_xa_coeff_zero
  set c₀ : ℕ := c₁ + c₂ + cS + combined_param + ⌈C₁⌉₊ + 100 with hc₀
  obtain ⟨h_omega_tends_zero, he, height_product_bound, h_proximity, h_lo_bounded, -, h_matrix_eq, h_last_18, h_scaled_bound_le_threshold, h_exact_normal⟩ :=
    hsf' hx (partial_rref_form.mono hx (by omega) le_rfl le_rfl hS)
  clear hsf'
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_omega_tends_zero.1
  have h_t_pos_2 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have h_log_abs_norm : (5000 : ℝ) ≤ Real.log sc.T := logarithmic_bound_chain.log_lower_bound_5000 h_omega_tends_zero.1
  have h_log_nonneg_30 : (0 : ℝ) ≤ Real.log sc.T := le_trans (by norm_num) h_log_abs_norm
  have hΘ : (100 : ℝ) ≤ Θ := hS.step.ge
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have h_diff_in_ideal_2 : (100 : ℝ) ≤ witt_vector_root_data := hS.h_lower_bound_31
  have b_field : witt_vector_root_data ≤ Θ := hS.w_le_theta
  have hn2 : 2 ≤ sc.n := hS.step.h_threshold_8
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hY : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log h_t_pos_2 (height_product_bound.trans (h_proximity.trans h_lo_bounded))
  have h_r_bound_le_qy : (1 : ℝ) ≤ Real.log sc.Y := le_trans (by norm_num) (h_log_abs_norm.trans hY)
  have n_le_theta : (sc.n : ℝ) * 5000 ≤ witt_vector_root_data :=
    (mul_le_mul_of_nonneg_left (h_log_abs_norm.trans hY) quadratic_form_real_part_nonnegativity).trans hS.param_b_n_k_product
  have sc_le_theta : (sc.n : ℝ) ≤ Θ := le_trans (le_mul_of_one_le_right quadratic_form_real_part_nonnegativity (by norm_num)) (n_le_theta.trans b_field)
  have norm_le_one_2 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ analytic_approx) h_exact_normal
  have h_nonneg_7 : (0 : ℝ) < h := lt_of_lt_of_le one_pos norm_le_one_2
  have h_mem_t : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log h_t_pos_2 height_product_bound
  have h_log_sc_le_theta : Real.log sc.T ≤ Θ := h_mem_t.trans (hS.hT.trans b_field)
  have h_case : ∀ a : ℕ, a ≤ 2 * c₀ → (a : ℝ) * Real.log sc.T ≤ sc.n := fun a ha =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) h_log_nonneg_30).trans
      ((mul_le_mul_of_nonneg_left h_mem_t (Nat.cast_nonneg _)).trans hS.log_bound_31)
  have t_pow_le_truncation : ∀ a N : ℕ, 2 * a ≤ 2 * c₀ → sc.n ≤ N → sc.T ^ a ≤ (2 : ℝ) ^ N := fun a N ha hN' =>
    logarithmic_bound_chain.power_le_two_pow_N h_t_pos_2 h_log_nonneg_30 (h_case (2 * a) ha) hN'
  have ceil_plus_one_le : (ceiling_step_count (1 / 20) sc.n : ℝ) + 1 ≤ witt_vector_root_data := logarithmic_bound_chain.plus_one_le_logarithmic_bound_chain n_le_theta h_diff_in_ideal_2
  have h_right_ne_zero : (ceiling_step_count (1 / 20) sc.n : ℝ) ≤ witt_vector_root_data := le_trans (le_add_of_nonneg_right zero_le_one) ceil_plus_one_le
  have h_extra_27 := logarithmic_bound_chain.card_le_theta_sq hS.step.names (ceil_plus_one_le.trans b_field)
  have h_pow_le_pow_48 : 1 / (1 / 20 : ℝ) ≤ witt_vector_root_data := le_trans (by norm_num) h_diff_in_ideal_2
  have theta_le_theta_sq : Θ ≤ Θ ^ 2 := le_self_pow₀ h_defect_lower_bound (by norm_num)
  have mf_height_exponent_bound : 100 * Θ ≤ Θ ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hΘ h_cast_nonneg_4
  have h_theta_le_sc : ∀ a : ℕ, a ≤ 2 * c₀ → Θ ^ a ≤ sc.T := fun a ha =>
    (pow_le_pow_right₀ h_defect_lower_bound ha).trans hS.step.pow_le
  have theta_sq_le : Θ ^ 2 ≤ sc.T := h_theta_le_sc 2 (by omega)
  have height_of_finite_family_nonneg : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
  have h_theta_ge_eight : Θ ^ 8 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (pow_le_pow_right₀ h_defect_lower_bound (by omega)).trans (h_scaled_bound_le_threshold.trans (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)))
  have htT : (sc.T ^ (1 / 1000 : ℝ)) ^ 2 ≤ sc.T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h_t_pos_2.le]
    calc sc.T ^ ((1 / 1000 : ℝ) * ((2 : ℕ) : ℝ)) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have pow_le_sc : 10 ^ 6 * Θ ^ 2 ≤ Θ ^ 8 := by
    have h4 : (10 : ℝ) ^ 6 ≤ Θ ^ 6 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΘ 6)
    calc 10 ^ 6 * Θ ^ 2 ≤ Θ ^ 6 * Θ ^ 2 := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = Θ ^ 8 := by ring
  have theta_power_bound : 100 * Θ ≤ Θ ^ 8 := mf_height_exponent_bound.trans (le_trans (le_mul_of_one_le_left (by positivity) (by norm_num)) pow_le_sc)
  have h_theta_4 : 100 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := theta_power_bound.trans h_theta_ge_eight
  have h_theta_pow_bound_5 : Θ ^ 8 / 16 ≤ U := le_trans (div_le_div_of_nonneg_right h_theta_ge_eight (by norm_num)) extension_defect
  have hS2 : partial_rref_form ce c₁ sieve_existence B x witt_vector_root_data (Θ ^ 2) sc h η (Fintype.card (integral_section_main Φ (1 / 20) sc.n)) := by
    have h2 : partial_rref_form ce (c₀ * 2) (sieve_existence + combined_param + 8) B x witt_vector_root_data Θ sc h η (Fintype.card (Φ × Fin (sc.n + 1))) := by
      rw [mul_comm]; exact hS
    exact partial_rref_form.mono hx (by omega) (by omega) le_rfl (partial_rref_form.pow hx (by norm_num) h_extra_27 h2)
  obtain ⟨u, -⟩ := r_c_one_le_a (e' := e'' + 4 * sc.n) (e₂ := e'' + 2 * sc.n) hx hS2 hN h_right_ne_zero h_pow_le_pow_48 hX h_k_g_snd
    (le_trans (div_le_div_of_nonneg_left height_of_finite_family_nonneg (by norm_num) (by norm_num)) extension_defect) threshold_bound_indexing_construction r_nonneg (h_poly_eval_zero_2.trans theta_le_theta_sq) hD0
    (h_derivative_extension.trans (mul_le_mul_of_nonneg_left theta_le_theta_sq h_nonneg_7.le)) h_o_nonneg
    (h_bound_127.trans (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num))) le_rfl heq h_delta_nonneg_3 hδ1 delta_sum_nonneg h_sqrt_bound_10 h_nonneg_12 h_sigma_nu_image
    (product_le_theta.trans theta_le_theta_sq) (by omega) (by omega) (by omega)
    (h_xa_coeff_zero.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Real.log_nonneg (by norm_num))))
  clear r_c_one_le_a
  have hX1 : (1 : ℝ) ≤ Real.exp (-(k₀ * η)) := by
    apply Real.one_le_exp
    have hk : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hN.k_nonpositive
    exact neg_nonneg.mpr (mul_nonpos_iff.mpr (Or.inr ⟨hk, hN.h_eta_pos_4.le⟩))
  obtain ⟨q₀, h_q0, prime_lt_two_mul, prime_lt_two_mul_2⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈3 * Real.exp (-(k₀ * η))⌉₊
    (by positivity)
  obtain ⟨h_cube_le_pow_2, ceil_bounds_3x⟩ := logarithmic_bound_chain.nat_ceil_bounds_for_3X hX1 prime_lt_two_mul prime_lt_two_mul_2
  clear prime_lt_two_mul prime_lt_two_mul_2
  have h_norm_le_t : Real.exp (-(k₀ * η)) ≤ Θ := hX.trans b_field
  have eight_theta_le_t : 8 * Θ ≤ sc.T := le_trans (le_trans (mul_le_mul_of_nonneg_right (by norm_num) h_cast_nonneg_4) mf_height_exponent_bound) theta_sq_le
  have mem_iunion_witness : (q₀ : ℝ) ≤ sc.T := ceil_bounds_3x.trans ((mul_le_mul_of_nonneg_left h_norm_le_t (by norm_num)).trans eight_theta_le_t)
  have t_plus_s1_ne : (10 : ℝ) ≤ sc.T := le_trans (by linarith) eight_theta_le_t
  have h_cu_result := a_sup_morphism_eq_top (2 * c₀) (by omega) B x w sc h η sc.n k₀ (log_two_over_eta_ceil η) q₀ (3 * sc.n * Real.log sc.Y)
    (U - 3 * Θ ^ 2 + 30 * Real.log sc.T) hS.transcendental_adjoin_dedekind_finite h_omega_tends_zero hN.h_eta_pos_4 (le_trans hS.step.eta_le_s_neg_three (by norm_num))
    (hN.k_nonpositive.trans (Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hN.h_eta_pos_4.le))) h_q0 mem_iunion_witness
    (logarithmic_bound_chain.exp_ceiling_eta_minus_k0_le_q0 hN.h_eta_pos_4 hS.step.eta_le_s_neg_three h_cube_le_pow_2 t_plus_s1_ne)
    (h_norm_le_t.trans (theta_le_theta_sq.trans theta_sq_le))
    (logarithmic_bound_chain.inverse_exp_k0_eta_le_tau h_nonneg_7 hS.transcendental_adjoin_dedekind_finite.h_bound_le_tau (h_norm_le_t.trans (theta_le_theta_sq.trans theta_sq_le)))
    ((logarithmic_bound_chain.exp_eta_le_five_half hN.h_eta_pos_4 hS.step.eta_le_s_neg_three).trans (le_trans (by norm_num) t_plus_s1_ne))
    (logarithmic_bound_chain.ceiling_eta_minus_k0_le_T hN.h_eta_pos_4 hS.step.eta hN.k_nonpositive h_norm_le_t (le_trans (by norm_num) hΘ) (h_theta_le_sc 3 (by omega)))
    le_rfl
    (logarithmic_bound_chain.linear_bound_with_c_times_w (h_case cS (by omega)) (by exact_mod_cast hn2) h_r_bound_le_qy)
    (logarithmic_bound_chain.U_minus_3Theta2_plus_30logT_le_T4 threshold_bound_indexing_construction htT (le_trans (by linarith) h_theta_4) (h_log_sc_le_theta.trans (le_trans (by linarith) h_theta_4)) h_cast_nonneg_4)
  have h_log_inverse_eq : Real.log ((2 ^ (e'' + 4 * sc.n) : ℕ) : ℝ) ≤ Θ := by
    rw [logarithmic_bound_chain.log_two_pow]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Real.log_nonneg (by norm_num))).trans
      (heq.trans b_field)
  have h_one_le_lo_cubed : 3 * (sc.n : ℝ) * Real.log sc.Y ≤ 3 * Θ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hS.param_b_n_k_product.trans b_field) (by norm_num)
  obtain ⟨good_bound_structure_approximation_hypotheses_valuation_definiti, h_log_height_nonneg_2, hQq, hq_bound, h_pow_le_5⟩ := logarithmic_bound_chain.exists_natural_with_log_bounds
    (A := ((2 ^ (e'' + 4 * sc.n) : ℕ) : ℝ) * sc.T ^ 10) (lo := 3 * sc.n * Real.log sc.Y)
    (U := U - 3 * Θ ^ 2 - 20 * Real.log sc.T)
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_two_pow) (one_le_pow₀ analytic_approx))
    (by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
      have := logarithmic_bound_chain.linear_bound_via_upper_estimate (a := Real.log ((2 ^ (e'' + 4 * sc.n) : ℕ) : ℝ) + 10 * Real.log sc.T +
        1 + 20 * Real.log sc.T) (U := U) (Θ := Θ) (by linarith) h_theta_pow_bound_5 pow_le_sc mf_height_exponent_bound
      linarith)
    (by
      have := logarithmic_bound_chain.linear_bound_via_upper_estimate (a := 3 * sc.n * Real.log sc.Y + 1 + 20 * Real.log sc.T) (U := U) (Θ := Θ)
        (by linarith) h_theta_pow_bound_5 pow_le_sc mf_height_exponent_bound
      linarith)
  have : NeZero good_bound_structure_approximation_hypotheses_valuation_definiti := ⟨h_log_height_nonneg_2.ne'⟩
  obtain ⟨hs1, h_matroid_closure_2, log_two_nonneg⟩ := logarithmic_bound_chain.we_bound_product_inequalities (W := Fintype.card (integral_section_main Φ (1 / 20) sc.n))
    (E := e'' + 4 * sc.n) h_extra_27
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Real.log_nonneg (by norm_num))).trans
      (heq.trans b_field)) hΘ
  have h_theta_le_bound_2 : ((fractional_weight (1 / 20) sc.n).toNNReal : ℝ) ≤ 1 := by
    rw [Real.coe_toNNReal _ (le_trans (by norm_num) (parameter_ratio_bounds hN).1)]; exact (parameter_ratio_bounds hN).2
  have h_siegel_exists : (0 : ℝ) ≤ ((fractional_weight (1 / 20) sc.n).toNNReal : ℝ) := NNReal.coe_nonneg _
  have hrange := logarithmic_bound_chain.sqrt_power_bound h_siegel_exists h_theta_le_bound_2 hs1 h_matroid_closure_2 analytic_approx h_log_sc_le_theta hΘ
  have h_ten_le_pow13 : Θ ^ 13 ≤ sc.T := h_theta_le_sc 13 (by omega)
  have h_weight_nonneg : (0 : ℝ) ≤ ∑ l, (normalized_level_factor (1 / 20) sc.n l : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have h_tendsto_3 : ∑ l, (normalized_level_factor (1 / 20) sc.n l : ℝ) ≤ (ceiling_step_count (1 / 20) sc.n : ℝ) + 1 := sum_bounded_by_card hN
  have hρ : (total_step_count (1 / 20) sc.n : ℝ) ≤ 2 * Θ := by
    unfold total_step_count; push_cast
    have : (2 : ℝ) * sc.n ≤ witt_vector_root_data := le_trans (mul_le_mul_of_nonneg_right (by norm_num) quadratic_form_real_part_nonnegativity |>.trans_eq (mul_comm _ _))
      n_le_theta
    linarith
  have h_e_eq_zero : 0 ≤ r_real := logarithmic_bound_chain.energy_nonnegativity (by exact_mod_cast Fintype.card_pos) h_sigma_nu_image
  have h_le_pow_eight : sc.T ^ 8 ≤ h := (pow_le_pow_right₀ analytic_approx (by omega)).trans h_exact_normal
  have h_log_two_nonneg : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
    rw [show h * sc.T ^ 2 = (h * sc.T) * sc.T by ring, Real.log_mul (by positivity) h_t_pos_2.ne']
    have := hS.hT
    linarith
  have sieve_card_bound := combined_power_sqrt_bounds.polynomial_bound_by_half_hT2 (K := ⌈C₁⌉₊) h_weight_nonneg (h_tendsto_3.trans (ceil_plus_one_le.trans b_field)) hD0 h_derivative_extension
    (le_trans (by norm_num) hC₁) (logarithmic_bound_chain.ceiling_power_bound_logarithmic_bound_chain (le_trans (by norm_num) hΘ)) (Nat.cast_nonneg _) h_extra_27
    (Nat.cast_nonneg _) hρ h_e_eq_zero product_le_theta hΘ (h_theta_le_sc _ (by omega)) h_le_pow_eight h_log_two_nonneg
  have valuation_power_ratio_2 : (0 : ℝ) ≤ sc.T ^ 6 * Real.log (h * sc.T ^ 2) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by nlinarith))
  obtain ⟨st, -, h_valuation_iff⟩ := hA (m := sc.n) (k₀ := k₀) (k₁ := log_two_over_eta_ceil η) (q := fun _ => 2 ^ (e'' + 4 * sc.n))
    (q₂ := fun _ => 2 ^ (e'' + 2 * sc.n)) (q₃ := fun _ => 2 ^ (e'' + sc.n)) (q'' := fun _ => 2 ^ e'')
    (Q := fun _ => good_bound_structure_approximation_hypotheses_valuation_definiti) (K := apply_scaled_map (β := 1 / 20) h η local_embedding) (P' := compute_scaled_config (β := 1 / 20) h η k₀)
    (P := compute_shifted_sequence (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) (height_cardinality_instances := Real.sqrt sc.n)
    (s := (Fintype.card (integral_section_main Φ (1 / 20) sc.n) : ℝ) * ((e'' + 4 * sc.n : ℕ) : ℝ) + 1)
    (fractional_weight (1 / 20) sc.n).toNNReal u.u h_omega_tends_zero (logarithmic_bound_chain.linear_log_cubic_bound he (by omega) analytic_approx) h_cu_result
    (fun α => crt_combining_and_approximation_framework.decay_monotone_in_k hN.h_eta_pos_4 hN.k_nonpositive
      (spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.lifted_poly_coefficient_bound hN (fun β => poly_coefficient_bound hN h_k_g_snd β) α))
    (fun α => bounded_coefficient_property_small_beta hN.h_pos hN.h_eta_pos_4 hN.beta_pos_x hN.beta_bound_4 hN.h_r_ge_one_2 hN.k_nonpositive α)
    (fun α => crt_combining_and_approximation_framework.decay_monotone_in_k hN.h_eta_pos_4 hN.k_nonpositive (remainder_poly_coefficient_bound hN α)) h_theta_le_bound_2
    (fun α j k => lifted_minus_ratio_equals_remainder hN h_k_g_snd α j k) (fun α j k => alt_lifted_minus_ratio_equals_remainder hN α j k)
    (h_extra_27.trans ((pow_le_pow_right₀ h_defect_lower_bound (by norm_num)).trans h_theta_ge_eight))
    (Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ sc.n)))
    (logarithmic_bound_chain.sqrt_le_upper_bound (by exact_mod_cast (by omega : 1 ≤ sc.n))
      (sc_le_theta.trans (le_trans (le_mul_of_one_le_left h_cast_nonneg_4 (by norm_num)) h_theta_4)))
    (fun α => (spectral_character_approximation.sieve_construction_estimates.smooth_number_character_sum_bounds.smooth_number_bound_smooth_number_character_sum_bounds hN.h_pos hN.h_eta_pos_4 (le_trans hS.step.eta_le_s_neg_three (by norm_num))
      le_rfl (remainder_poly_coefficient_bound hN α)).trans (Real.sq_sqrt quadratic_form_real_part_nonnegativity).ge)
    (logarithmic_bound_chain.U_minus_3Theta2_plus_30logT_le_t threshold_bound_indexing_construction h_log_sc_le_theta (le_trans (by linarith) h_theta_4) h_cast_nonneg_4)
    (fun _ => logarithmic_bound_chain.linear_bound_via_upper_estimate (by linarith) h_theta_pow_bound_5 pow_le_sc mf_height_exponent_bound)
    (logarithmic_bound_chain.n_lq_plus_cw_le_3nY (Real.log_le_log (by exact_mod_cast h_q0.pos) (mem_iunion_witness.trans (height_product_bound.trans (h_proximity.trans h_lo_bounded))))
      (h_case cS (by omega)) h_r_bound_le_qy)
    (by
      have hb : ((combined_param : ℝ) + 60) * Real.log sc.T ≤ 3 * Θ := by
        have := h_case (combined_param + 60) (by omega)
        push_cast at this
        linarith
      exact logarithmic_bound_chain.a_plus_b_le_U_minus_3Theta2 h_one_le_lo_cubed hb h_theta_pow_bound_5 pow_le_sc mf_height_exponent_bound)
    (fun _ => logarithmic_bound_chain.pow_two_mul_mono (t_pow_le_truncation 4 (2 * sc.n) (by omega) (by omega)) rfl)
    (fun _ => logarithmic_bound_chain.pow_two_mul_mono (t_pow_le_truncation 4 (2 * sc.n) (by omega) (by omega)) (by omega))
    (fun _ => pow_dvd_pow 2 (by omega))
    (fun _ => logarithmic_bound_chain.pow_two_mul_mono (t_pow_le_truncation combined_param sc.n (by omega) le_rfl) (by omega))
    (fun _ => logarithmic_bound_chain.n_log_q0_plus_cw_le_log_two_pow_E h_q0.pos ceil_bounds_3x (h_case cS (by omega)) h_xa_coeff_zero (by omega))
    (fun _ => logarithmic_bound_chain.n_log_q0_plus_cw_le_log_two_pow_E h_q0.pos ceil_bounds_3x (h_case cS (by omega)) h_xa_coeff_zero le_rfl)
    (fun _ => hQq) (fun _ => ⟨hq_bound, h_pow_le_5⟩) u.rat u.abv
    (fun X hX' => by
      have hcard : Real.log (Fintype.card (Box fun _ : integral_section_main Φ (1 / 20) sc.n => 2 ^ (e'' + 4 * sc.n))) ≤
          ((Fintype.card (integral_section_main Φ (1 / 20) sc.n) : ℝ) * ((e'' + 4 * sc.n : ℕ) : ℝ) + 1) ^ 2 := by
        rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, ZMod.card, Nat.cast_pow, Real.log_pow,
          logarithmic_bound_chain.log_two_pow]
        exact log_two_nonneg
      have h_model_bounded_2 : (Θ ^ 2) ^ 6 ≤ sc.T := by rw [← pow_mul]; exact h_theta_le_sc 12 (by omega)
      have log_poly_bound := logarithmic_bound_chain.polynomial_bound_with_theta_times h_siegel_exists h_theta_le_bound_2 hs1 h_matroid_closure_2 analytic_approx h_log_sc_le_theta hΘ
      have log_height_rational_bound := predicate_theta_transform_bound h_matrix_eq (fractional_weight (1 / 20) sc.n).toNNReal (h_theta_le_bound_2.trans analytic_approx) hs1 (h_matroid_closure_2.trans (h_theta_le_sc 4 (by omega)))
        hcard h_model_bounded_2 (log_poly_bound.trans h_ten_le_pow13) ((le_add_of_nonneg_right valuation_power_ratio_2).trans sieve_card_bound) u.rat
      refine (evaluation_bound_from_rational_approximation log_height_rational_bound X hX').trans ?_
      have h_eq_image : o ≤ 1 := h_bound_127.trans (Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num))
      have h_root_exists : sc.T ^ (-(9 / 10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num)
      exact logarithmic_bound_chain.combined_bound_with_inverse_T le_rfl
        (add_le_add ((mul_le_mul_of_nonneg_left h_eq_image (by positivity)).trans_eq (mul_one _)) h_root_exists)
        h_siegel_exists h_theta_le_bound_2 hs1 h_matroid_closure_2 analytic_approx h_log_sc_le_theta hΘ (h_theta_le_sc 28 (by omega)))
    u.upper u.mod h_matrix_eq hs1 (h_matroid_closure_2.trans (h_theta_le_sc 4 (by omega)))
    (by
      rw [Finset.prod_const, Finset.card_univ, Real.log_pow, logarithmic_bound_chain.log_two_pow]
      linarith)
    (by linarith)
    (by linarith)
  have term_vyzblb : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr (le_trans hS.step.eta_le_s_neg_three (by norm_num))
  have hP : (160000 : ℝ) ≤ Θ ^ (sieve_existence + combined_param + 8) :=
    le_trans (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΘ 3)) (pow_le_pow_right₀ h_defect_lower_bound (by omega))
  obtain ⟨h_scaled_div_ineq_2, sieve_remaining, h_scaled_div_ineq, h_s_eq_kappa⟩ := combined_power_sqrt_bounds.thirty_over_T_bound analytic_approx hN.h_eta_pos_4 (le_trans hS.step.eta_le_s_neg_three (by norm_num)) hP h_last_18
  have hM1 : (1 : ℝ) ≤ Fintype.card (integral_section_main Φ (1 / 20) sc.n) := by exact_mod_cast Fintype.card_pos
  have height_eq_one_when_in_ring : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow analytic_approx (by norm_num)
  have ten_le_t : (10 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_trans (by norm_num : (10 : ℝ) ≤ 100 * 100) (mul_le_mul_of_nonneg_left hΘ (by norm_num))) h_theta_4
  have h_t_mem_t : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ height_eq_one_when_in_ring (by norm_num)) htT
  have hκ := combined_power_sqrt_bounds.sqrt_three_tau_power_bound (M := (Fintype.card (integral_section_main Φ (1 / 20) sc.n) : ℝ)) (S := sc.T ^ (1 / 1000 : ℝ))
    analytic_approx (by positivity) (h_extra_27.trans theta_sq_le) height_of_finite_family_nonneg h_t_mem_t (by positivity) h_s_eq_kappa
  have h_min_spec : (0 : ℝ) ≤ ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (approx_bound_fn h η (compute_shifted_sequence (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α)
      (approx_bound_fn h η (compute_shifted_sequence (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α) := by
    apply Finset.sum_nonneg
    intro α _
    unfold weighted_integral_sum_additive_combinatorics_sieve
    exact Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
      div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  have hG : ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (approx_bound_fn h η (compute_shifted_sequence (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α)
      (approx_bound_fn h η (compute_shifted_sequence (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α) ≤
        (Fintype.card (integral_section_main Φ (1 / 20) sc.n) : ℝ) * Real.sqrt sc.n ^ 2 := by
    calc _ ≤ ∑ _α : integral_section_main Φ (1 / 20) sc.n, Real.sqrt sc.n ^ 2 := Finset.sum_le_sum fun α _ =>
          (spectral_character_approximation.sieve_construction_estimates.smooth_number_character_sum_bounds.smooth_number_bound_smooth_number_character_sum_bounds hN.h_pos hN.h_eta_pos_4 (le_trans hS.step.eta_le_s_neg_three (by norm_num))
            le_rfl (remainder_poly_coefficient_bound hN α)).trans (Real.sq_sqrt quadratic_form_real_part_nonnegativity).ge
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have sc_reaches_one_le : (1 : ℝ) ≤ Real.sqrt sc.n := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ sc.n))
  have h_sqrt_le_n : Real.sqrt sc.n ≤ sc.n := logarithmic_bound_chain.sqrt_le_upper_bound (by exact_mod_cast (by omega : 1 ≤ sc.n)) le_rfl
  have h_component_weight_3 : (0 : ℝ) ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := by unfold zmod_equidistribution_main.sieve_decay_power; positivity
  have hce : (0 : ℝ) ≤ zmod_equidistribution_main.sieve_decay_level3 sc := by unfold zmod_equidistribution_main.sieve_decay_level3 zmod_equidistribution_main.sieve_decay_power; positivity
  have h_nonneg_expression : (0 : ℝ) ≤ sqrt_three_tau_power_plus_tau_h ((Fintype.card (integral_section_main Φ (1 / 20) sc.n) : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) := by
    unfold sqrt_three_tau_power_plus_tau_h; exact Real.sqrt_nonneg _
  have hε : Real.sqrt (spectral_gap_threshold sc (∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (approx_bound_fn h η (compute_shifted_sequence (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α)
        (approx_bound_fn h η (compute_shifted_sequence (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α)) (Fintype.card (integral_section_main Φ (1 / 20) sc.n))
        (Real.sqrt sc.n) (δ + Real.sqrt η + 3 * zmod_equidistribution_main.sieve_decay_power sc 4) (8 * δ₁ + Real.sqrt η + 4 * zmod_equidistribution_main.sieve_decay_power sc 4) sc.T⁻¹ 2
        (sc.T ^ (1 / 1000 : ℝ)) / Fintype.card (integral_section_main Φ (1 / 20) sc.n)) ≤
      Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) := by
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ (by linarith), mul_comm _ (Fintype.card (integral_section_main Φ (1 / 20) sc.n) : ℝ)]
    unfold spectral_gap_threshold
    refine (combined_power_sqrt_bounds.sqrt_bound_with_coefficients hM1 h_min_spec hG sc_reaches_one_le (by positivity) (by positivity) hce (by positivity)
      (by positivity) (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_left (combined_power_sqrt_bounds.linear_combination_bound_combined_power_sqrt_bounds (Real.sqrt_nonneg _) h_sqrt_le_n h_delta_nonneg_3 delta_sum_nonneg hN.h_eta_pos_4.le
      h_scaled_div_ineq_2 sieve_remaining h_scaled_div_ineq hκ) (by linarith)
  have rho_cont_diff : (1 : ℝ) ≤ total_step_count (1 / 20) sc.n := by
    exact_mod_cast (show 1 ≤ total_step_count (1 / 20) sc.n by unfold total_step_count; omega)
  obtain ⟨st', hst'⟩ := approximation_data_admissible_function_sieve.mono
    (combined_power_sqrt_bounds.monotone_increase_bound h_tendsto_3 hD0 (le_trans (by norm_num) hC₁) hM1 rho_cont_diff h_e_eq_zero hΘ theta_sq_le h_le_pow_eight h_log_two_nonneg)
    (hrange.trans (pow_le_pow_right₀ h_defect_lower_bound (by norm_num : 13 ≤ 40)))
    (combined_power_sqrt_bounds.combined_term_bound h_theta_le_bound_2 analytic_approx ten_le_t) hε st
  refine ⟨st', ?_⟩
  rw [hst']
  exact mono_in_U_delta (combined_power_sqrt_bounds.power_20_lower_bound h_log_sc_le_theta hΘ) (by linarith) h_valuation_iff

end spectral_character_approximation.main_sieve_estimate.bounded_index_compression

end
