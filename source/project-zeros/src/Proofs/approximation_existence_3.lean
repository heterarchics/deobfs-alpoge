module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.complexity_bound_proof
public import Proofs.approximation_error_transfer
public import Proofs.asymptotic_estimate
public import Proofs.double_threshold_existence
public import Proofs.sieve_zeta_extension
public import Proofs.zeta_function_bound
public import Proofs.multicomplex_approximation
public import Proofs.approximation_transfer_2
public import Proofs.locality_smoothed_measure
public import Proofs.shift_weight_algebra
public import Proofs.sieve_constant_bounds
public import Proofs.approximation_error_scaling

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.approximation_existence_and_power_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.pairing_pattern_structure.shift_weight_algebra

open Classical

set_option maxHeartbeats 800000 in
theorem main_approximation_existence_approximation_existence_and_power_bounds (hH : uniform_nonempty_property) (hT : spectral_character_approximation.pairing_pattern_structure.main_complexity_bound_statement) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C →
    ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (sign_order_encard_bounds : ℕ) (D R o ε U δ : ℝ),
    sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → threshold_conditions c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → exponential_growth_condition η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ sign_order_encard_bounds →
    (sign_order_encard_bounds : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ S : approximation_data_structure_sieve_construction_estimates w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
      ∃ ζ : ∀ α : σ₀ × Fin (r + 1), structure_with_cell_distance_bound w sc q' ((piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2).iterative_join h η),
        (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) ∧
        corner_distance_structure (lift_and_scale_box_element r S.st.y q' (Real.toNNReal (2 / 5 * h)) sign_order_encard_bounds) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)
          ((C * ε + C * r ^ 2 * o + Θ ^ (-A)) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨h_approximation_3, hI⟩ := approximation_counting_estimates.main_approximation_theorem_approximation_counting_estimates hH hT
  obtain ⟨h_lower_bound_17, hF⟩ := bijective_pairing_existence.double_threshold_log_bounds_existence.double_threshold_existence_with_log_bounds hH
  obtain ⟨C₄, h_transfer_bound, hK⟩ := asymptotic_existence_and_bound_estimates.main_complexity_bound_main_existence_and_moment_bounds
  refine ⟨max (max h_approximation_3 h_lower_bound_17) 20, fun ce hce => ?_⟩
  have h_ce_lower_bound : 20 ≤ ce := by omega
  obtain ⟨cF, hF⟩ := hF ce (by omega)
  refine ⟨2 * C₄, fun C hC A => ?_⟩
  obtain ⟨nat_seq_to_real_seq, hI⟩ := hI ce (by omega) (A + 1)
  obtain ⟨large_bound_formula, hK⟩ := hK C (by linarith) ce
  refine ⟨max (max nat_seq_to_real_seq cF) (max large_bound_formula (⌈C⌉₊ + ⌈2 * |A|⌉₊ + 6000)), fun c hc => ?_⟩
  have h_is_integral_16 : nat_seq_to_real_seq ≤ c := by omega
  have hcF : cF ≤ c := by omega
  have h_alg_map_in_e : large_bound_formula ≤ c := by omega
  have h_nonvanishing_5 : ⌈C⌉₊ + ⌈2 * |A|⌉₊ + 6000 ≤ c := by omega
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ sign_order_encard_bounds D R o ε U δ hS hSt hr1 hrm hmn h_intro_ctx h_cc_nonzero eta_le_one h_eq_q hlq hq'
    h_remaining_23 h_extra_15 hε0 epsilon_minus_one_mem hD0 hD1 hR1 kernel_nonzero_2 h_o_nonneg h_eq_image hδ extension_defect threshold_bound_indexing_construction S
  have h_divisibility_2 : C ≤ c := by
    have h1 : C ≤ ⌈C⌉₊ := Nat.le_ceil C
    have h2 : ((⌈C⌉₊ : ℕ) : ℝ) ≤ c := by exact_mod_cast (show ⌈C⌉₊ ≤ c by omega)
    linarith
  have h_chart_def : 2 * A + 2 ≤ c := by
    have h1 : 2 * |A| ≤ ⌈2 * |A|⌉₊ := Nat.le_ceil _
    have h2 : ((⌈2 * |A|⌉₊ : ℕ) : ℝ) + 6000 ≤ c := by
      exact_mod_cast (show ⌈2 * |A|⌉₊ + 6000 ≤ c by omega)
    have h3 : A ≤ |A| := le_abs_self A
    linarith
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have analytic_approx : 1 ≤ sc.T := by linarith
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := hSt.ge
  have h_cast_nonneg_4 : 0 < Θ := by linarith
  have h_defect_lower_bound : 1 ≤ Θ := by linarith
  have h_scaled_bound_le_threshold : ∀ y : ℝ, y ≤ c → Θ ^ y ≤ sc.T := fun y hy =>
    (Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound hy).trans (by rw [Real.rpow_natCast]; exact hSt.pow_le)
  have hS2 : Θ ^ (3 : ℕ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h1 : Θ ^ ((c : ℝ) * (1 / 2000)) ≤ sc.T ^ (1 / 2000 : ℝ) := by
      rw [Real.rpow_mul h_cast_nonneg_4.le, Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) hSt.pow_le (by norm_num)
    have h2 : (6000 : ℝ) ≤ c := by exact_mod_cast (show 6000 ≤ c by omega)
    calc Θ ^ (3 : ℕ) = Θ ^ (3 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
      _ ≤ Θ ^ ((c : ℝ) * (1 / 2000)) := Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound (by linarith)
      _ ≤ _ := h1
  have hL : sc.T ^ (1 / 1000 : ℝ) = (sc.T ^ (1 / 2000 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  generalize h_intro_31 : sc.T ^ (1 / 2000 : ℝ) = kth_power_subalgebra_galois_action at hS2 hL
  have theta_cubed_bound : (10 : ℝ) ^ 6 ≤ Θ ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) h_theta_ge_100 3
  have h_pow_six_bound : (10 : ℝ) ^ 6 ≤ kth_power_subalgebra_galois_action := theta_cubed_bound.trans hS2
  have h_theta_le_2 : Θ ≤ kth_power_subalgebra_galois_action := (le_self_pow₀ h_defect_lower_bound (by norm_num)).trans hS2
  have h_poly_bound_6 : (10 : ℝ) ^ 6 * kth_power_subalgebra_galois_action ≤ kth_power_subalgebra_galois_action ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right h_pow_six_bound (by linarith)
  have h_product_le_eta_l : 2 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hL]
    linarith
  have h_le_smul_symm : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have trans_sigma_image : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_omega_tends_zero : zmod_equidistribution_main.sieve_condition sc := by
    refine ⟨?_, ?_, ?_⟩
    · calc (10 : ℝ) ^ 5000 = 100 ^ 2500 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
        _ ≤ 100 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ Θ ^ c := pow_le_pow_left₀ (by norm_num) h_theta_ge_100 c
        _ ≤ sc.T := hSt.pow_le
    · linarith [hSt.param_b_n_k_product]
    · rw [hS.minimal_poly_degree_equals_height, Real.rpow_neg valuation_subring_integral.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx h_ce_lower_bound)

  have pow_two_le_c : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx (by omega)
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := lt_of_lt_of_le (by positivity) (pow_two_le_c.trans hS.t_pow_le_h)
  have iterated_tower_bounds_2 : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h_sc_lower_bound valuation_subring_integral.le
  have height_product_bound : 100 * sc.T ≤ h := by linarith [hS.t_pow_le_h]
  have hϖ : ((Real.toNNReal (2 / 5 * h) : ℝ≥0) : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by positivity)
  have v_positive : 0 < Real.toNNReal (2 / 5 * h) := Real.toNNReal_pos.mpr (by positivity)
  have one_le_ht : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le (by linarith) analytic_approx
  have h_lo_le_one : 1 ≤ sc.lo := le_trans (one_le_pow₀ one_le_ht) hS.lower_endpoint_bound
  have h_r_bound_le_qy : 1 ≤ sc.Y := h_lo_le_one.trans sc.lo_bounded_by_Y
  have h_radius : sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q' :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_r_bound_le_qy (by omega)) (by positivity)) hq'
  have h_q_prime_pos : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have pos_power_term : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have approximation_bound_4 : (q' : ℝ) ≤ q := by
    have h1 : (1 : ℝ) ≤ 3 ^ r * (r + 1) * sc.T ^ 10 := by
      have h3 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
      have h4 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h3 h4) (one_le_pow₀ analytic_approx)
    calc (q' : ℝ) = q' * 1 := by ring
      _ ≤ q' * (3 ^ r * (r + 1) * sc.T ^ 10) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = q' * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ q := h_eq_q
  have log_q_le_log_q_prime : Real.log q' ≤ Real.log q := Real.log_le_log (by linarith) approximation_bound_4
  have h_log_q_bound_3 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := hlq.trans trans_sigma_image
  have h_log_bound_97 : Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := log_q_le_log_q_prime.trans h_log_q_bound_3
  have h_log_bound_143 : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_log_q_le_t : Real.log q ≤ sc.T := h_log_q_bound_3.trans h_le_smul_symm
  have log_q_le_t_2 : Real.log q' ≤ sc.T := h_log_bound_97.trans h_le_smul_symm
  obtain ⟨Q, q_zero_eq⟩ : ∃ Q : ℕ, Q = q * ⌈sc.T⌉₊ ^ 10 := ⟨_, rfl⟩
  have h_ceil_pos_2 : 0 < ⌈sc.T⌉₊ := Nat.ceil_pos.mpr valuation_subring_integral
  haveI : NeZero Q := ⟨by rw [q_zero_eq]; exact mul_ne_zero (NeZero.ne q) (pow_ne_zero _ h_ceil_pos_2.ne')⟩
  have hc0 : (0 : ℝ) < ⌈sc.T⌉₊ := by exact_mod_cast h_ceil_pos_2
  have q_eq_expr : (Q : ℝ) = q * (⌈sc.T⌉₊ : ℝ) ^ 10 := by rw [q_zero_eq]; push_cast; ring
  have h_t_le_ceil : sc.T ≤ (⌈sc.T⌉₊ : ℝ) := Nat.le_ceil _
  have h_ceil_le_two_t : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by
    have := Nat.ceil_lt_add_one valuation_subring_integral.le
    linarith
  have hQ : (q : ℝ) * sc.T ^ 10 ≤ Q := by
    rw [q_eq_expr]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ valuation_subring_integral.le h_t_le_ceil 10) (by linarith)
  have h_cov_2 : (q' : ℝ) ≤ Q := by
    have : (q : ℝ) ≤ q * sc.T ^ 10 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ analytic_approx)
    linarith
  have two_t_le_t_sq : 2 * sc.T ≤ sc.T ^ 2 := by linarith
  have log_smooth : Real.log (⌈sc.T⌉₊ : ℝ) ≤ 4000 * kth_power_subalgebra_galois_action := by
    have h1 := Real.log_le_rpow_div hc0.le (by norm_num : (0 : ℝ) < 1 / 4000)
    have h2 : (⌈sc.T⌉₊ : ℝ) ^ (1 / 4000 : ℝ) ≤ (sc.T ^ 2) ^ (1 / 4000 : ℝ) :=
      Real.rpow_le_rpow hc0.le (by linarith) (by norm_num)
    have h3 : (sc.T ^ 2) ^ (1 / 4000 : ℝ) = kth_power_subalgebra_galois_action := by
      rw [← h_intro_31, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
      norm_num
    rw [h3] at h2
    have h4 : (⌈sc.T⌉₊ : ℝ) ^ (1 / 4000 : ℝ) / (1 / 4000) = 4000 * (⌈sc.T⌉₊ : ℝ) ^ (1 / 4000 : ℝ) := by ring
    linarith
  have h_log_eq : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [q_eq_expr, Real.log_mul (by positivity) (by positivity), Real.log_pow, hL]
    push_cast
    linarith [h_poly_bound_6, hlq, h_theta_le_2, log_smooth, h_pow_six_bound]
  have log_q_le_t_3 : Real.log Q ≤ sc.T := h_log_eq.trans h_le_smul_symm
  have wronskian_valuation_bounds_2 : 100 ≤ sc.G := by linarith [sc.t_upper_bound]
  have h_maps_to_set : h ≤ sc.G := by
    have h1 : h ≤ h * sc.T := le_mul_of_one_le_right height_bound_with_discriminant_height_and_lattice_definitions.le analytic_approx
    have h2 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ one_le_ht (by omega)
    linarith [hS.threshold_bound_5]
  obtain ⟨R₀, h_r0_def_2⟩ : ∃ R₀ : ℕ, R₀ = ⌈2 / 5 * h * sc.G ^ 2⌉₊ := ⟨_, rfl⟩
  have h_r0_lower_bound : 2 / 5 * h * sc.G ^ 2 ≤ R₀ := by rw [h_r0_def_2]; exact Nat.le_ceil _
  have r0_bound : (R₀ : ℝ) ≤ sc.G ^ 4 := by
    have h1 : (R₀ : ℝ) < 2 / 5 * h * sc.G ^ 2 + 1 := by
      rw [h_r0_def_2]
      exact Nat.ceil_lt_add_one (by positivity)
    have h2 : h * sc.G ^ 2 ≤ sc.G ^ 3 := by
      calc h * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 := mul_le_mul_of_nonneg_right h_maps_to_set (sq_nonneg _)
        _ = sc.G ^ 3 := by ring
    have h3 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
    have h4 : 2 * sc.G ^ 3 ≤ sc.G ^ 4 := by
      calc 2 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = sc.G ^ 4 := by ring
    linarith
  have h_card_eq_degree : 1 ≤ Fintype.card σ₀ := Fintype.card_pos_iff.mpr kernel_nonzero_2
  have h_matrix_eq : sign_order_encard_bounds ≤ Fintype.card σ₀ * R₀ := by
    have h1 : Θ ^ C ≤ sc.G ^ 2 := by
      have h4 := h_scaled_bound_le_threshold C h_divisibility_2
      have h5 : sc.G ≤ sc.G ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
      linarith [sc.t_upper_bound]
    have h2 : (sign_order_encard_bounds : ℝ) ≤ R₀ := by
      calc (sign_order_encard_bounds : ℝ) ≤ 2 / 5 * h * Θ ^ C := h_extra_15
        _ ≤ 2 / 5 * h * sc.G ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ R₀ := h_r0_lower_bound
    have h3 : sign_order_encard_bounds ≤ R₀ := by exact_mod_cast h2
    exact h3.trans (Nat.le_mul_of_pos_left R₀ h_card_eq_degree)
  have h_valid_cond : ∀ a, (grid_function_type.exists_J_prime_halved (g a)).valid_encoding_structure_conditional_midpoint_protocol m 0 (log_threshold_exponent η) := fun a =>
    approximation_error_bounds_2.support_finite_window h_cc_nonzero (fun k => h_intro_ctx.1 a k) (fun k => h_intro_ctx.2 a k)
  have encoding_valid_2 : ∀ α : σ₀ × Fin (r + 1), (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2).valid_encoding_structure_conditional_midpoint_protocol m 0 (log_threshold_exponent η) := fun α =>
    approximation_error_bounds_2.support_finite_window_r h_cc_nonzero hr1 (fun k => h_intro_ctx.1 α.1 k) (fun k => h_intro_ctx.2 α.1 k) α.2
  have hFc := hF c hcF Θ B x w sc h η (Fintype.card (σ₀ × Fin (r + 1))) m q' hS hSt hmn h_radius
  have J : ∀ a, w.field_sieve_data sc q ((grid_function_type.exists_J_prime_halved (g a)).iterative_join h η) := fun a =>
    Classical.choice ((hFc _ (h_valid_cond a)).2 q approximation_bound_4 h_log_q_le_t)
  have h_decomp_12 : ∀ a, w.field_sieve_data sc Q ((grid_function_type.exists_J_prime_halved (g a)).iterative_join h η) := fun a =>
    Classical.choice ((hFc _ (h_valid_cond a)).2 Q h_cov_2 log_q_le_t_3)
  have J₀ : ∀ α : σ₀ × Fin (r + 1), w.field_sieve_data sc q' ((piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2).iterative_join h η) := fun α =>
    Classical.choice ((hFc _ (encoding_valid_2 α)).2 q' le_rfl log_q_le_t_2)
  have fiber_product_construction := approximation_error_bounds_2.main_approximation_bound_approximation_error_bounds_4 S.st h_omega_tends_zero h_log_q_bound_3 hQ h_log_eq h_decomp_12 J
  obtain ⟨equiv_prod_congr_e6, heI⟩ : ∃ e : ℝ, e = ε * Real.sqrt (Fintype.card σ₀) + 2 / sc.T * Real.sqrt (Fintype.card σ₀) :=
    ⟨_, rfl⟩
  rw [← heI] at fiber_product_construction
  have h_nonneg_equiv : 0 ≤ equiv_prod_congr_e6 := by
    rw [heI]
    exact add_nonneg (mul_nonneg hε0 (Real.sqrt_nonneg _))
      (mul_nonneg (div_nonneg (by norm_num) valuation_subring_integral.le) (Real.sqrt_nonneg _))
  have hrows := approximation_error_bounds_2.approximation_error_scaling r h_nonneg_equiv fiber_product_construction
  have h_aeval_eq_submodule : ∀ v : Option ℤ, ((spectral_character_approximation.Filter.mk_renaming_perm v : ℝ≥0) : ℝ) ≤ 4 := by
    intro v
    rcases v with _ | u <;> simp [spectral_character_approximation.Filter.mk_renaming_perm] <;> norm_num
  have h_sum_ne_zero_3 : 0 ≤ (r : ℝ) * Real.sqrt (r + 1) * equiv_prod_congr_e6 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (Real.sqrt_nonneg _)) h_nonneg_equiv
  have almost_every : ∀ i : Fin 3, corner_distance_structure (approximation_data_field_sieve_construction.smul (spectral_character_approximation.Filter.mk_renaming_perm (spectral_character_approximation.Filter.example_values i))
        (sieve_equidistribution.indicator_map (fun _ : σ₀ × Fin (r + 1) => q') (spectral_character_approximation.Filter.example_values i) 0 (lift_box_element r S.st.y)))
      (approximation_data_field_sieve_construction.smul (spectral_character_approximation.Filter.mk_renaming_perm (spectral_character_approximation.Filter.example_values i))
        (sieve_equidistribution.indicator_map (fun _ : σ₀ × Fin (r + 1) => q') (spectral_character_approximation.Filter.example_values i) 0
          (lift_box_element r (approximation_data_field_sieve_construction.iInf_mem_x fun a => (J a).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))))
      (4 * (r * Real.sqrt (r + 1) * equiv_prod_congr_e6)) := fun i =>
    approx_error_monotone (corner_distance_structure.smul _ (sieve_equidistribution.transform_preserves_approximation (q' := fun _ : σ₀ × Fin (r + 1) => q') _ 0 hrows))
      (mul_le_mul_of_nonneg_right (h_aeval_eq_submodule _) h_sum_ne_zero_3)
  have existence_special_eigenvector : good_point_condition_predicate_height_bounds (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have h_intro_54 : U ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := Real.rpow_nonneg valuation_subring_integral.le (1 / 1000 : ℝ)
    linarith
  have h_coeff_filter := fun v => hK c h_alg_map_in_e Θ B x w sc h η m r σ₀ g q q' sign_order_encard_bounds D R o ε U δ hS hSt hr1 hrm hmn h_intro_ctx h_eq_q hlq
    h_remaining_23 h_extra_15 hD0 hD1 hR1 kernel_nonzero_2 h_o_nonneg h_eq_image hδ h_intro_54 S v
  have h1 : corner_distance_structure (spectral_character_approximation.Filter.scaled_combination_filter (Real.toNNReal (2 / 5 * h)) sign_order_encard_bounds fun v =>
        sieve_equidistribution.indicator_map (fun _ : σ₀ × Fin (r + 1) => q') v 0 (lift_box_element r S.st.y))
      (spectral_character_approximation.Filter.scaled_combination_filter (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R₀) fun v =>
        sieve_equidistribution.indicator_map (fun _ : σ₀ × Fin (r + 1) => q') v 0 (lift_box_element r S.st.y))
      (3 * (4 * (C₄ * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) + 4 / (2 / 5 * h))) := by
    have h0 := corner_distance_structure.smul 3 (approximation_bound_monotone_predicate_height_bounds spectral_character_approximation.Filter.fin3_embedding_injective existence_special_eigenvector (by norm_num) v_positive h_matrix_eq
      (fun i => approximation_data_field_sieve_construction.smul (spectral_character_approximation.Filter.mk_renaming_perm (spectral_character_approximation.Filter.example_values i))
        (sieve_equidistribution.indicator_map (fun _ : σ₀ × Fin (r + 1) => q') (spectral_character_approximation.Filter.example_values i) 0 (lift_box_element r S.st.y)))
      (fun i => by rw [hϖ]; exact h_coeff_filter (spectral_character_approximation.Filter.example_values i)))
    refine approx_error_monotone h0 (le_of_eq ?_)
    rw [hϖ]
    norm_num
  have h2 : corner_distance_structure (spectral_character_approximation.Filter.scaled_combination_filter (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R₀) fun v =>
        sieve_equidistribution.indicator_map (fun _ : σ₀ × Fin (r + 1) => q') v 0 (lift_box_element r S.st.y))
      (spectral_character_approximation.Filter.scaled_combination_filter (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R₀) fun v =>
        sieve_equidistribution.indicator_map (fun _ : σ₀ × Fin (r + 1) => q') v 0 (lift_box_element r (approximation_data_field_sieve_construction.iInf_mem_x fun a => (J a).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))
      (3 * (4 * (r * Real.sqrt (r + 1) * equiv_prod_congr_e6) + 2 / (2 / 5 * h))) := by
    have h0 := corner_distance_structure.smul 3 (corner_distance_structure.to_multilinear_map spectral_character_approximation.Filter.fin3_embedding_injective existence_special_eigenvector (by norm_num) v_positive (Fintype.card σ₀ * R₀) almost_every)
    refine approx_error_monotone h0 (le_of_eq ?_)
    rw [hϖ]
    norm_num
  have h3 := hI c h_is_integral_16 Θ B x w sc h η m r σ₀ g hS hSt hr1 hrm hmn h_intro_ctx h_omega_tends_zero kernel_nonzero_2 q q' h_eq_q h_log_bound_143 hq' J J₀ R₀
    h_r0_lower_bound r0_bound
  have hch := distance_triangle h1 (distance_triangle h2 h3)
  have hr0 : (10 * (r : ℝ≥0)) ≠ 0 := by
    have : (0 : ℝ≥0) < r := by exact_mod_cast hr1
    positivity
  have aeval_homogeneous_scaling_span_integrality_transcendence := corner_distance_structure.smul (10 * r : ℝ≥0)⁻¹ hch
  rw [approximation_error_bounds_2.smul_smul_assoc_approximation_error_bounds_4, inv_mul_cancel₀ hr0, approximation_error_bounds_2.smul_one_eq_self] at aeval_homogeneous_scaling_span_integrality_transcendence
  have hζ : ∀ α : σ₀ × Fin (r + 1), ∃ ζ : structure_with_cell_distance_bound w sc q' ((piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2).iterative_join h η),
      ζ.toapproximation_data_field_sieve_construction = (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction ∧ zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := fun α => zmod_equidistribution_main.exists_zeta_with_given_properties h_omega_tends_zero h_log_bound_97 (J₀ α)
  choose ζ h_exp_arg_eq_zeta card_zeta_le_g using hζ
  refine ⟨ζ, card_zeta_le_g, ?_⟩
  have hpi : (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) = approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction := by
    congr 1
    funext α
    exact h_exp_arg_eq_zeta α
  rw [hpi]
  refine approx_error_monotone aeval_homogeneous_scaling_span_integrality_transcendence ?_
  have hM : Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) =
      Real.sqrt (Fintype.card σ₀) * Real.sqrt ((r : ℝ) + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    exact Real.sqrt_mul (Nat.cast_nonneg _) _
  have hs1 : 1 ≤ Real.sqrt (Fintype.card σ₀ : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast h_card_eq_degree)
  have height_eq_one_when_in_ring : 1 ≤ Real.sqrt ((r : ℝ) + 1) := Real.one_le_sqrt.mpr (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
  have h_rprime_le_card : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hu : sc.T ^ (-(9 / 10 : ℝ)) ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have t_in_weight_le : 1 / sc.T ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_inv_bound_3 : 1 / h ≤ sc.T ^ (-(1 / 2 : ℝ)) :=
    le_trans (one_div_le_one_div_of_le valuation_subring_integral (by linarith)) t_in_weight_le
  have h_rpow_nonneg_4 : 0 < Θ ^ A := Real.rpow_pos_of_pos h_cast_nonneg_4 A
  have hA2 : Θ ^ (A + 1) ≤ sc.T ^ (1 / 2 : ℝ) := by
    have h5 := Real.rpow_le_rpow (by positivity) (h_scaled_bound_le_threshold _ h_chart_def) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_mul h_cast_nonneg_4.le, show (2 * A + 2) * (1 / 2 : ℝ) = A + 1 by ring] at h5
  have coeff_map_2 : Θ ^ (A + 1) = Θ ^ A * Θ := by rw [Real.rpow_add h_cast_nonneg_4, Real.rpow_one]
  have homogeneous_ideal_mem : 100 * Θ ^ A ≤ sc.T ^ (1 / 2 : ℝ) := by
    have h5 : 100 * Θ ^ A ≤ Θ ^ A * Θ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left h_theta_ge_100 h_rpow_nonneg_4.le
    linarith
  have hτ : 100 * sc.T ^ (-(1 / 2 : ℝ)) ≤ Θ ^ (-A) := by
    rw [Real.rpow_neg valuation_subring_integral.le, Real.rpow_neg h_cast_nonneg_4.le]
    have field_descent_to_polynomial : 0 < sc.T ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos valuation_subring_integral _
    calc 100 * (sc.T ^ (1 / 2 : ℝ))⁻¹ = 100 / sc.T ^ (1 / 2 : ℝ) := by ring
      _ ≤ 100 / (100 * Θ ^ A) := div_le_div_of_nonneg_left (by norm_num) (by positivity) homogeneous_ideal_mem
      _ = (Θ ^ A)⁻¹ := by field_simp
  have hv₁ : 100 * Θ ^ (-(A + 1)) ≤ Θ ^ (-A) := by
    rw [show -(A + 1) = -A + (-1) by ring, Real.rpow_add h_cast_nonneg_4, Real.rpow_neg_one]
    have h5 : Θ⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h_theta_ge_100
    have reduction_coordinate_height_dichotomy : 0 < Θ ^ (-A) := Real.rpow_pos_of_pos h_cast_nonneg_4 _
    have h7 : Θ ^ (-A) * Θ⁻¹ ≤ Θ ^ (-A) * (100 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h5 reduction_coordinate_height_dichotomy.le
    linarith
  have h_rpow_nonneg_5 : 0 ≤ Θ ^ (-(A + 1)) := (Real.rpow_pos_of_pos h_cast_nonneg_4 _).le
  have key := approximation_error_bounds_2.algebraic_inequality_bound_approximation_error_bounds_4 (r := (r : ℝ)) (C := C) (C₄ := C₄) (ε := ε) (o := o) (h := h) (T := sc.T)
    (s := Real.sqrt (Fintype.card σ₀)) (t := Real.sqrt ((r : ℝ) + 1)) (u := sc.T ^ (-(9 / 10 : ℝ)))
    (v := Θ ^ (-A)) (v₁ := Θ ^ (-(A + 1))) (τ := sc.T ^ (-(1 / 2 : ℝ))) h_rprime_le_card h_transfer_bound (by linarith) hε0 h_o_nonneg hs1 height_eq_one_when_in_ring
    valuation_subring_integral height_bound_with_discriminant_height_and_lattice_definitions hu t_in_weight_le h_inv_bound_3 hτ hv₁ h_rpow_nonneg_5
  have hcoe : (((10 * (r : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) = (10 * (r : ℝ))⁻¹ := by push_cast; ring
  rw [hcoe, hM, heI]
  refine le_trans (le_of_eq ?_) key
  ring

end spectral_character_approximation.sieve_construction_estimates.approximation_existence_and_power_bounds
