module
public import Proofs.large_param_existence
public import Proofs.smooth_majorant_sieve
public import Proofs.iterative_construction_props
public import Proofs.compression_bound_index
public import Proofs.threshold_log_bound
public import Proofs.predicate_monotonicity
public import Proofs.log_power_inequality_bounds
public import Proofs.arithmetic_inequality_chain
public import Proofs.arithmetic_log_inequalities
public import Proofs.cardinality_log_power_bounds
public import Proofs.index_compression_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.bounded_index_compression

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.sieve_bootstrap_existence

open Classical

theorem hypothesis_implies_conclusion_bounded_index_compression (hH : additive_combinatorics_sieve.uniform_nonempty_property) (hT : spectral_character_approximation.pairing_pattern_structure.main_complexity_bound_statement) : spectral_character_approximation.sieve_bootstrap_existence.galois_field_major_prop := by
  obtain ⟨h_bound_105, hB⟩ := spectral_character_approximation.Base.main_existence_large_parameter_theorem hH hT
  obtain ⟨h_composite_bound_3, h_compression, K, hK1, hW⟩ := main_compression_bound_bounded_index_compression hH
  refine ⟨max h_bound_105 h_composite_bound_3, 1 / 500, by norm_num, ?_⟩
  intro ce hce C₁ C₂ cg hC₂
  obtain ⟨power_of_two_bound_approximation_framework, hW⟩ := hW ce (le_trans (le_max_right _ _) hce)
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = 8 * |C₁| + 28 := ⟨_, rfl⟩
  have h_c_pos : 0 < C₀ := by rw [hC₀]; positivity
  obtain ⟨x_threshold, c_plus_eps_pos, hB⟩ := hB ce (le_trans (le_max_left _ _) hce) C₀ (1 / 20) h_c_pos (by norm_num) le_rfl
  obtain ⟨C, C', quotient_group_bound, hC', hB⟩ := hB (C₂ + 4)
  have valuation_compat_3 : 0 ≤ C := by linarith
  refine ⟨max 6 (K * (2 * C' + 1)), ?_⟩
  intro ϑ A h_threshold_pos
  obtain ⟨Ab, prod_in_weight_submodule⟩ : ∃ Ab : ℝ, Ab = |A| + 8 * |C₁| + 28 := ⟨_, rfl⟩
  have h_ab_lower_bound : 28 ≤ Ab := by rw [prod_in_weight_submodule]; linarith [abs_nonneg A, abs_nonneg C₁]
  have c_le_ab : C₀ ≤ Ab := by rw [prod_in_weight_submodule, hC₀]; linarith [abs_nonneg A]
  obtain ⟨hb, h_bounded_poly, hB⟩ := hB ϑ Ab h_threshold_pos
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = ⌈2 * |C₁|⌉₊ + 3 := ⟨_, rfl⟩
  have hP1 : 2 * |C₁| + 3 ≤ (P : ℝ) := by
    rw [hP]; push_cast; linarith [Nat.le_ceil (2 * |C₁|)]
  have hP2 : (P : ℝ) ≤ 2 * |C₁| + 4 := by
    rw [hP]; push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * |C₁| by positivity)]
  have h_theta : 1 ≤ P := by omega
  obtain ⟨h_approx_14, h_max_val⟩ : ∃ h_approx_14 : ℕ, h_approx_14 = max h_compression 1 := ⟨_, rfl⟩
  have h_one_le_3 : 1 ≤ h_approx_14 := by rw [h_max_val]; exact le_max_right _ _
  have h_le_max_left : h_compression ≤ h_approx_14 := by rw [h_max_val]; exact le_max_left _ _
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, b₀ = x_threshold + 2 * |C₁| + 8 := ⟨_, rfl⟩
  refine ⟨max hb (max (h_approx_14 * b₀) (2 * Ab)), lt_max_of_lt_left h_bounded_poly, ?_⟩
  intro a
  obtain ⟨h_tower_base, tower_height_base, hB⟩ := hB a
  obtain ⟨b, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ : ∃ b : ℝ, b = b₀ + |a| + |h_tower_base| + 2 * x_threshold + 6 := ⟨_, rfl⟩
  obtain ⟨cS, imag_lower_bound⟩ : ∃ cS : ℕ, cS = power_of_two_bound_approximation_framework + 3000000 + cg + 1 := ⟨_, rfl⟩
  refine ⟨1000 * b + 2 * x_threshold + |h_tower_base| + 2 * |C₁| + 20, max tower_height_base (cS * ⌈b⌉₊), ?_⟩
  intro B
  obtain ⟨b_nonzero, hB⟩ := hB B
  obtain ⟨w_sieve_threshold, -, hS⟩ := spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.exists_threshold_with_log_bound h_approx_14 cS ϑ (10 ^ 6 * (C + P + 2)) B h_threshold_pos h_one_le_3 (by omega)
  obtain ⟨h_dominated_bound, hN⟩ := asymptotic_power_inequalities.dominated_by_power_beyond_threshold h_threshold_pos (max (max (10 ^ 4) (Real.exp 1)) (max C' (max C (4 * K))))
    (max (max (Real.exp 700) (10 ^ 5)) (10 * K))
  refine ⟨max b_nonzero (max w_sieve_threshold h_dominated_bound), ?_⟩
  intro x hx η h_eta_prop eta_ht_eq n hn1 hn2
  have h_alpha_coord_eq : h_dominated_bound ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨x_eq_phi_zero, h_eval_nonzero⟩ := hN x h_alpha_coord_eq
  have h_x_le_shift : (10 : ℝ) ^ 4 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) x_eq_phi_zero
  have h_c_le_x : C' ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) x_eq_phi_zero
  have hc_quotient : C ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) x_eq_phi_zero
  have hKx : 4 * K ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) x_eq_phi_zero
  have hx3 : (3 : ℝ) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hnx : (n : ℝ) ≤ x :=
    hn2.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (0.95 : ℝ) ≤ 1)).trans_eq (Real.rpow_one x))
  have h_sep : max (max (Real.exp 700) (10 ^ 5)) (10 * K) ≤ (n : ℝ) := h_eval_nonzero.trans hn1
  have filtration_weight : (10 : ℝ) ^ 5 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h_sep
  have n_cast_ne_zero : 10 * K ≤ (n : ℝ) := le_trans (le_max_right _ _) h_sep
  have scaled_bound_lower : 700 ≤ Real.log n := by
    have h1 : Real.exp 700 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_sep
    have := Real.log_le_log (Real.exp_pos 700) h1
    rwa [Real.log_exp] at this
  have h_n_leq_2n : 2 ≤ n := by
    have : (2 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have n1_bound : 1 ≤ n := by omega
  have n_ge_one_2 : (1 : ℝ) ≤ n := by exact_mod_cast n1_bound
  have l_pos : 0 ≤ Real.log (n : ℝ) := by linarith
  have h_lift_solution : η ≤ x ^ (-(2 * Ab)) :=
    eta_ht_eq.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_trans (le_max_right _ _) (le_max_right _ _))))
  have h_weight_bounded : η ≤ x ^ (-hb) := eta_ht_eq.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _)))
  have h_eta_in_set : η ≤ x ^ (-((h_approx_14 : ℝ) * b₀)) :=
    eta_ht_eq.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_trans (le_max_left _ _) (le_max_right _ _))))
  have h_cc_nonzero : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) h_eta_prop
  have h_nonvanishing_11 : η ≤ x⁻¹ := by
    refine h_lift_solution.trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_extra_43 : η ≤ 1 / 10 ^ 4 := h_nonvanishing_11.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) h_x_le_shift)
  have eta_le_one : η ≤ 1 := by linarith
  obtain ⟨height_cardinality_instances, eq, eq₁, sc_reaches_one_le, h_eq_two, heq, h_ineq_3, heq2, hB⟩ :=
    hB x (le_trans (le_max_left _ _) hx) η h_eta_prop h_weight_bounded n hn1 hn2
  obtain ⟨h_kappa_ge_one, h_softplus_cont_diff⟩ := asymptotic_power_inequalities.ceiling_log_bound (n := n) n1_bound c_plus_eps_pos.le
  obtain ⟨h_abs_bound_3, h2b⟩ := asymptotic_power_inequalities.clog_two_power_bound h_n_leq_2n h_theta
  obtain ⟨transition_matrix_existence, hX⟩ := asymptotic_power_inequalities.floor_log_over_eta_bound (n := n) n1_bound c_plus_eps_pos.le h_cc_nonzero eta_le_one
  have h_bound_le_b0 : x_threshold + 2 * |C₁| + 8 ≤ b₀ := le_of_eq hb₀.symm
  have corollary_Q : 0 ≤ b := by rw [homogeneous_poly_eval_bound_galois_valuation_analytic_structure, hb₀]; positivity
  have number_field_height_bound_main : 2 * x_threshold + |h_tower_base| + 14 ≤ b := by rw [homogeneous_poly_eval_bound_galois_valuation_analytic_structure, hb₀]; linarith [abs_nonneg C₁, abs_nonneg a]
  have aeval_scaling_result : 2 ≤ b₀ := by rw [hb₀]; linarith [abs_nonneg C₁]
  have b_le_b : b₀ ≤ b := by rw [homogeneous_poly_eval_bound_galois_valuation_analytic_structure]; linarith [abs_nonneg a, abs_nonneg h_tower_base]
  have hab : a ≤ b := by rw [homogeneous_poly_eval_bound_galois_valuation_analytic_structure, hb₀]; linarith [abs_nonneg C₁, abs_nonneg h_tower_base, le_abs_self a]
  have h_ceil_ge_one : 1 ≤ ⌈(x ^ b) ^ 1000⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (pow_pos (Real.rpow_pos_of_pos hx0 b) 1000)).ne'
  have h2h : (10 : ℝ) ^ 5 ≤ 2 ^ Nat.clog 2 (n ^ P) :=
    filtration_weight.trans ((le_self_pow₀ n_ge_one_2 (by omega)).trans h_abs_bound_3)
  have log_height_upper_bound_height_bounds_and_monotonicity := asymptotic_power_inequalities.log_and_exp_bounds_by_power hx3 n1_bound hnx c_plus_eps_pos.le valuation_compat_3 hc_quotient hP2 h2b h_bound_le_b0
  have hnm := asymptotic_power_inequalities.card_and_log_bounds_by_power (κ := ⌈((n : ℝ) ^ (-x_threshold))⁻¹ ^ 2⌉₊) (N := height_cardinality_instances) (by linarith) n1_bound hnx c_plus_eps_pos.le h_softplus_cont_diff
    h_eq_two hC' h_c_le_x number_field_height_bound_main
  have hG : (⌈C₂ * Real.log n⌉₊ : ℝ) + 1 ≤ C₂ * Real.log n + 2 := by
    linarith [Nat.ceil_lt_add_one (mul_nonneg hC₂ l_pos)]
  have h_weyl_norm : Nonempty (bounded_index_subtype (1 / 20) n (Nat.clog 2 (n ^ P))) := nonempty_bounded_index_compression h2h
  refine ⟨n, Fin ⌈(x ^ b) ^ 1000⌉₊ × product_with_bounded_index (Fin ⌈((n : ℝ) ^ (-x_threshold))⁻¹ ^ 2⌉₊ × Fin height_cardinality_instances) (1 / 20) n
      (Nat.clog 2 (n ^ P)), inferInstance, inferInstance,
    ⟨(⟨0, h_ceil_ge_one⟩, ((⟨0, h_kappa_ge_one⟩, ⟨0, sc_reaches_one_le⟩), Classical.choice h_weyl_norm))⟩,
    fun α => count_from_product_element η (1 / 20) n (Nat.clog 2 (n ^ P)) α.2, ⌈C₂ * Real.log n⌉₊, 6 * n,
    by linarith, le_rfl, ?_, ?_, fun ℓ k => count_bounded_by_r _ _ _ _ ℓ.2 k, ?_, Nat.le_ceil _, ?_, ?_, ?_⟩
  · intro ℓ k hk
    exact holds_for_count h_cc_nonzero (by norm_num) (by norm_num) ℓ.2 k hk
  · have hp := for_small_eta (Φ := Fin ⌈((n : ℝ) ^ (-x_threshold))⁻¹ ^ 2⌉₊ × Fin height_cardinality_instances) (h₀ := Nat.clog 2 (n ^ P)) h_cc_nonzero h_extra_43 n1_bound
    exact ⟨fun ℓ k h1 h2 => hp.1 ℓ.2 k h1 h2, fun ℓ k hk => hp.2 ℓ.2 k hk⟩
  · exact asymptotic_power_inequalities.card_D_le_S (by linarith) n1_bound hnx c_plus_eps_pos.le corollary_Q h_softplus_cont_diff h_eq_two hP2 h2b
      (Nat.ceil_lt_add_one (pow_nonneg (Real.rpow_nonneg hx0.le b) 1000)).le
  · linarith [hG, mul_nonneg hC₂ l_pos]
  · exact (asymptotic_power_inequalities.log_product_le_pow hK1 hC' n1_bound (by linarith)).2
  intro w sc h hs eval2_homogeneous_scaling_compatible_embedding_lifting
  subst eval2_homogeneous_scaling_compatible_embedding_lifting
  have hsB : sieve_certificate_structure ce tower_height_base B x sc h := spectral_character_approximation.main_sieve_estimate.grid_index_bounds.predicate_monotone_in_c_grid_index_bounds hx1 (le_max_left _ _) hs
  have hsS : sieve_certificate_structure ce (cS * ⌈b⌉₊) B x sc h := spectral_character_approximation.main_sieve_estimate.grid_index_bounds.predicate_monotone_in_c_grid_index_bounds hx1 (le_max_right _ _) hs
  obtain ⟨hSt, hKs⟩ := hS (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx) hsS hn1 hn2 aeval_scaling_result b_le_b hab
    h_eta_prop h_eta_in_set hnm.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have norm_le_one_2 : (1 : ℝ) ≤ h := (one_le_pow₀ analytic_approx).trans hsS.t_pow_le_h
  have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) ≤ h := by linarith
  have h_mem_t : 1 ≤ Real.log (h * sc.T) := by
    have h1 : Real.exp 1 ≤ h * sc.T := by
      have := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ sc.T) norm_le_one_2
      linarith [Real.exp_one_lt_d9, sc.sc_T_lower_bound]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have h_mono_2 := spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.partial_rref_form.mono hx1 (show power_of_two_bound_approximation_framework ≤ cS by omega) h_le_max_left le_rfl hSt
  have height_of_finite_family_nonneg : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
  obtain ⟨ci⟩ := hB w sc h (2 / 5 * sc.T ^ (1 / 1000 : ℝ)) hsB le_rfl (by omega) (by linarith) le_rfl
  have hcop := asymptotic_power_inequalities.theta_T_triple_inequality hSt.step.ge (show 3000000 ≤ cS by omega) hSt.step.pow_le
  have infimum_related_value := asymptotic_power_inequalities.arithmetic_inequalities_chain (G := ⌈C₂ * Real.log sc.n⌉₊) hC₂ c_plus_eps_pos.le scaled_bound_lower h_ineq_3 (Real.exp_pos _) hX hG
  have box_extension_bound := asymptotic_power_inequalities.cost_function_inequality hx1 n1_bound hnx hK1 n_cast_ne_zero hP1 hP2 h_abs_bound_3 h2b hC₀.ge c_le_ab h_cc_nonzero h_lift_solution
  have ideal_restriction_norm_bound := asymptotic_power_inequalities.main_estimate_convolution_bound hx1 (by linarith) hKx hnx h2b hP2 prod_in_weight_submodule.ge h_cc_nonzero h_lift_solution
  haveI : Nonempty (Fin ⌈((sc.n : ℝ) ^ (-x_threshold))⁻¹ ^ 2⌉₊ × Fin height_cardinality_instances) := ⟨(⟨0, h_kappa_ge_one⟩, ⟨0, sc_reaches_one_le⟩)⟩
  refine ⟨asymptotic_power_inequalities.log_inequality_bound_arithmetic_log_power_inequalities analytic_approx norm_le_one_2 (show cg + 1 ≤ cS by omega) hSt.log_bound_31 h_n_leq_2n, ?_⟩
  refine asymptotic_power_inequalities.predicate_monotone_in_parameters_arithmetic_log_power_inequalities height_bound_with_discriminant_height_and_lattice_definitions (asymptotic_power_inequalities.log_product_le_pow hK1 hC' n1_bound (by linarith)).1 le_rfl hcop.2.1
    (box_extension_bound.trans (Real.rpow_le_rpow_of_exponent_le n_ge_one_2 (neg_le_neg (le_abs_self C₁)))) hcop.2.2
    (ideal_restriction_norm_bound.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_abs_self A))))
    (hW (x := x) (witt_vector_root_data := x ^ b₀) (Θ := x ^ b) (h₀ := Nat.clog 2 (sc.n ^ P)) (N := ⌈(x ^ b) ^ 1000⌉₊)
      (G := ⌈C₂ * Real.log sc.n⌉₊) (eq := eq) (eq₁ := eq₁) (e'' := eq₁ - 3 * (1200 * sc.n) - 6 * sc.n)
      (lie_algebra_map_structure := C' * (sc.n : ℝ) ^ 2 * Real.log sc.n) (r_real := C' * sc.n * Real.log sc.n)
      hx1 h_mono_2 ⟨by linarith, by norm_num, by norm_num, h_cc_nonzero, by linarith, n1_bound, transition_matrix_existence⟩ transition_matrix_existence (hX.trans log_height_upper_bound_height_bounds_and_monotonicity.2.2) ci
      (by linarith) (by linarith) (by positivity) hnm.2.1 ?d0 ?formal_derivative_coeffwise ?e0 (le_of_eq (by ring))
      (Real.rpow_nonneg (by linarith) _) (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num))
      (Real.sqrt_nonneg _) ?v0 ?modular_function_lifted_from_index hnm.2.2.2 (Real.rpow_nonneg hx0.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)) (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_le_one_of_one_le_of_nonpos n_ge_one_2 (by linarith)) (heq2.trans log_height_upper_bound_height_bounds_and_monotonicity.1) heq (infimum_related_value.2.2.2.trans heq)
      (by rw [at_one_twentieth]; exact infimum_related_value.1) infimum_related_value.2.1 infimum_related_value.2.2.1
      (asymptotic_power_inequalities.eq_logT_sq_le_n_sq hx3 hnx n1_bound valuation_compat_3 heq2 norm_le_one_2 analytic_approx (by linarith [(Nat.cast_nonneg P : (0 : ℝ) ≤ P)]) hKs) (Nat.le_ceil _) hcop.1 h2h log_height_upper_bound_height_bounds_and_monotonicity.2.1
      (asymptotic_power_inequalities.log_bound_n_lower hx3 hnx n1_bound h2b h_mem_t (by linarith [(Nat.cast_nonneg P : (0 : ℝ) ≤ P)]) hKs)
      (box_extension_bound.trans (Real.rpow_le_one_of_one_le_of_nonpos n_ge_one_2 (neg_nonpos.mpr (abs_nonneg _))))
      (ideal_restriction_norm_bound.trans (Real.rpow_le_one_of_one_le_of_nonpos hx1 (neg_nonpos.mpr (abs_nonneg _)))))
  case d0 => exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC'.le height_bound_with_discriminant_height_and_lattice_definitions) (Nat.cast_nonneg _)) (sq_nonneg _)) l_pos
  case formal_derivative_coeffwise =>
    calc _ = h * (C' * (Fintype.card ((Fin ⌈((sc.n : ℝ) ^ (-x_threshold))⁻¹ ^ 2⌉₊ × Fin height_cardinality_instances) × Fin (sc.n + 1)) : ℝ) *
          (sc.n : ℝ) ^ 2 * Real.log sc.n) := by ring
      _ ≤ h * x ^ b := mul_le_mul_of_nonneg_left hnm.2.2.1 height_bound_with_discriminant_height_and_lattice_definitions
  case e0 => exact mul_nonneg (mul_nonneg hC'.le (sq_nonneg _)) l_pos
  case v0 => exact mul_nonneg (mul_nonneg hC'.le (Nat.cast_nonneg _)) l_pos
  case modular_function_lifted_from_index =>
    rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (mul_nonneg hC'.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) l_pos)]
    exact le_of_eq (by ring)

end spectral_character_approximation.main_sieve_estimate.bounded_index_compression
