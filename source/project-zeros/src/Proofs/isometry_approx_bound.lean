module

public import Proofs.exponential_interval_sieve
public import Proofs.sieve_weight_constructions
public import Proofs.arc_approximation_bounds
public import Proofs.cone_approximation_bounds
public import Proofs.measurable_set_filter_bound
public import Proofs.sieve_approximation_bounds_7
public import Proofs.filter_sum_indicator
public import Proofs.kappa_exponent_lower_bounds
public import Proofs.sieve_auxiliary_monotone
public import Proofs.cone_divergence_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.arc_approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

theorem distance_lower_bound_via_isometry {Y X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] [MetricSpace Y] [normed_smul_metric_space Y]
    [katet_metric_space Y] (ι : Y → X) (hι : ∀ u v, inner_product_form (ι u) (ι v) = inner_product_form u v) {a b : X} {x g : Y} {ϖ : ℝ≥0}
    (hϖ : 0 < (ϖ : ℝ)) {L δ M : ℝ} (hL : L * ϖ ≤ inner_product_form x g) (ha : dist a (ι (ϖ⁻¹ • x)) ≤ δ)
    (hb : dist b (ι g) ≤ δ) (hna : norm_from_origin a ≤ M) (hnb : norm_from_origin b ≤ M) :
    L - (δ * M + (M + δ) * δ) ≤ inner_product_form a b := by
  have i_two_ge_one := cross_inner_product_approx a b (ι g)
  have alpha_plus_three_le_two_pow_i_two := cross_inner_product_approx (ι g) a (ι (ϖ⁻¹ • x))
  rw [inner_symm_normed_cone_structure (ι g) a, inner_symm_normed_cone_structure (ι g) (ι (ϖ⁻¹ • x)), hι, inner_smul_left_nnreal] at alpha_plus_three_le_two_pow_i_two
  have hng : norm_from_origin (ι g) ≤ M + δ := by
    have h1 : norm_from_origin (ι g) ≤ dist (ι g) b + norm_from_origin b := by
      show dist (ι g) 0 ≤ dist (ι g) b + dist b 0
      exact dist_triangle _ _ _
    rw [dist_comm] at h1
    linarith
  have h_neg_a_ne_zero : 0 ≤ norm_from_origin a := dist_nonneg
  have h_pairwise_ord : 0 ≤ norm_from_origin (ι g) := dist_nonneg
  have moller_column_decomposition : 0 ≤ dist b (ι g) := dist_nonneg
  have modular_difference_expression_derivative : 0 ≤ dist a (ι (ϖ⁻¹ • x)) := dist_nonneg
  have inverse_bound : L ≤ ((ϖ⁻¹ : ℝ≥0) : ℝ) * inner_product_form x g := by
    rw [NNReal.coe_inv, le_inv_mul_iff₀ hϖ]
    linarith [mul_comm L (ϖ : ℝ)]
  have e1 : norm_from_origin a * dist b (ι g) ≤ M * δ := mul_le_mul hna hb moller_column_decomposition (h_neg_a_ne_zero.trans hna)
  have e2 : norm_from_origin (ι g) * dist a (ι (ϖ⁻¹ • x)) ≤ (M + δ) * δ := mul_le_mul hng ha modular_difference_expression_derivative (h_pairwise_ord.trans hng)
  have a1 := (abs_le.mp i_two_ge_one).1
  have a2 := (abs_le.mp alpha_plus_three_le_two_pow_i_two).1
  linarith

theorem main_approximation_bound_arc_approximation_bounds (hH : uniform_nonempty_property) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : sieve_parameter_context, filter_condition_structure c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], modulus_growth_condition_sieve_constructions ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.field_sieve_data sc' (Q' i) (Cone.truncate_at_j sc'.n ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator fun _ => (1 : ℝ≥0))),
    ∀ J' : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q' α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α),
    ∀ B : product_finite_type → ultrametric_germ_davenport (κ := κ) Q', uniform_random_variable B →
      sc.ω.weight_exception_sum_bound (1 / 2) fun P =>
        5 * κ * (triangular_number_shifted m : ℝ) * (combined_subspace - ε / 2) - 1 / 2 ≤ inner_product_form (w.A.field_map P ((sieve_construction (κ := κ) ϖ R' K).Y B)) (w.A.field_map P ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B)) := by
  obtain ⟨kernel_zero_submodule, mv_poly_add_coeff, ha⟩ := combined_arc_estimates hH
  obtain ⟨multilinear_expansion_multilinear_expansion_and_weighted_bounds_3, hj⟩ := filter_sum_approximation.main_approximation_existence_filter_sum_approximation
  obtain ⟨algebraic_height_bounds_3, cs, hs⟩ := filter_sum_approximation.main_approximation_theorem_filter_sum_approximation hH
  obtain ⟨ce, he⟩ := exists_exponent_controlling_polynomial (kernel_zero_submodule + 1) (kernel_zero_submodule + 1)
  refine ⟨kernel_zero_submodule + algebraic_height_bounds_3, mv_poly_add_coeff + multilinear_expansion_multilinear_expansion_and_weighted_bounds_3 + cs + ce + 10, ?_⟩
  intro w sc g hE ε Θ r κ m N valuation_bound_submodule_2 ϖ i₀ kl uniform_zero_bound hS R' choose_r_prime h_r_prime_ge_two sc' h_k_exists_2 hω hT hG hn Q' h_q_prime_pos_2 max_reverse_upper_2 h_last_component_45 K J' B hB
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := hS.hundred_le_Theta
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have theta_power_bound_4 : ∀ c', c' ≤ mv_poly_add_coeff + multilinear_expansion_multilinear_expansion_and_weighted_bounds_3 + cs + ce + 10 → Θ ^ c' ≤ sc.T :=
    fun c' h => (pow_le_pow_right₀ h_defect_lower_bound h).trans hS.theta_power_le_threshold
  have beta_in_t : sc.T ^ (mv_poly_add_coeff + multilinear_expansion_multilinear_expansion_and_weighted_bounds_3 + cs + ce + 10) ≤ g.β := hE.beta_T_bounds.2.2.2.1
  have h_beta_lower : (100 : ℝ) ≤ g.β := le_trans h_sc_lower_bound (le_trans (le_self_pow₀ analytic_approx (by omega)) beta_in_t)
  have h_product_ge_one : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hlo : (g.β * sc.T) ^ (mv_poly_add_coeff + multilinear_expansion_multilinear_expansion_and_weighted_bounds_3 + cs + ce + 10) ≤ sc.lo := hE.beta_T_bounds.2.2.2.2.1
  have bilinear_form_add_left_pointwise_product_bilinear_shift : modulus_growth_condition_sieve_constructions ((g.β * sc.T) ^ mv_poly_add_coeff) Q' := max_reverse_upper_2.mono (pow_le_pow_right₀ h_product_ge_one (by omega))
  have bilinear_form_sub_left : modulus_growth_condition_sieve_constructions ((g.β * sc.T) ^ cs) Q' := max_reverse_upper_2.mono (pow_le_pow_right₀ h_product_ge_one (by omega))
  obtain ⟨-, -, hnx, hny⟩ := ha w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl uniform_zero_bound (hS.mono (by omega) (by omega))
    R' choose_r_prime h_r_prime_ge_two sc' (h_k_exists_2.mono (by omega)) hω hT hG hn Q' bilinear_form_add_left_pointwise_product_bilinear_shift h_last_component_45 K J' B hB
  have hmn : m ≤ sc.n := hS.m_le_r.trans hS.r_le_n
  have h_m_le_theta : (m : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.m_le_r).trans hS.r_le
  have hj' := hj w sc g (hE.mono (by omega)) Θ h_theta_ge_100 (theta_power_bound_4 multilinear_expansion_multilinear_expansion_and_weighted_bounds_3 (by omega)) κ m h_m_le_theta hS.kappa_le_theta_3 Q'
    (filter_sum_approximation.filter_sum_indicator g m i₀ kl uniform_zero_bound) J' B hB
  have hs' := hs w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl uniform_zero_bound (hS.mono (by omega) (by omega))
    R' choose_r_prime h_r_prime_ge_two sc' (h_k_exists_2.mono (by omega)) hω hT hG hn Q' bilinear_form_sub_left h_last_component_45 K B hB
  have h_he_result := he sc Θ h_theta_ge_100 (theta_power_bound_4 ce (by omega))
  have h_tail_sum_le : zmod_equidistribution_main.sieve_decay_power sc 4 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := sieve_auxiliary_monotone_in_k sc 4
  have h_bound_40e : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := by unfold zmod_equidistribution_main.sieve_decay_power; positivity
  have tail_sum_le_one : zmod_equidistribution_main.sieve_decay_power sc 4 ≤ 1 := sc9_le_one sc 4
  have v_le_bound_expr : zmod_equidistribution_main.sieve_decay_power sc 4 * Θ ^ kernel_zero_submodule + (Θ ^ kernel_zero_submodule + zmod_equidistribution_main.sieve_decay_power sc 4) * zmod_equidistribution_main.sieve_decay_power sc 4 ≤ 1 / 2 := by
    have house_pow_le_pow_house : Θ ^ (kernel_zero_submodule + 1) = Θ ^ kernel_zero_submodule * Θ := pow_succ Θ kernel_zero_submodule
    have valuation_compat_3 : 0 ≤ Θ ^ kernel_zero_submodule := by positivity
    have spectrum_map_comp : 1 ≤ Θ ^ kernel_zero_submodule := one_le_pow₀ h_defect_lower_bound
    have h5 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := h_bound_40e.trans h_tail_sum_le
    have reduction_coordinate_height_dichotomy : zmod_equidistribution_main.sieve_decay_power sc 5 * (Θ ^ kernel_zero_submodule * Θ) ≤ 1 / 3 := by
      have h := h_he_result
      rw [house_pow_le_pow_house] at h
      have e : zmod_equidistribution_main.sieve_decay_power sc 5 * (1 + Θ ^ kernel_zero_submodule * Θ + 2 * (Θ ^ kernel_zero_submodule * Θ)) =
          zmod_equidistribution_main.sieve_decay_power sc 5 + 3 * (zmod_equidistribution_main.sieve_decay_power sc 5 * (Θ ^ kernel_zero_submodule * Θ)) := by ring
      rw [e] at h
      linarith
    have h7 : zmod_equidistribution_main.sieve_decay_power sc 5 * Θ ^ kernel_zero_submodule ≤ 1 / 300 := by
      have h1 : zmod_equidistribution_main.sieve_decay_power sc 5 * Θ ^ kernel_zero_submodule * 100 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 * Θ ^ kernel_zero_submodule * Θ :=
        mul_le_mul_of_nonneg_left h_theta_ge_100 (by positivity)
      have e2 : zmod_equidistribution_main.sieve_decay_power sc 5 * (Θ ^ kernel_zero_submodule * Θ) = zmod_equidistribution_main.sieve_decay_power sc 5 * Θ ^ kernel_zero_submodule * Θ := by ring
      linarith
    have z_sub_x_ne_zero : zmod_equidistribution_main.sieve_decay_power sc 5 ≤ 1 / 300 := by
      have := le_mul_of_one_le_right h5 spectrum_map_comp
      linarith
    have h_sub_ne_zero : zmod_equidistribution_main.sieve_decay_power sc 4 * Θ ^ kernel_zero_submodule ≤ 1 / 300 := le_trans (mul_le_mul_of_nonneg_right h_tail_sum_le valuation_compat_3) h7
    have eval_sum_result : zmod_equidistribution_main.sieve_decay_power sc 4 ≤ 1 / 300 := h_tail_sum_le.trans z_sub_x_ne_zero
    have hd_one_one : zmod_equidistribution_main.sieve_decay_power sc 4 * zmod_equidistribution_main.sieve_decay_power sc 4 ≤ zmod_equidistribution_main.sieve_decay_power sc 4 * 1 := mul_le_mul_of_nonneg_left tail_sum_le_one h_bound_40e
    have eval_rename_sum_inr_eq_aeval_map : zmod_equidistribution_main.sieve_decay_power sc 4 * Θ ^ kernel_zero_submodule + (Θ ^ kernel_zero_submodule + zmod_equidistribution_main.sieve_decay_power sc 4) * zmod_equidistribution_main.sieve_decay_power sc 4 =
        2 * (zmod_equidistribution_main.sieve_decay_power sc 4 * Θ ^ kernel_zero_submodule) + zmod_equidistribution_main.sieve_decay_power sc 4 * zmod_equidistribution_main.sieve_decay_power sc 4 := by ring
    linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have hτ1 : sc.τ ≤ 1 := by
    have he : sc.e / sc.T ≤ 1 := by
      rw [div_le_one valuation_subring_integral]
      linarith [sc.linear_log_cubic_bound, (div_le_one valuation_subring_integral).mpr analytic_approx, show 1 / sc.T ≤ 1 from (div_le_one valuation_subring_integral).mpr analytic_approx]
    exact sc.tau_le_bound_2.trans (pow_le_one₀ (div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le) he)
  have h_scaled_bound_le_threshold : Θ ≤ sc.T := by simpa using theta_power_bound_4 1 (by omega)
  have scaled_t_bound : 100 * sc.T ≤ g.β * sc.T := mul_le_mul_of_nonneg_right h_beta_lower valuation_subring_integral.le
  have h_beta_times_t : 100 ≤ g.β * sc.T := by linarith
  have pow_le_pow_scaled : sc.T ≤ g.β * sc.T := by linarith
  have h_beta_t_le_lo : g.β * sc.T < sc.lo := by
    have h1 : g.β * sc.T < (g.β * sc.T) ^ 2 := by
      have h_coeff_eq_5 : 1 < g.β * sc.T := by linarith
      calc g.β * sc.T = g.β * sc.T * 1 := (mul_one _).symm
        _ < g.β * sc.T * (g.β * sc.T) := mul_lt_mul_of_pos_left h_coeff_eq_5 (by linarith)
        _ = (g.β * sc.T) ^ 2 := (sq _).symm
    have h2 : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ (mv_poly_add_coeff + multilinear_expansion_multilinear_expansion_and_weighted_bounds_3 + cs + ce + 10) := pow_le_pow_right₀ h_product_ge_one (by omega)
    linarith
  have h_cc_nonzero := g.h_eta_pos_4
  have hε0 := hS.ε_pos
  have corollary_Q := g.beta_pos_x
  have h_exp_nilpotent : 0 < Real.exp (i₀ * g.η) := Real.exp_pos _
  have h_poly_ineq_6 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have h_varpi_ne_zero : (0 : ℝ) < ϖ := by rw [hS.approx_weight_eq]; positivity
  have five_varpi_eq : ((5 * ϖ : ℝ≥0) : ℝ) = 2 * (g.β * Real.exp (i₀ * g.η)) := by push_cast; rw [hS.approx_weight_eq]; ring
  have h_pos_zero_two : (1 : ℝ≥0) ≤ 5 * ϖ := by
    have : (1 : ℝ) ≤ ((5 * ϖ : ℝ≥0) : ℝ) := by
      rw [five_varpi_eq]
      have := le_mul_of_one_le_right corollary_Q.le h_poly_ineq_6
      linarith
    exact_mod_cast this
  have h_coeff_integrality : 2 ≤ Real.exp (uniform_zero_bound * g.η) := by
    have h1 : Real.log 2 / g.η ≤ uniform_zero_bound := by rw [hS.lattice_param_eq]; exact Nat.le_ceil _
    have h2 : Real.log 2 ≤ uniform_zero_bound * g.η := by rwa [div_le_iff₀ h_cc_nonzero] at h1
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr h2
  have exists_compatible_beta : Real.exp (-(kl * g.η)) ≤ ε := by
    have h1 : Real.log ε⁻¹ / g.η ≤ kl := by rw [hS.perm_commutes_with_indexing]; exact Nat.le_ceil _
    have h2 : Real.log ε⁻¹ ≤ kl * g.η := by rwa [div_le_iff₀ h_cc_nonzero] at h1
    rw [Real.log_inv] at h2
    calc Real.exp (-(kl * g.η)) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr (by linarith)
      _ = ε := Real.exp_log hε0
  have exp_split_product : Real.exp (((i₀ + uniform_zero_bound : ℕ) : ℝ) * g.η) = Real.exp (i₀ * g.η) * Real.exp (uniform_zero_bound * g.η) := by
    rw [← Real.exp_add]; push_cast; ring_nf
  have exp_split_product_2 : Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η) = Real.exp (i₀ * g.η) * Real.exp (-(kl * g.η)) := by
    rw [← Real.exp_add, Nat.cast_sub hS.span_bound_via_scaled_vectors]; ring_nf
  have bound_monotone_exponent : ((5 * ϖ : ℝ≥0) : ℝ) ≤ g.β * Real.exp (((i₀ + uniform_zero_bound : ℕ) : ℝ) * g.η) := by
    rw [five_varpi_eq, exp_split_product]
    have h := mul_le_mul_of_nonneg_left h_coeff_integrality (by positivity : (0 : ℝ) ≤ g.β * Real.exp (i₀ * g.η))
    calc 2 * (g.β * Real.exp (i₀ * g.η)) = g.β * Real.exp (i₀ * g.η) * 2 := by ring
      _ ≤ g.β * Real.exp (i₀ * g.η) * Real.exp (uniform_zero_bound * g.η) := h
      _ = g.β * (Real.exp (i₀ * g.η) * Real.exp (uniform_zero_bound * g.η)) := by ring
  have h_equiv_2 : g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η) ≤ ε / 2 * ((5 * ϖ : ℝ≥0) : ℝ) := by
    rw [five_varpi_eq, exp_split_product_2]
    have h := mul_le_mul_of_nonneg_left exists_compatible_beta (by positivity : (0 : ℝ) ≤ g.β * Real.exp (i₀ * g.η))
    calc g.β * (Real.exp (i₀ * g.η) * Real.exp (-(kl * g.η)))
        = g.β * Real.exp (i₀ * g.η) * Real.exp (-(kl * g.η)) := by ring
      _ ≤ g.β * Real.exp (i₀ * g.η) * ε := h
      _ = ε / 2 * (2 * (g.β * Real.exp (i₀ * g.η))) := by ring
  have hsub : Set.Ioc (ε / 2 * ((5 * ϖ : ℝ≥0) : ℝ)) ((5 * ϖ : ℝ≥0) : ℝ) ⊆ filter_union_over_range g i₀ kl uniform_zero_bound := by
    rintro μ ⟨h1, h2⟩
    exact ⟨lt_of_le_of_lt h_equiv_2 h1, h2.trans bound_monotone_exponent⟩
  have h_bdd_support : g.β * Real.exp (((i₀ + uniform_zero_bound : ℕ) : ℝ) * g.η) ≤ g.β * sc.T := by
    have hK : ((i₀ + uniform_zero_bound : ℕ) : ℝ) * g.η ≤ g.K * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hS.h_i0_plus_w_le_k) h_cc_nonzero.le
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hK).trans hE.beta_T_bounds.2.2.1) corollary_Q.le
  have h_exp_growth_2 : 1 < g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η) := by
    have h := Real.one_le_exp (by positivity : (0 : ℝ) ≤ ((i₀ - kl : ℕ) : ℝ) * g.η)
    have := le_mul_of_one_le_right corollary_Q.le h
    linarith
  have hmeas : MeasurableSet (filter_union_over_range g i₀ kl uniform_zero_bound) := by unfold filter_union_over_range; exact measurableSet_Ioc
  have hhi : ∀ (i : Fin (m + 1)) (j : ℕ) (μ : ℝ), μ ∈ Set.Ioc (((5 * ϖ : ℝ≥0) : ℝ) / 2) ((5 * ϖ : ℝ≥0) : ℝ) →
      (i : ℕ) + j < m → 1 ≤ filter_sum_approximation.filter_sum_indicator g m i₀ kl uniform_zero_bound i j μ := by
    rintro i j μ ⟨h1, h2⟩ hij
    refine filter_sum_approximation.filter_sum_ge_one_upper_range g ⟨?_, h2.trans bound_monotone_exponent⟩ hij
    rw [five_varpi_eq] at h1
    linarith
  have h_log_ratio : ∀ (i : Fin (m + 1)) (j : ℕ) (μ : ℝ),
      μ ∈ Set.Ioc (ε / 2 * ((5 * ϖ : ℝ≥0) : ℝ)) (((5 * ϖ : ℝ≥0) : ℝ) / 2) →
      j < m → 1 ≤ filter_sum_approximation.filter_sum_indicator g m i₀ kl uniform_zero_bound i j μ := by
    rintro i j μ ⟨h1, h2⟩ hj
    refine filter_sum_approximation.filter_sum_ge_one_lower_range g ⟨lt_of_le_of_lt h_equiv_2 h1, ?_⟩ hj
    rw [five_varpi_eq] at h2
    linarith
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω hs' hj') (by norm_num) ?_
  rintro P hP ⟨hPs, h_coset_prop⟩
  have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
  obtain ⟨h_lo_le_p, h_diag⟩ := sc.scaled_component_has P hP
  have h_exists_bounded : sc.lo ≤ ((P : ℕ) : ℝ) := by exact_mod_cast h_lo_le_p
  have mul_le_mul_right_3 : m < (P : ℕ) := by
    have : (m : ℝ) < ((P : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have h_p_large : 20 / (ε / 2) < ((P : ℕ) : ℝ) := by
    have e : 20 / (ε / 2) = 40 * ε⁻¹ := by field_simp; ring
    rw [e]
    have := hS.approx_weighted_bound
    linarith
  have complex_structure_sq : filter_union_over_range g i₀ kl uniform_zero_bound ⊆ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p (P : ℕ) := by
    rw [w.rational_linear_map_integrality.1 (P : ℕ)]
    rintro μ ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have q_pos_3 : ∀ α : is_norm_on_R2 κ m, (0 : ℝ) < Q' α.2 := fun α => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hQP : ∀ α : is_norm_on_R2 κ m, (((P : ℕ) : ℝ) ^ sc.n) ≤ sc.τ / 10 * Q' α.2 := by
    intro α
    have hh := (J' α).hat
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_diag _
    linarith
  obtain ⟨E, trunc_error_bound, sorted_enumeration_tail⟩ := independent_mod_reduction (q := fun α : is_norm_on_R2 κ m => Q' α.2)
    (X := fun α o => B o α) hB (m := (P : ℕ) ^ sc.n) (fun α => by
      have h1 := hQP α
      have h2 : ((P : ℕ) : ℝ) ^ sc.n ≤ Q' α.2 :=
        calc ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ / 10 * Q' α.2 := h1
          _ ≤ 1 * Q' α.2 := mul_le_mul_of_nonneg_right (by linarith [hτ1, sc.tau_positive_2]) (q_pos_3 α).le
          _ = Q' α.2 := one_mul _
      exact_mod_cast h2)
  have span_eps_eq_span_h : valid_modular_assignment sc.τ E (fun α o => ((B o α).val : ℤ)) := by
    refine ⟨trunc_error_bound, fun α => (sorted_enumeration_tail α).trans ?_⟩
    rw [div_le_iff₀ (q_pos_3 α)]
    push_cast
    have h1 := hQP α
    have h2 := mul_nonneg sc.tau_positive_2.le (q_pos_3 α).le
    linarith
  have h_mem_z : uniform_random_variable (fun o (k : Fin κ) (i : Fin (m + 1)) => E (k, i) o) :=
    independent_family_measure.indep_equiv_map span_eps_eq_span_h.1 (Equiv.curry (Fin κ) (Fin (m + 1)) (ZMod ((P : ℕ) ^ sc.n)))
  have hxs := hPs h7 (fun o k i => E (k, i) o) span_eps_eq_span_h
  have hxj := h_coset_prop h7 (fun o k i => E (k, i) o) span_eps_eq_span_h
  obtain ⟨hfix, hx'⟩ := filter_sum_approximation.filter_bound_with_measure (w.sys P h7) w.rational_linear_map_integrality h7 mul_le_mul_right_3 sc.n_at_least_one hmn h_mem_z h_pos_zero_two hmeas complex_structure_sq
  have h_lower_bound_19 := filter_lower_bound (w.sys P h7) w.rational_linear_map_integrality h7 mul_le_mul_right_3 sc.n_at_least_one hmn h_mem_z (ε := ε / 2) (by linarith)
    (by linarith [hS.epsilon_upper_bound_one_over_hundred]) h_p_large h_pos_zero_two hmeas hsub complex_structure_sq (filter_sum_approximation.filter_sum_monotone_extension g hmn i₀ kl uniform_zero_bound)
    (filter_sum_approximation.filter_sum_binary g m i₀ kl uniform_zero_bound) hhi h_log_ratio hfix hx'
  have hna : norm_from_origin (w.A.field_map P ((sieve_construction (κ := κ) ϖ R' K).Y B)) ≤ Θ ^ kernel_zero_submodule := by rw [matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4]; exact hnx
  have hnb : norm_from_origin (w.A.field_map P ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y B)) ≤ Θ ^ kernel_zero_submodule := by
    rw [matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4]; exact hny
  have hfin := distance_lower_bound_via_isometry (w.core P).core_morphism_map (fun u v => ((w.core P).embedding_preserves_gram_and_norm u v).1) h_varpi_ne_zero
    (L := 5 * κ * (triangular_number_shifted m : ℝ) * (combined_subspace - ε / 2)) (by
      refine le_of_eq_of_le ?_ h_lower_bound_19
      push_cast
      ring) hxs hxj hna hnb
  calc 5 * κ * (triangular_number_shifted m : ℝ) * (combined_subspace - ε / 2) - 1 / 2
      ≤ 5 * κ * (triangular_number_shifted m : ℝ) * (combined_subspace - ε / 2) -
          (zmod_equidistribution_main.sieve_decay_power sc 4 * Θ ^ kernel_zero_submodule + (Θ ^ kernel_zero_submodule + zmod_equidistribution_main.sieve_decay_power sc 4) * zmod_equidistribution_main.sieve_decay_power sc 4) := by linarith [v_le_bound_expr]
    _ ≤ _ := hfin

end spectral_character_approximation.Filter.arc_approximation_bounds
