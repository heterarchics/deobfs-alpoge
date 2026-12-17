module

public import Proofs.box_character_product
public import Proofs.multidimensional_sieve_approximation
public import Proofs.snoc_multilinear_bound
public import Proofs.prime_weighted_approx_bound
public import Proofs.convolution_shift_approx
public import Proofs.log_card_box_bounds
public import Proofs.sieve_constant_bounds
public import Proofs.fiberwise_sum_injectivity
public import Proofs.rational_approximation_projection
public import Proofs.cone_divergence_independence
public import Proofs.matrix_null_vector_bounds
public import Proofs.injective_mod_p_avoidance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.global_zeta_properties.transference_inequality
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties spectral_character_approximation.global_zeta_properties.weighted_indicator_approximation additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding
set_option maxHeartbeats 800000 in
open Classical in
theorem main_transference_inequality (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (analytic_tangent_kernel_series : ℝ), 2 ≤ analytic_tangent_kernel_series → h_j_n_bound_condition e N 1 analytic_tangent_kernel_series → ∀ Θ : ℝ, (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo →
      4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N), uniform_random_variable (shifted_pair B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M (k + 1)) (δ : ℝ), 0 ≤ δ →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y (shifted_pair B' Z)) ≤ δ) →
      dist (D.z (Fin.last k)) (lo.toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (zmod_from_box_at_up e v Z) (zmod_from_box_at_up e v B'))) ≤ δ →
      sc.ω.weight_exception_sum_bound ((sc.T ^ c₁)⁻¹ + ((k : ℝ) + 2) ^ 2 * Real.log (2 * H) / sc.ω.Λ) fun P =>
        Function.Injective (fun u => ((snoc_extension_multilinear_bound.threshold_Y_S ν v u : ℤ) : ZMod (P : ℕ))) ∧
        (∀ u, ((snoc_extension_multilinear_bound.threshold_Y_S ν v u : ℤ) : ZMod (P : ℕ)) ≠ ((s : ℤ) : ZMod (P : ℕ))) ∧
        ∀ z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F,
          (∀ u, z (int_to_onepoint_embedding P (snoc_extension_multilinear_bound.threshold_Y_S ν v) u) = w.A.field_map P (D.z u)) →
          k * σ' * sum_st_diagonal sc.n st - sum_st_difference_up_lo e sc.n st + lo * sum_up e sc.n st - 2 * Fintype.card Pl -
              ((((k + 1) * δ + k * σ' * (sc.T ^ c₁)⁻¹ +
                    lo * (√(Fintype.card σ : ℝ) * Θ * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + (sc.T ^ c₁)⁻¹)) *
                  √(sum_st_diagonal sc.n st + Fintype.card σ)) +
                (sc.T ^ c₁)⁻¹ * (k * (σ' * (√(2 * sum_st_diagonal sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
                    (sc.T ^ c₁)⁻¹)) + lo * (√(2 * ∑ α, Real.log (Q α)) +
                    √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + (sc.T ^ c₁)⁻¹))) ≤
            inner_product_form (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (int_to_onepoint_embedding P (snoc_extension_multilinear_bound.threshold_Y_S ν v))) z ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)))
              (w.A.field_map P ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s).Y (fun o => zmod_shift_add (B' o) (Z o)))) := by
  obtain ⟨supported_by_K_only, hL⟩ := convolution_shift_approximation.main_approximation_existence_convolution_shift_approximation hS (c₁ + 1)
  obtain ⟨nat_matrix_to_real, hR⟩ := prime_weighted_approximation.main_approximation_bound_prime_weighted_approximation hS (c₁ + 1)
  obtain ⟨cN, hN⟩ := log_sum_and_norm_bounds.main_combined_bounds_log_sum_and_norm_bounds hS c₁
  obtain ⟨param_bound, hU⟩ := log_sum_and_norm_bounds.scalar_mul_additivity_and_vanishing
  refine ⟨supported_by_K_only + nat_matrix_to_real + cN + param_bound + 20, ?_⟩
  intro c hc w sc g parameter_constraints_main hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H h_set_eq_singleton lo hi hsupp hhi hlh
    analytic_tangent_kernel_series h_j_le_span sieve_nonzero_cond Θ hΘ J k ν h_neq_filter k_at_least_three h_length_bound_2 diff_helper σ' hσ1 h_lo_bound_2 h_card_bound_25 h_log_bound_113 B' Z h_omega_bound_2 s h_exp_bound_35 h_sum_bound_5 v boolean_component_weight nu_lt_one integrality_under_hasse_derivative_property D δ hδ hD h_eventually
  have hT := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_ideal_gen_prop := sc.t_upper_bound
  have hε0 : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := inv_nonneg.2 (pow_nonneg valuation_subring_integral.le _)
  have epsilon_minus_one_mem : (sc.T ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx)
  have hε'0 : (0 : ℝ) ≤ (sc.T ^ (c₁ + 1))⁻¹ := inv_nonneg.2 (pow_nonneg valuation_subring_integral.le _)
  have hTi : sc.T⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ valuation_subring_integral (by norm_num)]
    linarith
  have hε2 : 2 * (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ, mul_inv]
    have := mul_le_mul_of_nonneg_left hTi hε0
    linarith
  have epsilon_tendsto_zero : (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by linarith
  have h_eps_identity : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := epsilon_tendsto_zero.trans epsilon_minus_one_mem
  have hR' := parameter_constraints_main
  unfold main_hypothesis_bundle_main_sieve_estimate integral_section_main at hR'
  obtain ⟨⟨-, -⟩, -, -, h_bound_122, -, -, -, -, h_bound_plus_kappa⟩ := hR'
  have beta_ne_zero := g.beta_pos_x
  have h_continuous_3 : sc.T ≤ sc.T ^ c := le_self_pow₀ analytic_approx (by omega)
  have one_le_exp_beta : 1 < g.β := by linarith
  have h_sc_lower_bound : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le analytic_approx (show (1 : ℝ) / 100 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have k_le_t_2 : (k : ℝ) ≤ sc.T := h_length_bound_2.trans h_sc_lower_bound
  have h_card_le_injective : (Fintype.card σ : ℝ) ≤ sc.T := h_set_eq_singleton.card_le.trans h_sc_lower_bound
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h_sigma_exists : (0 : ℝ) ≤ σ' := σ'.2
  have h_sigma_fst : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_lo_le_one : (1 : ℝ) ≤ lo := le_trans h_sigma_fst h_lo_bound_2
  have h_lo_nonneg_2 : (0 : ℝ) ≤ lo := by linarith
  have h_ratio_nonneg : (0 : ℝ) ≤ hi := by linarith
  set X : ℝ := (σ' : ℝ) * sc.G * sc.T with h_ratio_quantity_eq
  have h_log_height_nonneg_4 : 0 ≤ X := mul_nonneg (mul_nonneg h_sigma_exists (by linarith)) valuation_subring_integral.le
  have h_norm_le_t : sc.T ^ 2 ≤ X := by
    have : sc.T * sc.T ≤ X := by
      rw [h_ratio_quantity_eq]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [h_sigma_fst, h_ideal_gen_prop, valuation_subring_integral]) valuation_subring_integral.le
    linarith only [this]
  have h_galois_commute : (σ' : ℝ) * sc.T ≤ X := by
    have : (σ' : ℝ) * 1 ≤ σ' * sc.G := mul_le_mul_of_nonneg_left (by linarith) h_sigma_exists
    rw [h_ratio_quantity_eq]
    exact mul_le_mul_of_nonneg_right (by linarith only [this]) valuation_subring_integral.le
  have hX1 : (1 : ℝ) ≤ X := by nlinarith only [h_norm_le_t, analytic_approx]
  have h_x_cubed_le : (σ' : ℝ) * sc.T * sc.T ^ 4 ≤ X ^ 3 := by
    have h1 : sc.T ^ 4 ≤ X ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h_norm_le_t 2
      rwa [← pow_mul] at this
    calc (σ' : ℝ) * sc.T * sc.T ^ 4 ≤ X * X ^ 2 := mul_le_mul h_galois_commute h1 (by positivity) h_log_height_nonneg_4
      _ = X ^ 3 := by ring
  have one_le_h := h_set_eq_singleton.H_at_least_one
  have h_log_nonneg_59 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hΛ := sc.ω.h_lambda_positive
  have injective_mod_p := injective_modular_avoidance.injective_modular_construction sc.ω ν h_neq_filter one_le_h diff_helper s h_exp_bound_35 h_sum_bound_5 v boolean_component_weight nu_lt_one integrality_under_hasse_derivative_property
  have coeff_zero_eq : ∀ α, Real.log (Q α) ≤ min Θ sc.T := fun α =>
    le_min (hΘ α) ((h_set_eq_singleton.log_q_bound_4 α).trans (by linarith))
  have hM1 := hL c (by omega) w sc g parameter_constraints_main hG e st m l L q₀ N Q H h_set_eq_singleton J ν h_length_bound_2 diff_helper s h_exp_bound_35 B' Z h_omega_bound_2
  have hM2 := hR c (by omega) w sc g parameter_constraints_main hG e st m l L q₀ N Q H h_set_eq_singleton analytic_tangent_kernel_series h_j_le_span sieve_nonzero_cond (min Θ sc.T) coeff_zero_eq B' Z h_omega_bound_2 v boolean_component_weight
  obtain ⟨heq1, -⟩ := hU c (by omega) w sc g parameter_constraints_main hG e st m l L q₀ N Q H h_set_eq_singleton B' Z h_omega_bound_2 v boolean_component_weight 1
  simp only [one_smul] at heq1
  clear hL hR hU
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω hM1 hM2) injective_mod_p) ?_ ?_
  · linarith
  rintro P h_weighted_homog_sum ⟨⟨m1, double_poly_map⟩, hinj, kernel_nonzero_2⟩
  refine ⟨hinj, kernel_nonzero_2, fun z hz => ?_⟩
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  have h_card_bound_8 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P h_weighted_homog_sum
  have hP0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  have evals_vanish : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.scaled_component_has P h_weighted_homog_sum).2
  have h_exists_bounded : sc.lo ≤ ((P : ℕ) : ℝ) := (sc.scaled_component_has P h_weighted_homog_sum).1
  have h_j_bound_2 : ∀ A : ℝ, 0 ≤ A → 2 * A ≤ X ^ 3 → A ≤ ((P : ℕ) : ℝ) := by
    intro A hA h
    have h1 : (2 * A) ^ 2 ≤ (X ^ 3) ^ 2 := pow_le_pow_left₀ (by linarith) h 2
    have h2 : (X ^ 3) ^ 2 ≤ X ^ c := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hX1 (by omega)
    have h3 : sc.Y ^ 2 ≤ (2 * ((P : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h4 := sc.lambda_le_Y_squared
    nlinarith only [h1, h2, h3, h4, h_log_bound_113, hA, hP0]
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have hUX : uniform_random_variable fun o => zmod_shift_add (B' o) (Z o) := uniform_random_variable.comp h_omega_bound_2 box_pair_to_product_map
  have g_nonzero_tau := sc.tau_positive_2
  have hτ1 : sc.τ ≤ 1 := by
    have he := sc.chain_edge_lengths_positive
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le valuation_subring_integral.le
    have h_coeff_eq_5 : 1 / sc.T ≤ 1 := by rw [div_le_one valuation_subring_integral]; linarith
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one valuation_subring_integral]; linarith [sc.linear_log_cubic_bound]
    exact sc.tau_le_bound_2.trans (pow_le_one₀ h0 h1)
  have hle : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.τ * Q α := fun α => by
    have eval_sum_result := (J α).hat
    have h2 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 evals_vanish _
    have log_height_nonneg : 0 ≤ sc.Y ^ sc.n := le_trans (pow_nonneg hP0 _) h2
    push_cast
    linarith
  have hm : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
    have h1 := hle α
    have zero_character_bounded_denominator : (0 : ℝ) ≤ Q α := Nat.cast_nonneg _
    have h2 : sc.τ * Q α ≤ Q α := mul_le_of_le_one_left zero_character_bounded_denominator hτ1
    exact_mod_cast h1.trans h2
  obtain ⟨E, trunc_error_bound, sorted_enumeration_tail⟩ := independent_mod_reduction (X := fun α o => zmod_shift_add (B' o) (Z o) α) hUX hm
  have span_eps_eq_span_h : valid_modular_assignment sc.τ E (fun α => lift_vec_to_O fun o => zmod_shift_add (B' o) (Z o) α) := by
    refine ⟨trunc_error_bound, fun α => (sorted_enumeration_tail α).trans ?_⟩
    have zero_character_bounded_denominator : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    rw [div_le_iff₀ zero_character_bounded_denominator]
    exact hle α
  obtain ⟨hx, -, hy⟩ := m1 h_card_bound_8 E span_eps_eq_span_h
  obtain ⟨ev, homogeneous_form_eval_diophantine_approximation_main_2, tendsto_eventually⟩ := double_poly_map h_card_bound_8 E span_eps_eq_span_h
  rw [heq1] at tendsto_eventually
  have hst : ∀ α, decreasing_truncated_sequence_prop sc.n (st α) := fun α => by
    obtain ⟨h1, h2, h3, h4⟩ := h_set_eq_singleton.iterative_join α
    exact ⟨h1, h2, h3, fun j hj => h4 j (le_trans h_set_eq_singleton.depth hj)⟩
  have h_s1_ne_zero : ∀ α j μ, st α j μ ≠ 0 → 1 < μ ∧ μ < hi + 1 := by
    intro α j μ kernel_nonzero_2
    obtain ⟨i, -, hi'⟩ := h_set_eq_singleton.supp α j μ kernel_nonzero_2
    simp only [Parameters.pairing_map, Set.mem_Ioc] at hi'
    have exp_nilpotent_intertiner : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.h_eta_pos_4.le)
    have h1 : g.β * 1 ≤ g.β * Real.exp (i * g.η) := mul_le_mul_of_nonneg_left exp_nilpotent_intertiner beta_ne_zero.le
    exact ⟨by linarith [hi'.1], by linarith [(hsupp α j μ kernel_nonzero_2).2]⟩
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.n_at_least_one
  have h_r_bound_le_qy : 1 ≤ Real.log sc.Y := by
    have h3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    have h_theta : (3 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ (P : ℕ) by omega)
    have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ sc.Y by linarith)
    rwa [Real.log_exp] at this
  have norm_eq_self_2 : (sc.n : ℝ) ≤ sc.T := by nlinarith only [sc.log_bound_34, h_r_bound_le_qy, quadratic_form_real_part_nonnegativity]
  have h_hi_le_g_beta_t_sq : hi ≤ σ' * sc.T / 4 := by
    have := mul_le_mul_of_nonneg_right k_le_t_2 h_sigma_exists
    linarith only [this, h_card_bound_25]
  have hp : 16 * (sc.n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ) := by
    refine h_j_bound_2 _ (mul_nonneg (by positivity) h_ratio_nonneg) ?_
    have a1 : 16 * (sc.n : ℝ) ^ 2 ≤ 16 * sc.T ^ 2 := by nlinarith only [norm_eq_self_2, quadratic_form_real_part_nonnegativity]
    have a2 : 16 * (sc.n : ℝ) ^ 2 * (k + 2) ≤ 16 * sc.T ^ 2 * (3 * sc.T) :=
      mul_le_mul a1 (by linarith) (by linarith) (by positivity)
    have a3 := mul_le_mul a2 h_hi_le_g_beta_t_sq h_ratio_nonneg (mul_nonneg (by positivity) (by linarith))
    have eval_rename_sum_inr_eq_aeval_map : 16 * sc.T ^ 2 * (3 * sc.T) * (σ' * sc.T / 4) = 12 * (σ' * sc.T ^ 4) := by ring
    have bounded_rational_projection_from_linear_map : (σ' : ℝ) * sc.T * sc.T ^ 4 = sc.T * (σ' * sc.T ^ 4) := by ring
    have h5 : 0 ≤ (σ' : ℝ) * sc.T ^ 4 := by positivity
    nlinarith only [a3, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, h5, h_x_cubed_le, hT]
  have h_bound_12 : hi + 1 ≤ ((P : ℕ) : ℝ) := by
    have h1 : (32 : ℝ) ≤ 16 * (sc.n : ℝ) ^ 2 * (k + 2) := by
      nlinarith only [hn1, transition_matrix_existence, mul_nonneg (sq_nonneg (sc.n : ℝ)) transition_matrix_existence]
    have h2 := mul_le_mul_of_nonneg_right h1 h_ratio_nonneg
    linarith
  have hsq : sum_st_diagonal sc.n st ≤ Fintype.card σ * m :=
    log_sum_and_norm_bounds.entropy_bound_by_card_times_m h_set_eq_singleton.iterative_join h_set_eq_singleton.le_one (by linarith : (0 : ℝ) < lo) hsupp hhi
  have h_applied_8 : (m : ℝ) ≤ sc.T := le_trans (by exact_mod_cast h_set_eq_singleton.depth) norm_eq_self_2
  have h_sum_bound_24 : sum_st_diagonal sc.n st ≤ sc.T ^ 2 := by
    have := mul_le_mul h_card_le_injective h_applied_8 (Nat.cast_nonneg _) valuation_subring_integral.le
    nlinarith only [this, hsq]
  have h_log_eq : ∑ α, Real.log (Q α) ≤ sc.T ^ 2 := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => h_set_eq_singleton.log_q_bound_4 α
      _ = Fintype.card σ * (sc.T / 100) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ 2 := by nlinarith only [h_card_le_injective, valuation_subring_integral, hT]
  have haN : √(2 * sum_st_diagonal sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) ≤ 3 * sc.T := by
    calc √(2 * sum_st_diagonal sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) ≤ √((3 * sc.T) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith only [h_sum_bound_24, h_log_eq, h_card_le_injective, analytic_approx])
      _ = 3 * sc.T := Real.sqrt_sq (by linarith)
  have h_log_deriv : √(2 * ∑ α, Real.log (Q α)) ≤ 2 * sc.T := by
    calc √(2 * ∑ α, Real.log (Q α)) ≤ √((2 * sc.T) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith only [h_log_eq, analytic_approx])
      _ = 2 * sc.T := Real.sqrt_sq (by linarith)
  have hnx : ∀ u, norm_from_origin (w.A.field_map P ((box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y (shifted_pair B' Z))) ≤
      √(2 * sum_st_diagonal sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) := by
    intro u
    rw [matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4]
    rcases isEmpty_or_nonempty σ with h_sigma_6 | h_sigma_6
    · have hQs : Subsingleton (Box Q) := ⟨fun a b => funext fun α => isEmptyElim α⟩
      have h1 : (fun o => (shifted_pair B' Z o).1) = fun _ => (fun α => isEmptyElim α : Box Q) := by
        funext o
        exact Subsingleton.elim _ _
      have h0 : (box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y (shifted_pair B' Z) = 0 := by
        show (matrix_word_data.preimage_2 (fun V : Box Q × Box N => zmod_shift_add V.1 V.2) box_pair_to_product_map
            (lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u))).Y (shifted_pair B' Z) ⊞₂
            (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (shifted_pair B' Z o).1) = 0
        rw [h1, W_const_eq_zero, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3, op_zero_right]
        show approximation_data_field_sieve_construction.max_of_equivariance_maps _ _ = 0
        simp [approximation_data_field_sieve_construction.max_of_equivariance_maps, span_of_finset_pairwise, Finset.univ_eq_empty]
      rw [h0]
      simp [norm_from_origin]
    · have h := (hN c (by omega) w sc g parameter_constraints_main hG e st m l L q₀ N Q H h_set_eq_singleton J (ν u) (diff_helper u) B' Z h_omega_bound_2).2.1
      have hc1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
      exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have h_y_pow_ne_zero : norm_from_origin (w.A.field_map P ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s).Y (fun o => zmod_shift_add (B' o) (Z o)))) ≤
      √(sum_st_diagonal sc.n st + Fintype.card σ) := by
    rw [matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4]
    rcases isEmpty_or_nonempty σ with h_sigma_6 | h_sigma_6
    · have h0 : (lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s).Y (fun o => zmod_shift_add (B' o) (Z o)) = 0 := by
        show approximation_data_field_sieve_construction.max_of_equivariance_maps _ _ = 0
        simp [approximation_data_field_sieve_construction.max_of_equivariance_maps, span_of_finset_pairwise, Finset.univ_eq_empty]
      rw [h0]
      simp [norm_from_origin]
    · have h := (hN c (by omega) w sc g parameter_constraints_main hG e st m l L q₀ N Q H h_set_eq_singleton J s h_exp_bound_35 B' Z h_omega_bound_2).1
      have hc1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
      exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have h_norm_bound_25 : norm_from_origin (w.A.field_map P (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (zmod_from_box_at_up e v Z) (zmod_from_box_at_up e v B')))) ≤
      √(2 * ∑ α, Real.log (Q α)) := by
    rw [matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4]
    obtain ⟨-, -, h0, h1⟩ := hN c (by omega) w sc g parameter_constraints_main hG e st m l L q₀ N Q H h_set_eq_singleton J s h_exp_bound_35 B' Z h_omega_bound_2
    rcases boolean_component_weight with rfl | rfl
    · exact (le_abs_self _).trans (Real.abs_le_sqrt h0)
    · exact (le_abs_self _).trans (Real.abs_le_sqrt h1)
  clear hN
  have h_varpi_ne_zero : 0 ≤ √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) := Real.sqrt_nonneg _
  have sqrt_log_bound_2 : √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) ≤ 4 := by
    have j_squared_eq_neg_one : (0 : ℝ) < analytic_tangent_kernel_series := by linarith
    have h1 : Real.log analytic_tangent_kernel_series ≤ analytic_tangent_kernel_series := (Real.log_le_sub_one_of_pos j_squared_eq_neg_one).trans (by linarith)
    have h2 : 10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series ≤ 4 ^ 2 := by
      rw [div_le_iff₀ j_squared_eq_neg_one]; nlinarith
    calc √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) ≤ √(4 ^ 2) := Real.sqrt_le_sqrt h2
      _ = 4 := Real.sqrt_sq (by norm_num)
  have h_tendsto_zero_3 : √(Fintype.card σ : ℝ) ≤ sc.T := by
    calc √(Fintype.card σ : ℝ) ≤ √(sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [h_card_le_injective, analytic_approx])
      _ = sc.T := Real.sqrt_sq valuation_subring_integral.le
  have h_sqrt_card_nonneg : 0 ≤ √(Fintype.card σ : ℝ) * Θ := by
    rcases isEmpty_or_nonempty σ with h_sigma_6 | h_sigma_6
    · simp [Fintype.card_eq_zero]
    · obtain ⟨α⟩ := h_sigma_6
      have hq : (1 : ℝ) ≤ Q α := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (Q α))
      exact mul_nonneg (Real.sqrt_nonneg _) ((Real.log_nonneg hq).trans (hΘ α))
  have h_nonneg_38 : 0 ≤ √(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + (sc.T ^ (c₁ + 1))⁻¹ :=
    dist_nonneg.trans tendsto_eventually
  have h_sqrt_card_bound_2 : √(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + (sc.T ^ (c₁ + 1))⁻¹ ≤
      √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + (sc.T ^ c₁)⁻¹ := by
    have h1 : √(Fintype.card σ : ℝ) * min Θ sc.T ≤ √(Fintype.card σ : ℝ) * Θ :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.sqrt_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right h1 h_varpi_ne_zero
    linarith
  have h_sqrt_card_bound : √(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + (sc.T ^ (c₁ + 1))⁻¹ ≤
      5 * sc.T ^ 2 := by
    have a1 : √(Fintype.card σ : ℝ) * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) ≤ sc.T * 4 :=
      mul_le_mul h_tendsto_zero_3 sqrt_log_bound_2 h_varpi_ne_zero valuation_subring_integral.le
    have a2 : (√(Fintype.card σ : ℝ) * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series)) * min Θ sc.T ≤
        (√(Fintype.card σ : ℝ) * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series)) * sc.T :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg (Real.sqrt_nonneg _) h_varpi_ne_zero)
    have a3 := mul_le_mul_of_nonneg_right a1 valuation_subring_integral.le
    have e1 : √(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) =
        (√(Fintype.card σ : ℝ) * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series)) * min Θ sc.T := by ring
    nlinarith only [a2, a3, e1, h_eps_identity, analytic_approx]
  have h_det_norm_lower_bound : 8 * √(sc.n : ℝ) * (σ' * ∑ u, (norm_from_origin (w.A.field_map P ((box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y
      (shifted_pair B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) + lo * (norm_from_origin (w.A.field_map P (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant
      (shifted_pair (zmod_from_box_at_up e v Z) (zmod_from_box_at_up e v B')))) + (√(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) +
      (sc.T ^ (c₁ + 1))⁻¹))) ≤ (P : ℕ) := by
    have h_intro_6 : ∑ u, (norm_from_origin (w.A.field_map P ((box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y
        (shifted_pair B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) ≤ 4 * sc.T ^ 2 := by
      have h1 : ∑ u, (norm_from_origin (w.A.field_map P ((box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y
          (shifted_pair B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) ≤ ∑ _u : Fin k, (3 * sc.T + 1) :=
        Finset.sum_le_sum fun u _ => add_le_add ((hnx u).trans haN) h_eps_identity
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_right k_le_t_2 (show (0 : ℝ) ≤ 3 * sc.T + 1 by linarith)
      have e1 : sc.T * (3 * sc.T + 1) = 3 * sc.T ^ 2 + sc.T := by ring
      have h3 : sc.T ≤ sc.T ^ 2 := by nlinarith only [analytic_approx]
      linarith
    have iterated_tower_bounds_2 : 2 * sc.T ≤ sc.T ^ 2 := by nlinarith only [hT]
    have rank_subset_le : norm_from_origin (w.A.field_map P (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (zmod_from_box_at_up e v Z) (zmod_from_box_at_up e v B')))) +
        (√(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + (sc.T ^ (c₁ + 1))⁻¹) ≤ 6 * sc.T ^ 2 := by
      linarith only [h_norm_bound_25, h_log_deriv, h_sqrt_card_bound, iterated_tower_bounds_2]
    have hsn : √(sc.n : ℝ) ≤ sc.T := by
      calc √(sc.n : ℝ) ≤ √(sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [norm_eq_self_2, analytic_approx])
        _ = sc.T := Real.sqrt_sq valuation_subring_integral.le
    exact injective_modular_avoidance.linear_log_bound_x_squared hT h_sigma_exists h_lo_nonneg_2 (hlh.trans h_hi_le_g_beta_t_sq) hsn h_intro_6 rank_subset_le h_x_cubed_le (Real.sqrt_nonneg _) h_j_bound_2
  have hzx : ∀ u : Fin k, dist (z (int_to_onepoint_embedding P (snoc_extension_multilinear_bound.threshold_Y_S ν v) u.castSucc))
      (σ' • w.A.field_map P ((box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y (shifted_pair B' Z))) ≤ δ := by
    intro u
    rw [hz u.castSucc, ← matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul]
    exact (w.dist_nonexpanding_under P _ _).trans (hD u)
  have hz₀ : dist (z (int_to_onepoint_embedding P (snoc_extension_multilinear_bound.threshold_Y_S ν v) (Fin.last k)))
      (lo.toNNReal • w.A.field_map P (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (zmod_from_box_at_up e v Z) (zmod_from_box_at_up e v B')))) ≤ δ := by
    rw [hz (Fin.last k), ← matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul]
    exact (w.dist_nonexpanding_under P _ _).trans h_eventually
  have key := snoc_extension_multilinear_bound.main_multilinear_sum_bound w e st sc.n hst h_set_eq_singleton.span_abbrev h_set_eq_singleton.le_one hsupp h_lo_le_one hlh hhi h_s1_ne_zero P h_card_bound_8 h_bound_12
    E trunc_error_bound k_at_least_three ν v hinj s (fun u h => kernel_nonzero_2 u h.symm) σ' hσ1 h_lo_bound_2
    (fun u => w.A.field_map P ((box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y (shifted_pair B' Z)))
    (w.A.field_map P (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (zmod_from_box_at_up e v Z) (zmod_from_box_at_up e v B'))))
    (w.A.field_map P ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s).Y (fun o => zmod_shift_add (B' o) (Z o))))
    (δ := δ) hx ⟨ev, homogeneous_form_eval_diophantine_approximation_main_2, tendsto_eventually⟩ hy z hzx hz₀ hp h_det_norm_lower_bound
  refine le_trans (sub_le_sub_left (add_le_add ?_ ?_) _) key
  · have valuation_compat_3 : 0 ≤ ((k : ℝ) + 1) * δ + k * σ' * (sc.T ^ (c₁ + 1))⁻¹ + lo *
        (√(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + (sc.T ^ (c₁ + 1))⁻¹) :=
      add_nonneg (add_nonneg (mul_nonneg (by positivity) hδ) (mul_nonneg (mul_nonneg transition_matrix_existence h_sigma_exists) hε'0))
        (mul_nonneg h_lo_nonneg_2 h_nonneg_38)
    refine (mul_le_mul_of_nonneg_left h_y_pow_ne_zero valuation_compat_3).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have h1 := mul_le_mul_of_nonneg_left epsilon_tendsto_zero (mul_nonneg transition_matrix_existence h_sigma_exists)
    have h2 := mul_le_mul_of_nonneg_left h_sqrt_card_bound_2 h_lo_nonneg_2
    linarith
  · have hS : σ' * ∑ u, (norm_from_origin (w.A.field_map P ((box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y
        (shifted_pair B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) ≤
        k * (σ' * (√(2 * sum_st_diagonal sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) + (sc.T ^ c₁)⁻¹)) := by
      have h1 : ∑ u, (norm_from_origin (w.A.field_map P ((box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y
          (shifted_pair B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) ≤
          k * (√(2 * sum_st_diagonal sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) + (sc.T ^ c₁)⁻¹) := by
        calc _ ≤ ∑ _u : Fin k, (√(2 * sum_st_diagonal sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
              (sc.T ^ c₁)⁻¹) := Finset.sum_le_sum fun u _ => add_le_add (hnx u) epsilon_tendsto_zero
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2 := mul_le_mul_of_nonneg_left h1 h_sigma_exists
      have e1 : (σ' : ℝ) * (k * (√(2 * sum_st_diagonal sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
          (sc.T ^ c₁)⁻¹)) = k * (σ' * (√(2 * sum_st_diagonal sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
          (sc.T ^ c₁)⁻¹)) := by ring
      linarith
    have hL2 := mul_le_mul_of_nonneg_left (add_le_add h_norm_bound_25 h_sqrt_card_bound_2) h_lo_nonneg_2
    have hS0 : 0 ≤ k * (σ' * (√(2 * sum_st_diagonal sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
        (sc.T ^ c₁)⁻¹)) + lo * (√(2 * ∑ α, Real.log (Q α)) +
        √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + (sc.T ^ c₁)⁻¹) := by
      have h1 : 0 ≤ √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) := mul_nonneg h_sqrt_card_nonneg h_varpi_ne_zero
      have h2 : 0 ≤ √(2 * ∑ α, Real.log (Q α)) := Real.sqrt_nonneg _
      have h3 : 0 ≤ √(2 * sum_st_diagonal sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) := Real.sqrt_nonneg _
      exact add_nonneg (mul_nonneg transition_matrix_existence (mul_nonneg h_sigma_exists (by linarith))) (mul_nonneg h_lo_nonneg_2 (by linarith))
    have e2 : lo * (√(2 * ∑ α, Real.log (Q α)) + (√(Fintype.card σ : ℝ) * Θ * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) +
        (sc.T ^ c₁)⁻¹)) = lo * (√(2 * ∑ α, Real.log (Q α)) +
        √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + (sc.T ^ c₁)⁻¹) := by ring
    refine (mul_le_mul_of_nonneg_left ?_ hε'0).trans (mul_le_mul_of_nonneg_right epsilon_tendsto_zero hS0)
    linarith

end spectral_character_approximation.global_zeta_properties.transference_inequality
