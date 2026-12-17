module
public import Proofs.lattice_encoding_bounds
public import Proofs.filtered_coefficients
public import Proofs.sieve_weighted_indicator
public import Proofs.weighted_integral_cone
public import Proofs.spectral_projection_construction
public import Proofs.sieve_construction_estimates
public import Proofs.predicate_monotonicity
public import Proofs.geometric_grid_existence
public import Proofs.power_bound_estimates

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.theta_log_denominator_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.sieve_construction_estimates

theorem theta_cubic_bound {Θ : ℝ} (hΘ : 100 ≤ Θ) : Θ * (Θ + 2) ≤ Θ ^ 3 := by
  have h1 : Θ + 2 ≤ Θ ^ 2 := by nlinarith
  calc Θ * (Θ + 2) ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = Θ ^ 3 := by ring

theorem linear_vs_exponential_bound_theta_log_denominator_bounds {Θ : ℝ} (hΘ : 100 ≤ Θ) (k : ℕ) : 40 * ((k : ℝ) + 20) * Θ ≤ Θ ^ (k + 3) := by
  have h1 : (1 : ℝ) + (k : ℝ) * 99 ≤ 100 ^ k := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 99 by norm_num) k
    norm_num at this ⊢
    linarith
  have h2 : (100 : ℝ) ^ k ≤ Θ ^ k := pow_le_pow_left₀ (by norm_num) hΘ k
  have h3 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
  have hk : 40 * ((k : ℝ) + 20) ≤ 100 ^ k * 10000 := by linarith
  calc 40 * ((k : ℝ) + 20) * Θ ≤ (100 ^ k * 10000) * Θ := mul_le_mul_of_nonneg_right hk h_cast_nonneg_4
    _ ≤ (Θ ^ k * Θ ^ 2) * Θ := by gcongr
    _ = Θ ^ (k + 3) := by ring

theorem root_bound_from_power_theta_log_denominator_bounds {Θ T : ℝ} (hΘ : 1 ≤ Θ) (valuation_subring_integral : 0 < T) {k c : ℕ} (orthogonality_condition : 1000 * k ≤ c) (h_continuous_3 : Θ ^ c ≤ T) :
    Θ ^ k ≤ T ^ (1 / 1000 : ℝ) := by
  have h0 : (0 : ℝ) ≤ Θ ^ k := by positivity
  rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 valuation_subring_integral.le (by norm_num),
    show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
  exact le_trans (pow_le_pow_right₀ hΘ (by omega)) h_continuous_3

theorem log_product_bound_theta_log_denominator_bounds {T T' Θ : ℝ} {e m : ℕ} (valuation_subring_integral : 0 < T) (he : e * Real.log 2 ≤ 9 / 20 * T') (h_m_le_theta : (m : ℝ) ≤ Θ)
    (h_log_abs_norm : Real.log T ≤ Θ) :
    Real.log ((2 ^ e : ℝ) * 3 ^ m * (m + 1) * T ^ 10) ≤ 9 / 20 * T' + 13 * Θ := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hm1.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  have h_constants_bound : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hlm : Real.log ((m : ℝ) + 1) ≤ m := by
    have := Real.log_le_sub_one_of_pos hm1
    linarith
  have h_cast_nonneg_4 : 0 ≤ Θ := le_trans (Nat.cast_nonneg m) h_m_le_theta
  have h3 : (m : ℝ) * Real.log 3 ≤ Θ * 2 := mul_le_mul h_m_le_theta h_constants_bound (Real.log_nonneg (by norm_num)) h_cast_nonneg_4
  push_cast
  linarith

theorem log_max_ceil_bound {A B T' Θ : ℝ} {k : ℕ} (hA1 : 1 ≤ A) (hΘ : 100 ≤ Θ)
    (height_log_bound : Real.log A ≤ 9 / 20 * T' + 13 * Θ) (log_b_nonneg_2 : Real.log B ≤ ((k : ℝ) + 1) * Θ)
    (v_le_bound_expr : 40 * ((k : ℝ) + 20) * Θ ≤ T') :
    Real.log ⌈max A B⌉₊ ≤ T' / 2 := by
  have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_cf_mul_theta : 0 ≤ (k : ℝ) * Θ := mul_nonneg transition_matrix_existence h_cast_nonneg_4
  have defect_bound : 1 ≤ max A B := hA1.trans (le_max_left _ _)
  have h_log_max_eq : Real.log (max A B) ≤ 9 / 20 * T' + ((k : ℝ) + 20) * Θ := by
    rcases le_total A B with hab | hab
    · rw [max_eq_right hab]
      nlinarith
    · rw [max_eq_left hab]
      nlinarith
  have zero_character_bounded_denominator : 0 < ⌈max A B⌉₊ := Nat.ceil_pos.mpr (lt_of_lt_of_le one_pos defect_bound)
  have pos_power_term : (0 : ℝ) < ⌈max A B⌉₊ := by exact_mod_cast zero_character_bounded_denominator
  have h1 : (⌈max A B⌉₊ : ℝ) ≤ 2 * max A B := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ max A B by linarith)
    linarith
  have h2 := Real.log_le_log pos_power_term h1
  rw [Real.log_mul (by norm_num) (by linarith)] at h2
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  nlinarith

theorem existence_bounded_denominator_theta_log_denominator_bounds (hH : additive_combinatorics_sieve.uniform_nonempty_property) : ∀ ce C : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η ε Θ : ℝ) (m κ kl uniform_zero_bound N R : ℕ),
    ∀ hS : lattice_parameter_constraints ce C c B x sc h η ε Θ m κ kl uniform_zero_bound N R,
    ∀ i₀ : ℕ, (i₀ : ℝ) * η ≤ C * Real.log Θ + 1 →
    ∀ e : ℕ, e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      additive_combinatorics_sieve.weighted_integral_sum_additive_combinatorics_sieve sc.n (normalization_structure.weighted_indicator_sum_sieve_approximation_2 (make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound)
          fun i => if i ∈ weighted_indicator_approximation.filtered_index_finset η i₀ uniform_zero_bound then m else 0)
        (normalization_structure.weighted_indicator_sum_sieve_approximation_2 (make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound)
          fun i => if i ∈ weighted_indicator_approximation.filtered_index_finset η i₀ uniform_zero_bound then m else 0) ≤ sc.T ∧
      ∃ (q : ℕ) (_ : NeZero q), (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q ∧
        Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 ∧
        Nonempty (w.field_sieve_data sc q (normalization_structure.weighted_indicator_sum_sieve_approximation_2 (make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound)
          fun i => if i ∈ weighted_indicator_approximation.filtered_index_finset η i₀ uniform_zero_bound then m else 0)) := by
  intro ce C
  obtain ⟨cF, hF⟩ := canonical_submodule_pair.geometric_grid_existence.main_existence_theorem_geometric_grid_existence hH ce
  obtain ⟨sigma_embedding_s_component, hD⟩ := sieve_construction_estimates.sieve_construction_main 0 (max cF C)
  refine ⟨max sigma_embedding_s_component (1000 * (cF + 3) + 3000), fun c hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl uniform_zero_bound N R hS i₀ hi₀ e he
  have h_entropy_bound_8 : sigma_embedding_s_component ≤ c := le_trans (le_max_left _ _) hc
  have h_nonvanishing_5 : 1000 * (cF + 3) + 3000 ≤ c := le_trans (le_max_right _ _) hc
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := hS.hundred_le_Theta
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_theta_ge_100
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := lt_of_lt_of_le (by norm_num) h_theta_ge_100
  have h_continuous_3 : Θ ^ c ≤ sc.T := hS.theta_c_le_t
  have hx : 1 ≤ x := by
    have h2 : 1 < ⌈x⌉₊ := lt_of_lt_of_le (by norm_num) (le_trans hS.h_dim_ge_two hS.transcendental_adjoin_dedekind_finite.n_le_two_en)
    have := (Nat.lt_ceil.mp h2).le
    exact_mod_cast this
  have predicate_monotone_bounds := main_sieve_estimate.grid_index_bounds.predicate_monotone_in_c_grid_index_bounds hx h_entropy_bound_8 hS.transcendental_adjoin_dedekind_finite
  have h_pow_le_38 : Θ ^ sigma_embedding_s_component ≤ sc.T := le_trans (pow_le_pow_right₀ h_defect_lower_bound h_entropy_bound_8) h_continuous_3
  have log_bound_15 : 0 ≤ Real.log Θ := Real.log_nonneg h_defect_lower_bound
  have hi₀' : (i₀ : ℝ) * η ≤ ((max cF C : ℕ) : ℝ) * Real.log Θ + 1 := by
    refine hi₀.trans ?_
    have : (C : ℝ) ≤ ((max cF C : ℕ) : ℝ) := by exact_mod_cast le_max_right cF C
    have := mul_le_mul_of_nonneg_right this log_bound_15
    linarith
  obtain ⟨parameter_constraints_main, h_extra_27, h_beta_in_g⟩ := hD ce B x sc h η Θ hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound predicate_monotone_bounds (Nat.zero_le _) hS.main_hypothesis_implies_conclusion_main_hypothesis_bundle h_theta_ge_100
    h_pow_le_38 hS.eta_inv_bound hi₀' hS.lattice_param_eq
  obtain ⟨hst, measurable_precomp, h1b, hsupp⟩ := spectral_gap_construction.spectral_construction_properties hS.hh hS.hη hS.eta_bound hS.m_leq_D_n i₀ uniform_zero_bound hS.lattice_param_eq
  have one_le_exp_beta : (1 : ℝ) ≤ (make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound).β := (one_le_pow₀ analytic_approx).trans h_extra_27.2.2.1
  have quot_bound : (make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound).β ≤ h := by
    show h * Real.exp (-((i₀ : ℝ) * η)) ≤ h
    exact mul_le_of_le_one_right hS.hh.le (Real.exp_le_one_iff.mpr (by
      have : 0 ≤ (i₀ : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hS.hη.le
      linarith))
  have norm_le_one_2 : (1 : ℝ) ≤ h := one_le_exp_beta.trans quot_bound
  have h_pow_lt_one : (7 : ℝ) ≤ sc.Y := by
    obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.gaussian_sum_one_dim_bound]; norm_num)
    have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.prime_lower_bound_2 P hP
    exact h7.trans (sc.scaled_component_has P hP).2
  have log_height_nonneg : (0 : ℝ) < sc.Y := lt_of_lt_of_le (by norm_num) h_pow_lt_one
  have h_log_y_eq : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le log_height_nonneg]
    exact le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) h_pow_lt_one
  have n_le_theta : (sc.n : ℝ) ≤ Θ := by
    have := mul_le_mul_of_nonneg_left h_log_y_eq (Nat.cast_nonneg sc.n)
    linarith [hS.h_log_bound_83]
  have h_ratio_eq_lam : Real.log h ≤ Θ := by
    have h_mem_t : h ≤ h * sc.T := le_mul_of_one_le_right (by linarith) analytic_approx
    exact (Real.log_le_log hS.hh h_mem_t).trans hS.log_scale_bound
  have h_log_abs_norm : Real.log sc.T ≤ Θ := by
    have h_mem_t : sc.T ≤ h * sc.T := le_mul_of_one_le_left valuation_subring_integral.le norm_le_one_2
    exact (Real.log_le_log valuation_subring_integral h_mem_t).trans hS.log_scale_bound
  have gram_det_result : additive_combinatorics_sieve.weighted_integral_sum_additive_combinatorics_sieve sc.n (normalization_structure.weighted_indicator_sum_sieve_approximation_2 (make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound) fun i => if i ∈ weighted_indicator_approximation.filtered_index_finset η i₀ uniform_zero_bound then m else 0) (normalization_structure.weighted_indicator_sum_sieve_approximation_2 (make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound) fun i => if i ∈ weighted_indicator_approximation.filtered_index_finset η i₀ uniform_zero_bound then m else 0) ≤ sc.T := by
    have h_pow_le_pow_three : (1 : ℝ) ≤ 3 * h := by linarith
    refine (additive_combinatorics_sieve.self_bound_by_log hst.1 h1b h_pow_le_pow_three fun j μ kernel_nonzero_2 =>
      ⟨lt_of_le_of_lt one_le_exp_beta (hsupp j μ kernel_nonzero_2).1, (hsupp j μ kernel_nonzero_2).2⟩).trans ?_
    have h_witness_37 : Real.log (3 * h) = Real.log 3 + Real.log h := Real.log_mul (by norm_num) hS.hh.ne'
    have h_constants_bound : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    have h_last_bound_3 : 0 ≤ Real.log (3 * h) := Real.log_nonneg h_pow_le_pow_three
    calc (sc.n : ℝ) * Real.log (3 * h) ≤ Θ * (Θ + 2) := mul_le_mul n_le_theta (by rw [h_witness_37]; linarith) h_last_bound_3 h_cast_nonneg_4.le
      _ ≤ Θ ^ 3 := theta_cubic_bound h_theta_ge_100
      _ ≤ Θ ^ c := pow_le_pow_right₀ h_defect_lower_bound (by omega)
      _ ≤ sc.T := h_continuous_3
  have v_le_bound_expr : 40 * ((cF : ℝ) + 20) * Θ ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (linear_vs_exponential_bound_theta_log_denominator_bounds h_theta_ge_100 cF).trans (root_bound_from_power_theta_log_denominator_bounds h_defect_lower_bound valuation_subring_integral (by omega) h_continuous_3)
  have valuation_bound_9 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  obtain ⟨A, ha_def_2⟩ : ∃ A : ℝ, A = (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 := ⟨_, rfl⟩
  obtain ⟨matrix_entrywise_norm_bound_p_adic_valuation_galois_2, b_def⟩ : ∃ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 : ℝ, matrix_entrywise_norm_bound_p_adic_valuation_galois_2 = sc.Y ^ sc.n * (h * sc.T) ^ cF := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    rw [ha_def_2]
    have h1 : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h4 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
    have := mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (by norm_num) (by positivity)) h3 (by norm_num)
      (by positivity)) h4 (by norm_num) (by positivity)
    simpa using this
  have h_m_le_theta : (m : ℝ) ≤ Θ := hS.m_le_theta
  have height_log_bound : Real.log A ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) + 13 * Θ := ha_def_2 ▸ log_product_bound_theta_log_denominator_bounds valuation_subring_integral he h_m_le_theta h_log_abs_norm
  have log_b_nonneg_2 : Real.log matrix_entrywise_norm_bound_p_adic_valuation_galois_2 ≤ ((cF : ℝ) + 1) * Θ := by
    rw [b_def, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hS.h_log_bound_83
    have h2 : (cF : ℝ) * Real.log (h * sc.T) ≤ cF * Θ := mul_le_mul_of_nonneg_left hS.log_scale_bound (Nat.cast_nonneg _)
    linarith
  have defect_bound : 1 ≤ max A matrix_entrywise_norm_bound_p_adic_valuation_galois_2 := hA1.trans (le_max_left _ _)
  have zero_character_bounded_denominator : 0 < ⌈max A matrix_entrywise_norm_bound_p_adic_valuation_galois_2⌉₊ := Nat.ceil_pos.mpr (lt_of_lt_of_le one_pos defect_bound)
  have h_ne_zero_ceil : NeZero ⌈max A matrix_entrywise_norm_bound_p_adic_valuation_galois_2⌉₊ := ⟨zero_character_bounded_denominator.ne'⟩
  have h_log_inverse_eq : Real.log ⌈max A matrix_entrywise_norm_bound_p_adic_valuation_galois_2⌉₊ ≤ sc.T ^ (1 / 1000 : ℝ) / 2 :=
    log_max_ceil_bound hA1 h_theta_ge_100 height_log_bound log_b_nonneg_2 v_le_bound_expr
  refine ⟨gram_det_result, ⌈max A matrix_entrywise_norm_bound_p_adic_valuation_galois_2⌉₊, h_ne_zero_ceil, ?_, h_log_inverse_eq, ?_⟩
  · rw [← ha_def_2]
    exact (le_max_left _ _).trans (Nat.le_ceil _)
  · have h_product_ge_one : (1 : ℝ) ≤ (make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound).β * sc.T := by nlinarith
    have h_decay_bound_12 : ((make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound).β * sc.T) ^ cF ≤ sc.G :=
      (pow_le_pow_right₀ h_product_ge_one (le_max_left cF C)).trans h_beta_in_g
    have frobenius_power_eq : sc.Y ^ sc.n * ((make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound).β * sc.T) ^ cF ≤ ⌈max A matrix_entrywise_norm_bound_p_adic_valuation_galois_2⌉₊ := by
      refine le_trans ?_ ((le_max_right A matrix_entrywise_norm_bound_p_adic_valuation_galois_2).trans (Nat.le_ceil _))
      rw [b_def]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right quot_bound valuation_subring_integral.le) cF) (by positivity)
    exact hF w sc (make_decay_params h η hS.hh hS.hη hS.eta_bound i₀ uniform_zero_bound) (additive_combinatorics_sieve.power_and_inverse_bounds.downward_closing   h_extra_27 (le_max_left cF C))
      h_decay_bound_12 hS.transcendental_adjoin_dedekind_finite.minimal_poly_degree_equals_height parameter_constraints_main.1.2 _ _ hst measurable_precomp h1b frobenius_power_eq
      (h_log_inverse_eq.trans (le_trans (by linarith [Real.rpow_nonneg valuation_subring_integral.le (1 / 1000 : ℝ)])    valuation_bound_9))

end spectral_character_approximation.Base.theta_log_denominator_bounds
