module

public import Proofs.diophantine_approximation_exist
public import Proofs.diophantine_approximation_error
public import Proofs.zeta_approximation_sieve
public import Proofs.shifted_floor_index_bounds
public import Proofs.multidim_sieve_bounds
public import Proofs.main_estimate_bound_3
public import Proofs.admissible_function_sieve
public import Proofs.approximation_transfer_2
public import Proofs.admissible_witness_existence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

def error_bound_expression_diophantine_approximation_main_results (c : ℕ) (Θ : ℝ) (M k' : ℕ) (h ϖ : ℝ) (t : ℝ≥0) (T : ℝ) : ℝ :=
  Θ ^ c * M * (k' * h * t * ϖ + h ^ 2 + M * k' ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) + k' ^ 2 * (t : ℝ) ^ 2 / T)

theorem main_approximation_theorem_diophantine_approximation_main_results (hS : uniform_nonempty_property) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_pl_type] [Nonempty σ]
    {e : root_continuity_and_factorization Pl h_pl_type σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} {k : ℕ}
    {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {D R o ε : ℝ} (hH : hypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    filter_condition_structure c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, Real.log (q α) ≤ z) → z ≤ Θ → (m : ℝ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    ∀ (s : approximation_data_admissible_function_sieve w sc h η (step_indicator_matrix A f) q D R o ε),
    ∀ X₀ : product_finite_type → Box q, uniform_random_variable X₀ →
      ∃ D' : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M ⌊sc.T ^ (1 / 100 : ℝ)⌋₊,
        (∀ v, D'.twisted_all_steps_in_complement ((ν v : ℚ), (1 : ℚ))) ∧
        (∀ (ℓ : Nat.Primes) (p : ℕ), ∑ u : ZMod ℓ, additive_combinatorics_sieve.integrated ℓ D'.mk_step_function_data u p ≤
          error_bound_expression_diophantine_approximation_main_results c₀ Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) ∧
        ∀ v, dist (t • (e.x_implies_M (ν v) s.y).Y X₀)
            (((⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ≥0))⁻¹ • D'.mk_step_function_data.support_pair ((ν v : ℚ), (1 : ℚ))) ≤
          t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
            Real.sqrt (error_bound_expression_diophantine_approximation_main_results c₀ Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) /
              ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := by
  obtain ⟨tau_to_symplectic, hcx⟩ := diophantine_approximation_with_simplified_error hS
  obtain ⟨ce, hce⟩ := global_zeta_properties.exact hS
  obtain ⟨cn, derivation_valuation_transfer_from_hypotheses⟩ := main_estimate_bound.main_estimate_bound_2 hS
  obtain ⟨cs, hcs⟩ := main_approximation_existence_diophantine_approximation_main_results (tau_to_symplectic + ce + cn + 1)
  refine ⟨5 * (tau_to_symplectic + ce + cn + 1) + 2 + cs, fun c hc => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_pl_type _ _ _ _ _ _ e f A q _ a k ν Hn J ϖ lam t D R o ε hH hE htc hSup
    hfl hlo hU hUT hqz h_sqrt_le_theta_2 h_m_le_theta h_fl_apply s X₀ h_x_nonneg
  set c' := tau_to_symplectic + ce + cn + 1 with hc'
  have field_descent_to_polynomial : (10 : ℝ) ^ 5000 ≤ sc.T := hH.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) field_descent_to_polynomial
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have h_continuous_3 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ analytic_approx
  have norm_le_one_2 : 1 ≤ h := le_trans h_continuous_3 hE.t_upper_bound
  have hh : 0 < h := lt_of_lt_of_le one_pos norm_le_one_2
  have height_eq_one_when_in_ring : (1 : ℝ) ≤ (t : ℝ) := le_trans h_continuous_3 htc
  have val_eq_one_2 : (1 : ℝ≥0) ≤ t := by exact_mod_cast height_eq_one_when_in_ring
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have log_five_le_four : (5000 : ℝ) * Real.log 10 ≤ Real.log sc.T := by
    have h1 : Real.log ((10 : ℝ) ^ 5000) ≤ Real.log sc.T := Real.log_le_log (by positivity) field_descent_to_polynomial
    rw [Real.log_pow] at h1
    exact_mod_cast h1
  have h_sc_lower_bound : (10 : ℝ) ^ 50 ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) field_descent_to_polynomial (by norm_num : (0 : ℝ) ≤ 1 / 100)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 100 : ℝ) = (10 : ℝ) ^ 50 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact h2 ▸ h1
  have field_descent_to_valuation : 3 ≤ sc.G := le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) (le_trans field_descent_to_polynomial sc.t_upper_bound)
  clear field_descent_to_polynomial
  have h_theta_ge_12 : 12 ≤ Θ := by
    have eval_sum_result : (1 : ℝ) ≤ Real.log 10 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    have := hE.base_log_T_leq_log_hT
    linarith
  have hn_ge_one : (1 : ℝ) ≤ Hn := by
    have h3 := hH.cur_k_pow_60_le_T
    have boolean_component_weight := hH.nodes ⟨0, by omega⟩
    exact le_trans (by exact_mod_cast boolean_component_weight.1) boolean_component_weight.2
  have h_card_bound_47 : (cs : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : cs ≤ c)) h_log_abs_norm
  have floor_add_one_2 : ∀ α, ((m : ℝ) + 1) * Real.log 5 + cs * Real.log sc.T ≤ Real.log (q α) := fun α => by
    linarith [hfl α]
  have hU' : ∀ α, 20 * Θ + cs * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn := fun α => by
    linarith [hU α]
  obtain ⟨g, Q, hQ, hβ, hη, parameter_constraints_main, hG, hCS, hQb, left_kernel_of_one_minus_eps⟩ :=
    hcs hH (filter_condition_structure.mono (by omega) hE) hSup floor_add_one_2 hlo hU' hUT hn_ge_one
  haveI := hQ
  let congruence_vanishing_with_moment_data : ∀ α, w.field_sieve_data sc (Q α) (approx_bound_fn h η (step_indicator_matrix A f) α) := fun α => (left_kernel_of_one_minus_eps α).some
  set k' := ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ with hk'
  have k_at_least_three : 3 ≤ k' := Nat.le_floor (by push_cast; exact le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) h_sc_lower_bound)
  have h_floor_le_3 : (k' : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) := Nat.floor_le (by positivity)
  have hkk' : (k : ℝ) ≤ k' := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    exact_mod_cast Nat.le_floor (hH.tail_span_le_full_span.trans h1)
  have h_k'_pos : (0 : ℝ) < k' := by exact_mod_cast (by omega : 0 < k')
  have hsupp : ∀ α j μ, approx_bound_fn h η (step_indicator_matrix A f) α j μ ≠ 0 → h ≤ μ ∧ μ ≤ 19 / 10 * h := by
    intro α j μ kernel_nonzero_2
    obtain ⟨i, hi, hμ⟩ := hCS.supp α j μ kernel_nonzero_2
    rw [Finset.mem_Ico] at hi
    have hb := shifted_floor_index_bounds.exponential_weight_ratio_bound (g := g) (K := k₁) (by rw [hη]; exact hH.ratio)
      (by simpa using hi.2) hμ
    rw [hβ] at hb
    exact hb
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J := by linarith [hH.U36_one_plus_U_bound]
  have sieve_nonzero_cond : global_zeta_properties.h_j_n_bound_condition e q 1 J := fun π => by
    have h1 := hH.distance_p1X_2L π
    have h2 : (1 : ℝ) * J * q (e.lo π) ≤ Hn * J * q (e.lo π) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn_ge_one j_squared_eq_neg_one) (Nat.cast_nonneg _)
    linarith
  have w_log_bound_2 : Real.log Hn ≤ Θ :=
    le_trans (Real.log_le_log (by linarith) (by linarith)) h_fl_apply
  have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
  have h_log_bound_147 : ∀ α, Real.log (Q α) ≤ 12 * Θ := fun α => by
    have := (hQb α).2.2 z hqz
    linarith
  have h_m_le_12 : (m : ℝ) ≤ 12 * Θ := by linarith
  have log_bound_20 : sc.n * Real.log sc.Y ≤ 12 * Θ := by linarith [hE.h_log_bound_137]
  have h_log_bound_129 : Real.log (Hn + k') ≤ 12 * Θ := by
    have hT' : (1 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := le_trans (one_le_pow₀ (by norm_num)) h_sc_lower_bound
    have hle : Hn + k' ≤ (2 * Hn) * sc.T ^ (1 / 100 : ℝ) := by
      have h1 := Nat.floor_le (a := sc.T ^ (1 / 100 : ℝ)) (by positivity)
      have h2 : Hn ≤ Hn * sc.T ^ (1 / 100 : ℝ) := le_mul_of_one_le_right (by linarith) hT'
      have h3 : sc.T ^ (1 / 100 : ℝ) ≤ Hn * sc.T ^ (1 / 100 : ℝ) := le_mul_of_one_le_left (by positivity) hn_ge_one
      have h4 : (2 * Hn) * sc.T ^ (1 / 100 : ℝ) = Hn * sc.T ^ (1 / 100 : ℝ) + Hn * sc.T ^ (1 / 100 : ℝ) := by ring
      rw [h4]
      linarith
    have h1 := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow valuation_subring_integral] at h1
    have := hE.base_log_T_leq_log_hT
    linarith
  obtain ⟨α₀⟩ := (inferInstance : Nonempty σ)
  have h_inv_bound_2 : Real.log (g.β * sc.T) ≤ 12 * Θ := by
    have h_log_height_nonneg_2 := hCS.q_lower_bound_4 α₀
    have h_r_bound_le_qy : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith [(additive_combinatorics_sieve.sieve_parameter_context.sieve_context_lower_bounds sc).1])
    have hb1 : 1 ≤ g.β * sc.T := by rw [hβ]; exact one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
    have h2 : (g.β * sc.T) ^ c' ≤ Q α₀ :=
      le_trans (le_mul_of_one_le_left (by positivity) h_r_bound_le_qy) h_log_height_nonneg_2
    have hl := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at hl
    have h_last_bound_3 : 0 ≤ Real.log (g.β * sc.T) := Real.log_nonneg hb1
    have h3 : Real.log (g.β * sc.T) ≤ (c' : ℝ) * Real.log (g.β * sc.T) :=
      le_mul_of_one_le_left h_last_bound_3 (by exact_mod_cast (by omega : 1 ≤ c'))
    linarith [h_log_bound_147 α₀]
  have or_nu1_ne_zero : ∀ u : Fin k', shifted_floor_index_bounds.shifted_floor_index Hn u ≠ 0 ∧ shifted_floor_index_bounds.shifted_floor_index Hn u ≠ 1 :=
    fun u => by
      have := shifted_floor_index_bounds.shifted_floor_at_least_two hn_ge_one u
      omega
  have h_coefficient_bound : 4 * (19 / 10 * h) ≤ (k' : ℝ) * t := by
    have h1 := hH.group_order_times_T_power_bound
    rw [hH.log_sum_expansion] at h1
    have h2 : (k : ℝ) * t ≤ k' * t := mul_le_mul_of_nonneg_right hkk' (by positivity)
    linarith
  have wronskian_valuation_bounds_2 : 1 ≤ sc.G := le_trans analytic_approx sc.t_upper_bound
  have hΛ : ((t : ℝ) * sc.G * sc.T) ^ c' ≤ sc.ω.Λ := by
    have h_mem_t : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
    have h_maps_to_set : h ≤ sc.G :=
      le_trans (le_trans (le_mul_of_one_le_right hh.le analytic_approx) (le_self_pow₀ h_mem_t (by omega))) hE.threshold_bound_5
    have g_le_t : (t : ℝ) ≤ sc.G := le_trans hH.neighborhood_ordering_transitivity h_maps_to_set
    have h3 : (t : ℝ) * sc.G * sc.T ≤ sc.G ^ 3 := by
      have := sc.t_upper_bound
      calc (t : ℝ) * sc.G * sc.T ≤ sc.G * sc.G * sc.G := by gcongr
        _ = sc.G ^ 3 := by ring
    calc ((t : ℝ) * sc.G * sc.T) ^ c' ≤ (sc.G ^ 3) ^ c' := pow_le_pow_left₀ (by positivity) h3 c'
      _ = sc.G ^ (3 * c') := by rw [← pow_mul]
      _ ≤ sc.G ^ c := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by omega)
      _ ≤ sc.ω.Λ := hE.g_power_le_omega
  set Rx : ℕ := ⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 with h_config_exists
  have hR1 : (t : ℝ) * sc.G ^ 5 + 2 ≤ Rx := by
    rw [h_config_exists]
    push_cast
    linarith [Nat.le_ceil ((t : ℝ) * sc.G ^ 5)]
  have valuation_compat : (Rx : ℝ) ≤ sc.G ^ 7 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (t : ℝ) * sc.G ^ 5)
    have g_le_t : (t : ℝ) ≤ sc.G := by
      have h_mem_t : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
      exact le_trans hH.neighborhood_ordering_transitivity (le_trans (le_trans (le_mul_of_one_le_right hh.le analytic_approx)
        (le_self_pow₀ h_mem_t (by omega))) hE.threshold_bound_5)
    have h2 : (t : ℝ) * sc.G ^ 5 ≤ sc.G ^ 6 := by
      have : (t : ℝ) * sc.G ^ 5 ≤ sc.G * sc.G ^ 5 := mul_le_mul_of_nonneg_right g_le_t (by positivity)
      linarith [show sc.G * sc.G ^ 5 = sc.G ^ 6 by ring]
    have h3 : 3 ≤ sc.G ^ 6 := le_trans field_descent_to_valuation (le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num))
    have h4 : sc.G ^ 7 = sc.G ^ 6 * sc.G := by ring
    have h5 : sc.G ^ 6 * 3 ≤ sc.G ^ 6 * sc.G := mul_le_mul_of_nonneg_left field_descent_to_valuation (by positivity)
    rw [h_config_exists]
    push_cast
    linarith
  obtain ⟨formal_derivative_coefficientwise, h_valuation_bound_6, coproduct_pair_prop, hDz⟩ := hcx c' (by omega) w sc g parameter_constraints_main hG e (approx_bound_fn h η (step_indicator_matrix A f)) m 0 k₁.toNat 5
    q Q (Hn + k') hCS congruence_vanishing_with_moment_data (shifted_floor_index_bounds.shifted_floor_index Hn) (shifted_floor_index_bounds.shifted_floor_index_injective Hn)
    (fun u => shifted_floor_index_bounds.shifted_floor_upper_bound hn_ge_one u) t val_eq_one_2 Rx hR1 valuation_compat X₀ h_x_nonneg
  obtain ⟨add_order_eq_n, last_component_7⟩ := hce c' (by omega) w sc g parameter_constraints_main hG e (approx_bound_fn h η (step_indicator_matrix A f)) m 0 k₁.toNat 5 q Q
    (Hn + k') hCS h (19 / 10 * h) hsupp (le_refl _) (by linarith) J (by linarith [hH.U36_one_plus_U_bound]) sieve_nonzero_cond (12 * Θ) h_m_le_12
    h_log_bound_147 log_bound_20 h_log_bound_129 h_inv_bound_2 congruence_vanishing_with_moment_data (shifted_floor_index_bounds.shifted_floor_index Hn) (shifted_floor_index_bounds.shifted_floor_index_injective Hn) k_at_least_three h_floor_le_3
    (fun u => shifted_floor_index_bounds.shifted_floor_upper_bound hn_ge_one u) or_nu1_ne_zero t val_eq_one_2 hH.neighborhood_ordering_transitivity h_coefficient_bound hΛ X₀ h_x_nonneg formal_derivative_coefficientwise h_valuation_bound_6
    (fun u => by rw [coproduct_pair_prop u]; exact ⟨hR1, valuation_compat⟩) hDz
  have hsq : Real.sqrt (10 * Real.log J / J) = ϖ := by
    rw [← hH.quadratic_form_eq]
    exact Real.sqrt_sq hH.weight_nonneg_x
  have h_sum_bound_3 : ∀ x : ℝ, x ≤ (12 * Θ) ^ c' * Fintype.card σ * (k' * (19 / 10 * h) * t * Real.sqrt (10 * Real.log J / J) +
      (19 / 10 * h) ^ 2 + Fintype.card σ * k' ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) + k' ^ 2 * (t : ℝ) ^ 2 / sc.T) →
      x ≤ error_bound_expression_diophantine_approximation_main_results (5 * c' + 2 + cs) Θ (Fintype.card σ) k' h ϖ t sc.T := fun x hx => by
    rw [hsq] at hx
    exact hx.trans (shifted_floor_index_bounds.bound_N_times_T_inv h_theta_ge_12 (by omega) (Fintype.card σ) k' t (by positivity) (by linarith)
      hH.weight_nonneg_x valuation_subring_integral)
  refine ⟨formal_derivative_coefficientwise, fun v => ?_, fun ℓ p => h_sum_bound_3 _ (add_order_eq_n ℓ p), fun v => ?_⟩
  · refine ⟨fun h0 => by simpa using congrArg Prod.snd h0, fun u => ?_⟩
    have hlt : (ν v : ℝ) < (shifted_floor_index_bounds.shifted_floor_index Hn u : ℝ) :=
      lt_of_le_of_lt (hH.nodes v).2 (shifted_floor_index_bounds.shifted_floor_exceeds_Hn Hn u)
    have kernel_nonzero_2 : ν v ≠ shifted_floor_index_bounds.shifted_floor_index Hn u := by
      intro h0
      rw [h0] at hlt
      exact lt_irrefl _ hlt
    have h_shifted_floor_ne_zero : ((ν v : ℤ) : ℚ) - (shifted_floor_index_bounds.shifted_floor_index Hn u : ℚ) ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast kernel_nonzero_2
    simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, h_valuation_bound_6 u]
    simp [foldr_update]
    first
      | exact kernel_nonzero_2
      | (intro h0; apply h_shifted_floor_ne_zero; linarith)
      | (intro h0; apply kernel_nonzero_2; linarith)
      | (intro h0; apply kernel_nonzero_2; exact_mod_cast (by linarith : ((ν v : ℤ) : ℚ) = (shifted_floor_index_bounds.shifted_floor_index Hn u : ℚ)))
  · have hv1 := hH.nodes v
    have h_k_prime_nonneg : (0 : ℝ) ≤ k' := Nat.cast_nonneg k'
    have h_abs_bound_6 : |((ν v : ℤ) : ℝ)| ≤ Hn + k' := by
      rw [abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ ν v))]
      linarith [hv1.2]
    have kernel_nonzero_2 : ∀ u : Fin k', ν v ≠ shifted_floor_index_bounds.shifted_floor_index Hn u := fun u h0 => by
      have hlt := lt_of_le_of_lt hv1.2 (shifted_floor_index_bounds.shifted_floor_exceeds_Hn Hn u)
      rw [h0] at hlt
      exact lt_irrefl _ hlt
    have hF := h_sum_bound_3 _ (last_component_7 (ν v) h_abs_bound_6 kernel_nonzero_2)
    have d1 : dist ((e.x_implies_M (ν v) s.y).Y X₀) ((e.x_implies_M (ν v) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction)).Y X₀) ≤
        ε * Real.sqrt (Fintype.card σ) :=
      (matrix_word_data.corner_distance_structure.perturbed_element_construction 1 _ (matrix_word_data.corner_distance_structure.preimage_2 _ s.Z_satisfies_relation)) X₀ h_x_nonneg
    have d2 := derivation_valuation_transfer_from_hypotheses c' (by omega) w sc g parameter_constraints_main hG e (approx_bound_fn h η (step_indicator_matrix A f)) m 0 k₁.toNat 5 q Q (Hn + k') hCS congruence_vanishing_with_moment_data
      s.ζ s.good (v := ν v) (by have := hv1.1; omega) hv1.2 (by linarith) hH.U36_one_plus_U_bound hH.distance_p1X_2L hH.quadratic_form_eq hH.weight_nonneg_x X₀ h_x_nonneg
    have d3 := le_trans (le_abs_self _) (Real.abs_le_sqrt hF)
    have k_prime_nonzero : (k' : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : k' ≠ 0)
    have hC : t • (global_zeta_properties.step_intersection e (fun α => (congruence_vanishing_with_moment_data α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v) q).Y X₀ =
        (k' : ℝ≥0)⁻¹ • (((k' : ℝ≥0) * t) • (global_zeta_properties.step_intersection e (fun α => (congruence_vanishing_with_moment_data α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v) q).Y X₀) := by
      rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ k_prime_nonzero, one_mul]
    have partial_unit_update := dist_triangle4 (t • (e.x_implies_M (ν v) s.y).Y X₀)
      (t • (e.x_implies_M (ν v) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction)).Y X₀)
      (t • (global_zeta_properties.step_intersection e (fun α => (congruence_vanishing_with_moment_data α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v) q).Y X₀)
      ((k' : ℝ≥0)⁻¹ • formal_derivative_coefficientwise.mk_step_function_data.support_pair ((ν v : ℚ), (1 : ℚ)))
    have e1 := entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal t ((e.x_implies_M (ν v) s.y).Y X₀)
      ((e.x_implies_M (ν v) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction)).Y X₀)
    have e2 := entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal t ((e.x_implies_M (ν v) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction)).Y X₀)
      ((global_zeta_properties.step_intersection e (fun α => (congruence_vanishing_with_moment_data α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v) q).Y X₀)
    have eval_rename_sum_inr_eq_aeval_map : dist (t • (global_zeta_properties.step_intersection e (fun α => (congruence_vanishing_with_moment_data α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v) q).Y X₀)
        ((k' : ℝ≥0)⁻¹ • formal_derivative_coefficientwise.mk_step_function_data.support_pair ((ν v : ℚ), (1 : ℚ))) =
        (k' : ℝ)⁻¹ * dist (formal_derivative_coefficientwise.mk_step_function_data.support_pair ((ν v : ℚ), (1 : ℚ)))
          (((k' : ℝ≥0) * t) • (global_zeta_properties.step_intersection e (fun α => (congruence_vanishing_with_moment_data α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v) q).Y X₀) := by
      rw [hC, entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal, dist_comm]
      simp
    rw [e1, e2, eval_rename_sum_inr_eq_aeval_map] at partial_unit_update
    have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := t.2
    have choice_2_aI1_n1_le_k0_2T := mul_le_mul_of_nonneg_left d1 height_of_finite_family_nonneg
    have choice_a_n1_bound := mul_le_mul_of_nonneg_left d2 height_of_finite_family_nonneg
    have card_le_two_pow_T := mul_le_mul_of_nonneg_left d3 (inv_nonneg.2 h_k_prime_nonneg)
    have eq : (t : ℝ) * (ε * Real.sqrt (Fintype.card σ)) +
        t * (9 * ϖ * Real.sqrt (Fintype.card σ) + 20 * Real.sqrt (Fintype.card σ) / sc.T) +
        (k' : ℝ)⁻¹ * Real.sqrt (error_bound_expression_diophantine_approximation_main_results (5 * c' + 2 + cs) Θ (Fintype.card σ) k' h ϖ t sc.T) =
        t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
          Real.sqrt (error_bound_expression_diophantine_approximation_main_results (5 * c' + 2 + cs) Θ (Fintype.card σ) k' h ϖ t sc.T) / k' := by
      ring
    linarith

end spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results
