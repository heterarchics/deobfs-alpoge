module

public import Proofs.zmod_tuple_bijections
public import Proofs.good_exponent_existence
public import Proofs.filter_bound_exponent
public import Proofs.cone_filter_indicator_bound
public import Proofs.log_two_ceil_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter.filter_cone_indicator_parameters

theorem cone_construction_existence (hH : uniform_nonempty_property) (c' : ℕ) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters),
    filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ pairwise_ord_bounded : ℝ, 1 ≤ pairwise_ord_bounded → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∃ (sc' : sieve_parameter_context) (g' : Parameters) (k : Fin (m + 1) → ℕ),
      filter_condition_structure c' sc' g' ∧ sc'.ω = sc.ω ∧ sc'.T = sc.T ∧ sc'.G = sc.G ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧
      4 * pairwise_ord_bounded * sc.T ^ 20 ≤ (2 : ℝ) ^ sc'.n ∧ g'.β = 10 * ϖ ∧
      2 * (1 - 3 / sc.T) ≤ Real.exp (g'.K * g'.η) ∧ Real.exp (g'.K * g'.η) ≤ 2 * (1 - 1 / sc.T) ∧
      (∀ i, sc'.n ≤ k i) ∧ modulus_growth_condition_sieve_constructions ((g'.β * sc'.T) ^ c') (fun i => 2 ^ k i) ∧
      (∀ i, pairwise_ord_bounded * (g'.β * sc'.T) ^ c' ≤ (2 : ℝ) ^ k i) ∧
      (∀ i, sc'.Y ^ sc'.n * (g'.β * sc'.T) ^ (c' * (sc'.n + 1)) ≤ (2 : ℝ) ^ k i) ∧
      (∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) ∧
      ((fun μ => ∑ j ∈ Finset.range g'.K, (g'.pairing_map j).indicator 1 μ) =
        (Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0)) ∧
      Nonempty (∀ i, w.field_sieve_data sc' (2 ^ k i) (additive_combinatorics_sieve.Cone.truncate_at_j sc'.n ((Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0)))) := by
  obtain ⟨cF, hF⟩ := additive_combinatorics_sieve.nonempty_solution_under_galois hH
  refine ⟨0, 1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)), ?_⟩
  have hX1 : (c' + 22) * cF ≤ (c' + 22) * (cF + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hX2 : c' + 22 ≤ (c' + 22) * (cF + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h_nonvanishing_5 : 1000 * (2 * (3 + cF + 5 * c') + 3) ≤
      1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)) := Nat.le_add_right _ _
  have hcF : (c' + 21 + 1) * cF ≤ 1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)) := by
    have : (c' + 21 + 1) * cF = (c' + 22) * cF := rfl
    omega
  have h_ineq_8 : 40 * (c' + 22) ≤ 1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)) := by
    omega
  generalize 1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)) = c at h_nonvanishing_5 hcF h_ineq_8 ⊢
  have h_delta_lt_one : (c' + 20 + 1) * 20 ≤ c := by linarith only [h_ineq_8]
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound hS pairwise_ord_bounded hR1 second_component_4
  obtain ⟨⟨⟨he, term_dkpmwk⟩, -, k_eta_bound_2, h_bound_122, hlo, hΛ, h_coe_to_nnreal_2, volume_real_thin_eq, h_bound_plus_kappa⟩, h_det_norm_lower_bound, term_puulbx, h_omega_tendsto⟩ := hE
  have h_sc_lower_bound : 100 ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by norm_num) h_sc_lower_bound
  have analytic_approx : 1 ≤ sc.T := le_trans (by norm_num) h_sc_lower_bound
  have h_theta_ge_100 : 100 ≤ Θ := hS.hundred_le_Theta
  have h_cast_nonneg_4 : 0 ≤ Θ := by linarith only [h_theta_ge_100]
  have beta_ne_zero : 0 < g.β := g.beta_pos_x
  have h_beta_lower : 100 ≤ g.β :=
    calc (100 : ℝ) ≤ sc.T := h_sc_lower_bound
      _ ≤ sc.T ^ c := le_self_pow₀ analytic_approx (by omega)
      _ ≤ g.β := h_bound_122
  have hP1 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left valuation_subring_integral.le (by linarith only [h_beta_lower])
  have hP0 : 0 < g.β * sc.T := mul_pos beta_ne_zero valuation_subring_integral
  obtain ⟨p, hp⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.gaussian_sum_one_dim_bound]; norm_num)
  have h_lo_bounded : sc.lo ≤ sc.Y := (sc.scaled_component_has p hp).1.trans (sc.scaled_component_has p hp).2
  have h_lo_le_one : 1 ≤ sc.lo := (one_le_pow₀ (analytic_approx.trans hP1)).trans hlo
  have h_r_bound_le_qy : 1 ≤ sc.Y := h_lo_le_one.trans h_lo_bounded
  have h_log_pos_3 : 0 ≤ Real.log sc.Y := Real.log_nonneg h_r_bound_le_qy
  have h_log_y_eq : Real.log sc.Y ≤ Θ := hS.log_y_bound_3
  have h_log_nonneg_31 : 0 ≤ Real.log (g.β * sc.T) := Real.log_nonneg (analytic_approx.trans hP1)
  have supported_by_k_3 : (c : ℝ) * Real.log (g.β * sc.T) ≤ Θ := by
    rw [← Real.log_pow]
    exact (Real.log_le_log (pow_pos hP0 c) (hlo.trans h_lo_bounded)).trans h_log_y_eq
  have hcR : (40 : ℝ) * ((c' : ℝ) + 22) ≤ c := by exact_mod_cast h_ineq_8
  have log_p_le_bound : ((c' : ℝ) + 22) * Real.log (g.β * sc.T) ≤ Θ :=
    (mul_le_mul_of_nonneg_right (by linarith only [hcR, (Nat.cast_nonneg c' : (0 : ℝ) ≤ c')]) h_log_nonneg_31).trans supported_by_k_3
  have h_log_abs_norm : Real.log sc.T ≤ Real.log (g.β * sc.T) := Real.log_le_log valuation_subring_integral hP1
  have h_log_bound_157 : 20 * Real.log sc.T ≤ Θ := by
    have : 20 * Real.log (g.β * sc.T) ≤ ((c' : ℝ) + 22) * Real.log (g.β * sc.T) :=
      mul_le_mul_of_nonneg_right (by linarith only [(Nat.cast_nonneg c' : (0 : ℝ) ≤ c')]) h_log_nonneg_31
    linarith only [this, h_log_abs_norm, log_p_le_bound]
  have hi₀ : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right i₀ uniform_zero_bound).trans hS.h_i0_plus_w_le_k
  have h_cc_nonzero := g.h_eta_pos_4
  have h_poly_ineq_6 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have exp_le_bound : Real.exp (i₀ * g.η) ≤ sc.T :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi₀ h_cc_nonzero.le)).trans k_eta_bound_2
  set β' : ℝ := 10 * (ϖ : ℝ) with hβ'
  have h_beta_eq_2 : β' = 4 * (g.β * Real.exp (i₀ * g.η)) := by rw [hβ', hS.approx_weight_eq]; ring
  have h_beta_bound_7 : 4 * g.β ≤ β' := by rw [h_beta_eq_2]; nlinarith only [h_poly_ineq_6, beta_ne_zero]
  have beta_bound_3 : β' ≤ 4 * g.β * sc.T := by rw [h_beta_eq_2]; nlinarith only [exp_le_bound, beta_ne_zero]
  have beta_nonneg : 0 < β' := by linarith only [h_beta_bound_7, beta_ne_zero]
  have h_inv_beta_le_tau : β'⁻¹ ≤ sc.τ := (inv_anti₀ beta_ne_zero (by linarith only [h_beta_bound_7, beta_ne_zero])).trans term_dkpmwk
  let g' : Parameters := filter_params β' sc.T beta_nonneg h_sc_lower_bound
  have h_exp_k_eta_eq_target : Real.exp (g'.K * g'.η) = 2 * (1 - 2 / sc.T) := exp_K_eta_equals_target β' sc.T beta_nonneg h_sc_lower_bound
  have forall_g_product_bound : (g'.K : ℝ) ≤ sc.T := Nat.floor_le valuation_subring_integral.le
  have h_ramsey_bound : 0 < 2 / sc.T := div_pos two_pos valuation_subring_integral
  have exp_bound_5 : Real.exp (g'.K * g'.η) ≤ sc.T := by rw [h_exp_k_eta_eq_target]; linarith only [h_ramsey_bound, h_sc_lower_bound]
  have r_nonneg : 0 < pairwise_ord_bounded := by linarith only [hR1]
  have hX : 1 ≤ 4 * pairwise_ord_bounded * sc.T ^ 20 := by
    have : 1 ≤ sc.T ^ 20 := one_le_pow₀ analytic_approx
    nlinarith only [this, hR1]
  set n' := bit_decode (4 * pairwise_ord_bounded * sc.T ^ 20) with h_n_prime_def_2
  have succ_eq_mul_succ : 1 ≤ n' := log_two_ceil_bound_pos _
  have hsq : 100 * Θ ≤ Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right h_theta_ge_100 h_cast_nonneg_4; linarith only [this]
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n' := Nat.cast_nonneg _
  have hn' : (n' : ℝ) ≤ 2 * Θ ^ 2 := by
    have h := Real.log_le_log (by positivity) (two_pow_log_bound_le_four_x hX)
    rw [Real.log_pow, show 4 * (4 * pairwise_ord_bounded * sc.T ^ 20) = 2 ^ 4 * pairwise_ord_bounded * sc.T ^ 20 by ring,
      Real.log_mul (mul_pos (by norm_num) r_nonneg).ne' (pow_pos valuation_subring_integral 20).ne',
      Real.log_mul (by norm_num) r_nonneg.ne', Real.log_pow, Real.log_pow] at h
    push_cast at h
    have linear_le_tower := Real.log_two_gt_d9
    have h_log_two_2 := Real.log_two_lt_d9
    have h1 : (n' : ℝ) * 0.69 ≤ n' * Real.log 2 := mul_le_mul_of_nonneg_left (by linarith only [linear_le_tower]) quadratic_form_real_part_nonnegativity
    linarith only [h, h1, h_log_two_2, second_component_4, h_log_bound_157, hsq, h_theta_ge_100]
  have hB := sum_of_ratios_bound (M := 3 + cF + 5 * c') (by linarith only [h_theta_ge_100] : (2 : ℝ) ≤ Θ) h_nonvanishing_5 hS.theta_power_le_threshold
  push_cast at hB
  have cf_log_nonneg : (0 : ℝ) ≤ cF := Nat.cast_nonneg _
  have h_ratio_bound_13 : (0 : ℝ) ≤ c' := Nat.cast_nonneg _
  have h_theta_cube_nonneg : 0 ≤ Θ ^ 3 := pow_nonneg h_cast_nonneg_4 3
  have cubic_bound_2 : 2 * Θ ^ 3 ≤ 2 * ((3 : ℝ) + cF + 5 * c') * Θ ^ 3 := by
    linarith only [mul_nonneg cf_log_nonneg h_theta_cube_nonneg, mul_nonneg h_ratio_bound_13 h_theta_cube_nonneg, h_theta_cube_nonneg]
  have h_indep_family_2 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_log_bound_118 : (n' : ℝ) * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : (n' : ℝ) * Real.log sc.Y ≤ 2 * Θ ^ 2 * Θ := mul_le_mul hn' h_log_y_eq h_log_pos_3 (by positivity)
    linarith only [this, cubic_bound_2, hB]
  have pow_pos_fact : 0 < sc.T ^ (c' + 20) := pow_pos valuation_subring_integral _
  have pow_le_pow_17 : sc.T ^ (c' + 20) ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx (by omega)
  have dominating_seq_bound : (sc.T ^ (c' + 20))⁻¹ ≤ 1 / sc.T := by
    rw [one_div]; exact inv_anti₀ valuation_subring_integral (le_self_pow₀ analytic_approx (by omega))
  have hτ_le : sc.τ ≤ ((sc.T ^ (c' + 20))⁻¹ / sc.T) ^ 4 :=
    sc.tau_le_bound_2.trans (pow_le_pow_left₀ (div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le)
      (div_le_div_of_nonneg_right (he.trans (inv_anti₀ pow_pos_fact pow_le_pow_17)) valuation_subring_integral.le) 4)
  have wronskian_valuation_bounds_2 : 1 ≤ sc.G := analytic_approx.trans sc.t_upper_bound
  have h_min_spec : 0 < sc.G := by linarith only [wronskian_valuation_bounds_2]
  have ratio_power_bound : (sc.G / (sc.T ^ (c' + 20))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul]
    calc (sc.G * sc.T ^ (c' + 20)) ^ 20 ≤ (sc.G * sc.G ^ (c' + 20)) ^ 20 :=
          pow_le_pow_left₀ (mul_nonneg h_min_spec.le pow_pos_fact.le)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ valuation_subring_integral.le sc.t_upper_bound _) h_min_spec.le) 20
      _ = sc.G ^ ((c' + 20 + 1) * 20) := by rw [← pow_succ', ← pow_mul]
      _ ≤ sc.G ^ c := pow_le_pow_right₀ wronskian_valuation_bounds_2 h_delta_lt_one
      _ ≤ sc.ω.Λ := term_puulbx
  let sc' : sieve_parameter_context :=
    { ω := sc.ω, n := n', T := sc.T, e := (sc.T ^ (c' + 20))⁻¹, τ := sc.τ, G := sc.G, lo := sc.lo,
      Y := sc.Y, scaled_component_has := sc.scaled_component_has, n_at_least_one := succ_eq_mul_succ, log_bound_34 := h_log_bound_118.trans h_indep_family_2, sc_T_lower_bound := sc.sc_T_lower_bound,
      t_upper_bound := sc.t_upper_bound, chain_edge_lengths_positive := inv_pos.2 pow_pos_fact, linear_log_cubic_bound := dominating_seq_bound, tau_positive_2 := sc.tau_positive_2, tau_le_bound_2 := hτ_le,
      scale_bound := ratio_power_bound }
  have implication_growth_bound_instance : ∀ (d : ℕ) (T₁ : ℝ), sc.T ≤ T₁ → T₁ ^ d ≤ sc.T ^ c → (β' * T₁) ^ d ≤ (g.β * sc.T) ^ c →
      integral_section_main d sc' g' T₁ := by
    intro d T₁ t_le_max h_poly_ideal h_le_min_2
    have h_t1_pos : 0 < T₁ := by linarith only [t_le_max, valuation_subring_integral]
    refine ⟨forall_g_product_bound.trans t_le_max, exp_bound_5.trans t_le_max, h_poly_ideal.trans (h_bound_122.trans (show g.β ≤ β' by linarith only [h_beta_bound_7, beta_ne_zero])),
      h_le_min_2.trans hlo, h_le_min_2.trans hΛ, h_coe_to_nnreal_2, fun q hq => ⟨(volume_real_thin_eq q hq).1, (volume_real_thin_eq q hq).2.trans ?_⟩, h_bound_plus_kappa⟩
    exact mul_le_mul_of_nonneg_left (by linarith only [inv_anti₀ (pow_pos h_t1_pos d) h_poly_ideal]) (Nat.cast_nonneg _)
  have beta_bound_sq : β' * sc.T ≤ (g.β * sc.T) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right beta_bound_3 valuation_subring_integral.le
    have h4 : 4 * (g.β * sc.T ^ 2) ≤ g.β * (g.β * sc.T ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [h_beta_lower]) (mul_nonneg beta_ne_zero.le (sq_nonneg _))
    linarith only [h1, h4]
  have h_pow_ineq_4 : (β' * sc.T) ^ c' ≤ (g.β * sc.T) ^ c := by
    calc (β' * sc.T) ^ c' ≤ ((g.β * sc.T) ^ 2) ^ c' :=
          pow_le_pow_left₀ (mul_pos beta_nonneg valuation_subring_integral).le beta_bound_sq c'
      _ = (g.β * sc.T) ^ (2 * c') := by rw [← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ (analytic_approx.trans hP1) (by omega)
  have h_et_bound : (sc.T ^ (c' + 20))⁻¹ ≤ sc.T ^ (-20 : ℝ) := by
    rw [Real.rpow_neg valuation_subring_integral.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos valuation_subring_integral _) (pow_le_pow_right₀ analytic_approx (by omega))
  have h_infimum_bound_2 : filter_condition_structure c' sc' g' :=
    ⟨⟨⟨inv_anti₀ (pow_pos valuation_subring_integral _) (pow_le_pow_right₀ analytic_approx (by omega)), h_inv_beta_le_tau⟩,
      implication_growth_bound_instance c' sc.T le_rfl (pow_le_pow_right₀ analytic_approx (by omega)) h_pow_ineq_4⟩,
      h_pow_ineq_4.trans h_det_norm_lower_bound, (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by omega)).trans term_puulbx, ⟨h_omega_tendsto.1, h_log_bound_118, h_et_bound⟩⟩
  have h_beta_t_ge_one : 1 ≤ β' * sc.T := one_le_mul_of_one_le_of_one_le (by linarith only [h_beta_bound_7, h_beta_lower]) analytic_approx
  have hTT' : sc.T ≤ sc.T ^ (c' + 20) := le_self_pow₀ analytic_approx (by omega)
  set Q : ℝ := (g.β * sc.T) ^ (c' + 21 + 1) with q_zero_eq
  have h_q_plus_one_bound : 1 ≤ Q := one_le_pow₀ (analytic_approx.trans hP1)
  have h_beta_bound_9 : β' * sc.T ^ (c' + 20) ≤ Q := by
    have e2 : 4 * sc.T ^ (c' + 21) ≤ sc.T ^ (c' + 21 + 1) := by
      rw [pow_succ sc.T (c' + 21)]; nlinarith only [pow_pos valuation_subring_integral (c' + 21), h_sc_lower_bound]
    have h_r_prime : g.β ≤ g.β ^ (c' + 21 + 1) := le_self_pow₀ (by linarith only [h_beta_lower]) (by omega)
    calc β' * sc.T ^ (c' + 20) ≤ (4 * g.β * sc.T) * sc.T ^ (c' + 20) :=
          mul_le_mul_of_nonneg_right beta_bound_3 pow_pos_fact.le
      _ = g.β * (4 * sc.T ^ (c' + 21)) := by ring
      _ ≤ g.β ^ (c' + 21 + 1) * sc.T ^ (c' + 21 + 1) :=
          mul_le_mul h_r_prime e2 (mul_nonneg (by norm_num) (pow_pos valuation_subring_integral _).le) (pow_pos beta_ne_zero _).le
      _ = Q := by rw [q_zero_eq, mul_pow]
  have h_beta_le_q : β' * sc.T ≤ Q := (mul_le_mul_of_nonneg_left hTT' beta_nonneg.le).trans h_beta_bound_9
  have h_is_closed_t : (sc.T ^ (c' + 20)) ^ cF ≤ sc.T ^ c := by
    rw [← pow_mul]; exact pow_le_pow_right₀ analytic_approx (le_trans (Nat.mul_le_mul_right cF (by omega)) hcF)
  have beta_pow_bound_3 : (β' * sc.T ^ (c' + 20)) ^ cF ≤ (g.β * sc.T) ^ c := by
    calc (β' * sc.T ^ (c' + 20)) ^ cF ≤ Q ^ cF := pow_le_pow_left₀ (mul_pos beta_nonneg pow_pos_fact).le h_beta_bound_9 cF
      _ = (g.β * sc.T) ^ ((c' + 21 + 1) * cF) := by rw [q_zero_eq, ← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ (analytic_approx.trans hP1) hcF
  set K0 : ℝ := (β' * sc.T) ^ c' with adjoin_def_2
  have h_one_le_k0 : 1 ≤ K0 := one_le_pow₀ h_beta_t_ge_one
  set E : ℕ := cF + c' * (n' + 2) with h_e_def_3
  have h_strict_witness : 1 ≤ sc.Y ^ n' := one_le_pow₀ h_r_bound_le_qy
  have witness_in_submodule : 1 ≤ Q ^ E := one_le_pow₀ h_q_plus_one_bound
  set A : ℝ := pairwise_ord_bounded * sc.Y ^ n' * Q ^ E with ha_def_2
  have hA1 : 1 ≤ A :=
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ A := mul_le_mul (mul_le_mul hR1 h_strict_witness zero_le_one r_nonneg.le) witness_in_submodule zero_le_one
          (mul_nonneg r_nonneg.le (by linarith only [h_strict_witness]))
  have h_poly_coeff_nonneg : 0 < A := by linarith only [hA1]
  have sym_alg_map_eq : ∀ x : ℝ, ∀ e : ℕ, 0 ≤ x → x ≤ Q → e ≤ E → x ^ e ≤ Q ^ E := fun x e hx hxQ he =>
    (pow_le_pow_left₀ hx hxQ e).trans (pow_le_pow_right₀ h_q_plus_one_bound he)
  have h_y_eq_2 : ∀ y : ℝ, y ≤ Q ^ E → sc.Y ^ n' * y ≤ A := fun y hy => by
    calc sc.Y ^ n' * y ≤ sc.Y ^ n' * Q ^ E := mul_le_mul_of_nonneg_left hy (by linarith only [h_strict_witness])
      _ ≤ pairwise_ord_bounded * (sc.Y ^ n' * Q ^ E) := le_mul_of_one_le_left (mul_nonneg (by linarith only [h_strict_witness]) (by linarith only [witness_in_submodule])) hR1
      _ = A := by rw [ha_def_2, mul_assoc]
  set b : ℕ := n' + ⌈Real.logb 2 A⌉₊ with b_def_3
  have h_lattice_summable : A ≤ 2 ^ b := by
    have h := filter_bound_lower_estimate h_poly_coeff_nonneg 0
    simp only [pow_zero, one_mul, filter_bound_exponent, mul_zero, zero_add] at h
    exact h.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))
  let k : Fin (m + 1) → ℕ := fun i => b + (m - (i : ℕ)) * filter_bound_exponent K0 m
  have h_dim_bound : ∀ i, (2 : ℝ) ^ b ≤ 2 ^ k i := fun i => pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
  have h_sub_ne_zero : ∀ i, pairwise_ord_bounded * (β' * sc.T) ^ c' ≤ (2 : ℝ) ^ k i := fun i => by
    have h1 : (β' * sc.T) ^ c' ≤ sc.Y ^ n' * Q ^ E :=
      (sym_alg_map_eq _ _ (mul_pos beta_nonneg valuation_subring_integral).le h_beta_le_q ((Nat.le_mul_of_pos_right c' (by omega)).trans (Nat.le_add_left _ _))).trans
        (le_mul_of_one_le_left (by linarith only [witness_in_submodule]) h_strict_witness)
    calc pairwise_ord_bounded * (β' * sc.T) ^ c' ≤ pairwise_ord_bounded * (sc.Y ^ n' * Q ^ E) := mul_le_mul_of_nonneg_left h1 r_nonneg.le
      _ = A := by rw [ha_def_2, mul_assoc]
      _ ≤ _ := h_lattice_summable.trans (h_dim_bound i)
  have eval_sum_result : ∀ i, sc.Y ^ n' * (β' * sc.T) ^ (c' * (n' + 1)) ≤ (2 : ℝ) ^ k i := fun i =>
    (h_y_eq_2 _ (sym_alg_map_eq _ _ (mul_pos beta_nonneg valuation_subring_integral).le h_beta_le_q
      ((Nat.mul_le_mul_left c' (by omega : n' + 1 ≤ n' + 2)).trans (Nat.le_add_left _ _)))).trans (h_lattice_summable.trans (h_dim_bound i))
  have h_power_bound_13 : ∀ i, sc.Y ^ n' * (β' * sc.T ^ (c' + 20)) ^ cF ≤ (2 : ℝ) ^ k i := fun i =>
    (h_y_eq_2 _ (sym_alg_map_eq _ _ (mul_pos beta_nonneg pow_pos_fact).le h_beta_bound_9 (Nat.le_add_right _ _))).trans (h_lattice_summable.trans (h_dim_bound i))
  have h_log_eq : Real.log Q ≤ Θ := by
    have : Real.log Q = ((c' : ℝ) + 22) * Real.log (g.β * sc.T) := by
      rw [q_zero_eq, Real.log_pow]; push_cast; ring
    rw [this]; exact log_p_le_bound
  have height_log_bound : Real.log A ≤ Θ ^ 2 + n' * Θ + E * Θ := by
    have e : Real.log A = Real.log pairwise_ord_bounded + n' * Real.log sc.Y + E * Real.log Q := by
      rw [ha_def_2, Real.log_mul (mul_pos r_nonneg (pow_pos (by linarith only [h_r_bound_le_qy]) n')).ne' (pow_pos (by linarith only [h_q_plus_one_bound]) E).ne',
        Real.log_mul r_nonneg.ne' (pow_pos (by linarith only [h_r_bound_le_qy]) n').ne', Real.log_pow, Real.log_pow]
    rw [e]
    have h1 : (n' : ℝ) * Real.log sc.Y ≤ n' * Θ := mul_le_mul_of_nonneg_left h_log_y_eq quadratic_form_real_part_nonnegativity
    have h2 : (E : ℝ) * Real.log Q ≤ E * Θ := mul_le_mul_of_nonneg_left h_log_eq (Nat.cast_nonneg _)
    linarith only [second_component_4, h1, h2]
  have log_k_nonneg : Real.log K0 ≤ c' * Θ := by
    rw [adjoin_def_2, Real.log_pow]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_log (mul_pos beta_nonneg valuation_subring_integral) h_beta_le_q).trans h_log_eq) h_ratio_bound_13
  have hm : (m : ℝ) ≤ Θ := by
    have : (m : ℝ) ≤ r := by exact_mod_cast hS.m_le_r
    linarith only [this, hS.r_le]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h_special_derivation : (E : ℝ) = cF + c' * (n' + 2) := by rw [h_e_def_3]; push_cast; ring
  have theta_cubed_bound : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
    have := mul_le_mul_of_nonneg_right h_theta_ge_100 (sq_nonneg Θ); linarith only [this]
  have h_remaining_34 : Θ ≤ Θ ^ 3 := by linarith only [hsq, theta_cubed_bound, h_theta_ge_100]
  have h_theta_sq_le_cube : Θ ^ 2 ≤ Θ ^ 3 := by linarith only [hsq, theta_cubed_bound, h_theta_ge_100]
  have log_nonneg_24 : ∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2 := by
    intro i
    have linear_le_tower : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have log_two_le_one : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
    have hceil : ∀ x : ℝ, 1 ≤ x → (⌈Real.logb 2 x⌉₊ : ℝ) * Real.log 2 ≤ Real.log x + Real.log 2 := by
      intro x hx
      have h := (Nat.ceil_lt_add_one (Real.logb_nonneg (b := 2) (by norm_num) hx)).le
      calc (⌈Real.logb 2 x⌉₊ : ℝ) * Real.log 2 ≤ (Real.logb 2 x + 1) * Real.log 2 :=
            mul_le_mul_of_nonneg_right h linear_le_tower.le
        _ = Real.log x + Real.log 2 := by rw [Real.logb, add_mul, div_mul_cancel₀ _ linear_le_tower.ne', one_mul]
    rw [Real.log_pow]
    have hki : (k i : ℝ) ≤ b + m * filter_bound_exponent K0 m := by
      have : k i ≤ b + m * filter_bound_exponent K0 m := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
      exact_mod_cast this
    have hb : (b : ℝ) * Real.log 2 ≤ n' + Real.log A + 1 := by
      have h1 := hceil A hA1
      have h2 : (n' : ℝ) * Real.log 2 ≤ n' := mul_le_of_le_one_right quadratic_form_real_part_nonnegativity log_two_le_one.le
      rw [b_def_3]; push_cast; linarith only [h1, h2, log_two_le_one]
    have hd : (filter_bound_exponent K0 m : ℝ) * Real.log 2 ≤ 4 * m + c' * Θ + 1 := by
      have h1 := hceil K0 h_one_le_k0
      have h2 : (4 * m : ℝ) * Real.log 2 ≤ 4 * m := mul_le_of_le_one_right (by positivity) log_two_le_one.le
      simp only [filter_bound_exponent]; push_cast; linarith only [h1, h2, log_two_le_one, log_k_nonneg]
    have factorial_divisibility_preservation : (k i : ℝ) * Real.log 2 ≤ (b : ℝ) * Real.log 2 + m * ((filter_bound_exponent K0 m : ℝ) * Real.log 2) := by
      linarith only [mul_le_mul_of_nonneg_right hki linear_le_tower.le]
    have h_half_dim : (m : ℝ) * ((filter_bound_exponent K0 m : ℝ) * Real.log 2) ≤ m * (4 * m + c' * Θ + 1) :=
      mul_le_mul_of_nonneg_left hd hm0
    have p1 : (n' : ℝ) * Θ ≤ 2 * Θ ^ 3 := by linarith only [mul_le_mul_of_nonneg_right hn' h_cast_nonneg_4]
    have p2 : (c' : ℝ) * ((n' : ℝ) * Θ) ≤ c' * (2 * Θ ^ 3) := mul_le_mul_of_nonneg_left p1 h_ratio_bound_13
    have two_pow_le_ack_three : (m : ℝ) * (4 * m + c' * Θ + 1) ≤ Θ * (4 * Θ + c' * Θ + 1) :=
      mul_le_mul hm (by linarith only [hm]) (by linarith only [mul_nonneg h_ratio_bound_13 h_cast_nonneg_4, hm0]) h_cast_nonneg_4
    have pow_four_le_two_pow : (cF : ℝ) * Θ ≤ cF * Θ ^ 3 := mul_le_mul_of_nonneg_left h_remaining_34 cf_log_nonneg
    have primrec2_const_second : (c' : ℝ) * Θ ≤ c' * Θ ^ 3 := mul_le_mul_of_nonneg_left h_remaining_34 h_ratio_bound_13
    have hecke_Hv_satisfies_condition : (c' : ℝ) * Θ ^ 2 ≤ c' * Θ ^ 3 := mul_le_mul_of_nonneg_left h_theta_sq_le_cube h_ratio_bound_13
    rw [h_special_derivation] at height_log_bound
    have log_bound_8 : (k i : ℝ) * Real.log 2 ≤ (3 + cF + 5 * c') * Θ ^ 3 := by
      linarith only [factorial_divisibility_preservation, hb, h_half_dim, height_log_bound, hn', p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, primrec2_const_second, hecke_Hv_satisfies_condition, theta_cubed_bound, hsq, h_theta_ge_100]
    linarith only [log_bound_8, hB]
  have tau_fixes_f : sc.τ ≤ ((sc.T ^ (c' + 20)) ^ cF)⁻¹ := by
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le
    have h1 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one valuation_subring_integral]; linarith only [sc.linear_log_cubic_bound, (div_le_one valuation_subring_integral).mpr analytic_approx, analytic_approx]
    have obtain_result_2 : sc.τ ≤ sc.e :=
      sc.tau_le_bound_2.trans ((pow_le_of_le_one h0 h1 (by norm_num)).trans (div_le_self sc.chain_edge_lengths_positive.le analytic_approx))
    exact obtain_result_2.trans (he.trans (inv_anti₀ (pow_pos pow_pos_fact _) h_is_closed_t))
  have h_q_exists_3 : ∀ i, (2 : ℝ) ^ k i ≤ Real.exp sc.T := fun i => by
    rw [← Real.exp_log (pow_pos two_pos (k i))]
    exact Real.exp_le_exp.mpr ((log_nonneg_24 i).trans (by linarith only [h_indep_family_2, Real.rpow_nonneg valuation_subring_integral.le (1 / 1000 : ℝ)]))
  have h_w_le_truncation : integral_section_main cF sc' g' (sc.T ^ (c' + 20)) := implication_growth_bound_instance cF _ hTT' h_is_closed_t beta_pow_bound_3
  have h23 : 2 / sc.T ≤ 3 / sc.T := div_le_div_of_nonneg_right (by norm_num) valuation_subring_integral.le
  have h12 : 1 / sc.T ≤ 2 / sc.T := div_le_div_of_nonneg_right (by norm_num) valuation_subring_integral.le
  refine ⟨sc', g', k, h_infimum_bound_2, rfl, rfl, rfl, rfl, rfl, two_pow_log_bound_ge _, rfl, ?_, ?_,
    fun i => (Nat.le_add_right n' _).trans (Nat.le_add_right b _), filter_geometric_sequence_bound h_one_le_k0 m b, h_sub_ne_zero, eval_sum_result, log_nonneg_24,
    sum_K_indicators_equals_Ioc_indicator g', ?_⟩
  · rw [h_exp_k_eta_eq_target]; linarith only [h23]
  · rw [h_exp_k_eta_eq_target]; linarith only [h12]
  · exact ⟨fun i => (hF w sc' g' (sc.T ^ (c' + 20)) hTT' le_rfl h_w_le_truncation (beta_pow_bound_3.trans h_det_norm_lower_bound) tau_fixes_f h_inv_beta_le_tau _ (2 ^ k i)
      (cone_truncation_of_Ioc_indicator_satisfies_decreasing_property sc'.n g'.β (g'.β * Real.exp (g'.K * g'.η))) (filter_property_of_cone_indicator g' _)
      (cone_indicator_measure_bounded _ _ _) (by push_cast; exact h_power_bound_13 i) (by push_cast; exact h_q_exists_3 i)).some⟩

end spectral_character_approximation.Filter
