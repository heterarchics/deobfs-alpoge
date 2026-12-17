module

public import Proofs.exponential_interval_sieve
public import Proofs.zmod_sieve_equidistribution
public import Proofs.diophantine_cone_estimate
public import Proofs.rational_approximation_tow
public import Proofs.sieve_auxiliary_monotone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.filter_growth_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

private theorem monotone_in_K_filter_growth_bounds {m : ℕ} {K K' : ℝ} (hK : K' ≤ K) {Q : Fin (m + 1) → ℕ} (h : modulus_growth_condition_sieve_constructions K Q) :
    modulus_growth_condition_sieve_constructions K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (h i)
  have : (0 : ℝ) ≤ ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l := by positivity
  exact mul_le_mul_of_nonneg_left hK this

private theorem sqrt_power_bound {G m σ : ℝ} (hG : 10 ^ 4 ≤ G) (subgroup_index_finite : m ≤ G) (hσ : 1 ≤ σ)
    (h_sigma_diff_supported : σ ≤ 3 * G ^ 3) :
    G ^ 10 + 20 * (5 * m) * σ * (1 + Real.log (σ / (1 / (2 * G ^ 10)))) + 2 * (1 / (8 * (2 * G ^ 10)))
      ≤ 2 * G ^ 10 := by
  have h_min_spec : 0 < G := by linarith
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ G := by linarith
  have h_g_le_iterate : 0 < G ^ 10 := by positivity
  have hx : σ / (1 / (2 * G ^ 10)) = σ * (2 * G ^ 10) := by field_simp
  have hx0 : 0 < σ * (2 * G ^ 10) := by positivity
  have valuation_ring_hom_prop : σ * (2 * G ^ 10) ≤ G ^ 14 := by
    have h1 : σ * (2 * G ^ 10) ≤ 3 * G ^ 3 * (2 * G ^ 10) := mul_le_mul_of_nonneg_right h_sigma_diff_supported (by positivity)
    have h2 : 3 * G ^ 3 * (2 * G ^ 10) = 6 * G ^ 13 := by ring
    have h3 : 6 * G ^ 13 ≤ G * G ^ 13 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 : G * G ^ 13 = G ^ 14 := by ring
    linarith
  have nonvanishing_log_representation : Real.log (σ / (1 / (2 * G ^ 10))) ≤ 14 * G := by
    rw [hx]
    calc Real.log (σ * (2 * G ^ 10)) ≤ Real.log (G ^ 14) := Real.log_le_log hx0 valuation_ring_hom_prop
      _ = 14 * Real.log G := by rw [Real.log_pow]; norm_num
      _ ≤ 14 * G := by linarith [Real.log_le_sub_one_of_pos h_min_spec]
  have h_log_nonneg_59 : 0 ≤ Real.log (σ / (1 / (2 * G ^ 10))) := by
    rw [hx]; apply Real.log_nonneg
    exact one_le_mul_of_one_le_of_one_le hσ (by have := one_le_pow₀ (n := 10) wronskian_valuation_bounds_2; linarith)
  have hA : 20 * (5 * m) * σ ≤ 300 * G ^ 4 := by
    have : m * σ ≤ G * (3 * G ^ 3) := mul_le_mul subgroup_index_finite h_sigma_diff_supported (by linarith) h_min_spec.le
    nlinarith
  have hB : 20 * (5 * m) * σ * (1 + Real.log (σ / (1 / (2 * G ^ 10)))) ≤ 300 * G ^ 4 * (15 * G) := by
    apply mul_le_mul hA (by linarith) (by linarith) (by positivity)
  have implication_chain_2 : (10 : ℝ) ^ 20 ≤ G ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num) hG 5
    norm_num at this ⊢; linarith
  have hC : 300 * G ^ 4 * (15 * G) ≤ G ^ 10 / 2 := by
    have e1 : 300 * G ^ 4 * (15 * G) = 4500 * G ^ 5 := by ring
    have e2 : G ^ 10 = G ^ 5 * G ^ 5 := by ring
    rw [e1, e2]; nlinarith
  have hD : 2 * (1 / (8 * (2 * G ^ 10))) ≤ G ^ 10 / 2 := by
    have : 2 * (1 / (8 * (2 * G ^ 10))) ≤ 1 := by
      rw [div_eq_mul_inv]; have : (8 * (2 * G ^ 10))⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    nlinarith
  linarith

private theorem log_product_le_pow {G : ℝ} (hG : 10 ^ 4 ≤ G) :
    G ^ 10 + (2 * G ^ 10) ^ 6 * Real.log ((2 * G ^ 10) ^ 8) ≤ G ^ 64 := by
  have h_min_spec : 0 < G := by linarith
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ G := by linarith
  have h2 : 2 * G ^ 10 ≤ G ^ 11 := by
    have : 2 * G ^ 10 ≤ G * G ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e : G * G ^ 10 = G ^ 11 := by ring
    linarith
  have nonvanishing_log_representation : Real.log ((2 * G ^ 10) ^ 8) ≤ 88 * G := by
    rw [Real.log_pow]
    have : Real.log (2 * G ^ 10) ≤ Real.log (G ^ 11) := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at this
    have hl := Real.log_le_sub_one_of_pos h_min_spec
    push_cast at this ⊢
    nlinarith
  have hp : (2 * G ^ 10) ^ 6 = 64 * G ^ 60 := by ring
  have hp0 : 0 ≤ (2 * G ^ 10) ^ 6 := by positivity
  have field_descent_to_valuation : (10 : ℝ) ^ 12 ≤ G ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hG 3
    norm_num at this ⊢; linarith
  calc G ^ 10 + (2 * G ^ 10) ^ 6 * Real.log ((2 * G ^ 10) ^ 8)
      ≤ G ^ 10 + 64 * G ^ 60 * (88 * G) := by rw [hp] at hp0 ⊢; nlinarith
    _ ≤ G ^ 64 := by
      have e1 : G ^ 64 = G ^ 61 * G ^ 3 := by ring
      have e2 : G ^ 10 ≤ G ^ 61 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
      have eval_rename_sum_inr_eq_aeval_map : 0 ≤ G ^ 61 := by positivity
      have bounded_rational_projection_from_linear_map : 64 * G ^ 60 * (88 * G) = 5632 * G ^ 61 := by ring
      rw [e1, bounded_rational_projection_from_linear_map]; nlinarith

private theorem composite_power_inequality {T G m : ℝ} (hT : 10 ^ 8 ≤ T) (h_ideal_gen_prop : T ≤ G) (h_applied_8 : m ≤ T) :
    100 / T + 5 * m * (1 / (2 * G ^ 10)) + 3 * (1 / (8 * (2 * G ^ 10))) ≤ T ^ (-((1 / 3 : ℝ) ^ 4)) := by
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ G := by linarith
  have h_g_le_iterate : T ^ 3 ≤ G ^ 10 := by
    have h1 : T ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ valuation_subring_integral.le h_ideal_gen_prop 3
    have h2 : G ^ 3 ≤ G ^ 10 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
    linarith
  have implies_chain_step : 5 * T ^ 2 ≤ T ^ 3 := by
    have e : T ^ 3 = T * T ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h_mt_le_sq : m * T ≤ T ^ 2 := by
    have e : T ^ 2 = T * T := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right h_applied_8 valuation_subring_integral.le
  have a1 : 5 * m * (1 / (2 * G ^ 10)) ≤ 1 / T := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) valuation_subring_integral]
    nlinarith
  have a2 : 3 * (1 / (8 * (2 * G ^ 10))) ≤ 1 / T := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) valuation_subring_integral]
    nlinarith
  have h1 : T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 4)) :=
    Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h2 : T ^ (-(1 / 2 : ℝ)) = (Real.sqrt T)⁻¹ := by
    rw [Real.rpow_neg valuation_subring_integral.le, ← Real.sqrt_eq_rpow]
  set t := Real.sqrt T with t_def
  have h_norm_sq_nonneg : t * t = T := Real.mul_self_sqrt valuation_subring_integral.le
  have height_of_finite_family_nonneg : 0 < t := Real.sqrt_pos.mpr valuation_subring_integral
  have ht : 102 ≤ t := by nlinarith
  have h3 : 100 / T + 1 / T + 1 / T ≤ t⁻¹ := by
    have e : 100 / T + 1 / T + 1 / T = 102 / T := by ring
    rw [e, ← h_norm_sq_nonneg, div_le_iff₀ (by positivity)]
    field_simp
    linarith
  linarith

theorem main_filter_theorem : ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R' : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R' →
      (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], modulus_growth_condition_sieve_constructions ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (K : ∀ i, w.field_sieve_data sc (Q i) a) (B : product_finite_type → ultrametric_germ_davenport (κ := κ) Q), uniform_random_variable B →
      w.approximation_sequence ((sieve_construction (κ := κ) ϖ R' K).Y B) (sc.G ^ 64) (sc.G ^ 64) (zmod_equidistribution_main.sieve_decay_power sc 4) := by
  obtain ⟨c₀, hc₀⟩ := spectral_character_approximation.Filter.approximation_bounds.existence_of_uniform_constant_cone_evaluation_bounds_2
  refine ⟨c₀ + 13000, ?_⟩
  intro w sc g h_infimum_bound_2 Θ hΘ h_scaled_bound_le_threshold κ m hm h_m_le_theta kappa_le_theta ϖ R' h_open_condition le_bound_x decomposition_x h_radius_bound_2 Q _ hQ log_p_le_bound a K B hB
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_ideal_gen_prop : sc.T ≤ sc.G := sc.t_upper_bound
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have theta_pow_le_sct : Θ ^ c₀ ≤ sc.T := (pow_le_pow_right₀ h_defect_lower_bound (by omega)).trans h_scaled_bound_le_threshold
  have cast_expansion_eq : (10 : ℝ) ^ 8 ≤ sc.T := by
    have h1 : Θ ^ 4 ≤ Θ ^ (c₀ + 13000) := pow_le_pow_right₀ h_defect_lower_bound (by omega)
    have h2 : (100 : ℝ) ^ 4 ≤ Θ ^ 4 := pow_le_pow_left₀ (by norm_num) hΘ 4
    norm_num at h2 ⊢; linarith
  have h_implication : (10 : ℝ) ^ 4 ≤ sc.G := by linarith
  have h_min_spec : 0 < sc.G := by linarith
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := by linarith
  have theta_le_t_2 : Θ ≤ sc.T := by
    have : Θ ≤ Θ ^ (c₀ + 13000) := le_self_pow₀ h_defect_lower_bound (by omega)
    linarith
  have padic_data_mono : filter_condition_structure c₀ sc g := h_infimum_bound_2.mono (by omega)
  have h_main_result_4 : modulus_growth_condition_sieve_constructions ((g.β * sc.T) ^ c₀) Q :=
    monotone_in_K_filter_growth_bounds (pow_le_pow_right₀ h_infimum_bound_2.beta_times_T_lower_bound (by omega)) hQ
  obtain ⟨hA, -⟩ := hc₀ w sc g padic_data_mono Θ hΘ theta_pow_le_sct κ m hm h_m_le_theta kappa_le_theta ϖ R' h_open_condition le_bound_x decomposition_x h_radius_bound_2 Q h_main_result_4 log_p_le_bound a K B hB
  set G := sc.G with h_zero_2
  set S₁ : ℝ := 2 * G ^ 10 with hS₁
  set σ : ℝ := 1 + (κ : ℝ) * ((m : ℝ) + 1) * sc.T ^ (1 / 1000 : ℝ) with sigma_def
  have l_pos : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg valuation_subring_integral.le _
  have h_le_smul_symm : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ sc.T) (by norm_num : (1 / 1000 : ℝ) ≤ 1)
    simpa using this
  have hσ1 : 1 ≤ σ := by have : (0 : ℝ) ≤ (κ : ℝ) * ((m : ℝ) + 1) * sc.T ^ (1 / 1000 : ℝ) := by positivity
                         linarith
  have h_sigma_diff_supported : σ ≤ 3 * G ^ 3 := by
    have hk : (κ : ℝ) ≤ sc.T := kappa_le_theta.trans theta_le_t_2
    have hm1 : (m : ℝ) + 1 ≤ 2 * sc.T := by linarith
    have h1 : (κ : ℝ) * ((m : ℝ) + 1) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T * (2 * sc.T) * sc.T := by
      apply mul_le_mul (mul_le_mul hk hm1 (by positivity) valuation_subring_integral.le) h_le_smul_symm l_pos (by positivity)
    have h2 : sc.T * (2 * sc.T) * sc.T ≤ 2 * G ^ 3 := by
      have : sc.T ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ valuation_subring_integral.le h_ideal_gen_prop 3
      nlinarith
    have h3 : (1 : ℝ) ≤ G ^ 3 := one_le_pow₀ wronskian_valuation_bounds_2
    linarith
  have hcard : Real.log (Fintype.card (ultrametric_germ_davenport (κ := κ) Q)) ≤ σ ^ 2 := by
    have h1 : (Fintype.card (ultrametric_germ_davenport (κ := κ) Q) : ℝ) = ∏ α : is_norm_on_R2 κ m, (Q α.2 : ℝ) := by
      simp [ultrametric_germ_davenport, Fintype.card_pi, ZMod.card]
    rw [h1, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α.2))]
    have h2 : ∑ α : is_norm_on_R2 κ m, Real.log (Q α.2) ≤ ∑ _α : is_norm_on_R2 κ m, sc.T ^ (1 / 1000 : ℝ) :=
      Finset.sum_le_sum fun α _ => (log_p_le_bound α.2).trans (by linarith)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul] at h2
    push_cast at h2
    nlinarith
  have hS0 : 0 < S₁ := by positivity
  have h_iso : G ≤ G ^ 3 := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)
  have field_descent_to_valuation : (10 : ℝ) ^ 12 ≤ G ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) h_implication 3
    norm_num at this ⊢; linarith
  have h_degree_bound_7 : 4 * G ^ 3 ≤ G ^ 10 := by
    have e : G ^ 10 = G ^ 7 * G ^ 3 := by ring
    have h7 : G ≤ G ^ 7 := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have valuation_subring_integrality_6 : 8 * G ^ 3 ≤ S₁ := by rw [hS₁]; linarith
  have hr : matrix_word_data.height_increment_crt.main_hypothesis_bundle_main_sieve_estimate (S₁ ^ 8) S₁ (1 / S₁) := by
    refine ⟨?_, le_rfl, ?_, ?_, ⟨sc.ω, ?_⟩⟩
    · linarith
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    · rw [div_le_one (by positivity)]; linarith
    · have h1 : S₁ ^ 8 ≤ G ^ 81 := by
        have e : G ^ 81 = G * (G ^ 10) ^ 8 := by ring
        have e2 : S₁ ^ 8 = 2 ^ 8 * (G ^ 10) ^ 8 := by rw [hS₁]; ring
        rw [e, e2]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : (S₁ ^ 8) ^ 140 ≤ (G ^ 81) ^ 140 := pow_le_pow_left₀ (by positivity) h1 140
      have h3 : (G ^ 81) ^ 140 ≤ G ^ (c₀ + 13000) := by
        rw [← pow_mul]; exact pow_le_pow_right₀ wronskian_valuation_bounds_2 (by omega)
      exact h2.trans (h3.trans h_infimum_bound_2.scale_bound)
  have hθ : ((5 * (m : ℝ≥0) : ℝ≥0) : ℝ) ≤ S₁ := by
    push_cast
    have : (m : ℝ) ≤ G := h_m_le_theta.trans (theta_le_t_2.trans h_ideal_gen_prop)
    linarith
  have subgroup_index_finite : (m : ℝ) ≤ G := h_m_le_theta.trans (theta_le_t_2.trans h_ideal_gen_prop)
  have hR := sqrt_power_bound h_implication subgroup_index_finite hσ1 h_sigma_diff_supported
  have key := matrix_word_data.height_increment_crt.tow_bound hr (η := 1 / (8 * S₁)) le_rfl
    (by rw [div_le_one (by positivity)]; linarith) hB
    ((scaled_combination_filter ϖ R' fun v => filter_construction_from_bijective (κ := κ) K v).fix B hB) (5 * (m : ℝ≥0)) hθ hσ1 (by linarith) hcard hA
    (by push_cast; linarith)
    (by have : G ^ 10 ≤ S₁ ^ 8 / 4 := by
          have e : S₁ ^ 8 / 4 = 64 * (G ^ 10) ^ 8 := by rw [hS₁]; ring
          rw [e]; nlinarith [one_le_pow₀ (n := 10) wronskian_valuation_bounds_2, one_le_pow₀ (n := 7) (one_le_pow₀ (n := 10) wronskian_valuation_bounds_2),
            (by ring : (G ^ 10) ^ 8 = G ^ 10 * (G ^ 10) ^ 7)]
        exact this)
  refine main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w key ?_ ?_ ?_
  · push_cast
    have : S₁ ≤ G ^ 64 := by
      have e : G ^ 64 = G ^ 54 * G ^ 10 := by ring
      have root_decomposition_last : G ≤ G ^ 54 := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)
      rw [hS₁, e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · exact log_product_le_pow h_implication
  · push_cast
    exact composite_power_inequality cast_expansion_eq h_ideal_gen_prop (h_m_le_theta.trans theta_le_t_2)

end spectral_character_approximation.Filter.filter_growth_bounds
