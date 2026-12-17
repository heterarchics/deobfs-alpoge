module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.scaled_box_rescaling
public import Proofs.capped_linear_profile

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

open Classical

set_option maxHeartbeats 800000 in
theorem asymptotic_bound_under_hH (hH : uniform_nonempty_property) : ∃ (h_threshold : ℕ) (C : ℝ), ∀ ce : ℕ, h_threshold ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ cost_structure h_cost em : ℝ),
    hypotheses ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ cost_structure h_cost em →
    ∀ Y : solution_data_structure_sieve_construction_estimates w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2))
      (fun α => exponential_decay_weight r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ cost_structure h_cost em,
    shift_invariance_bounds (scaled_box_rescaling q₁ Y.y) (10 * R + Θ ^ C) (10 * (D + sc.T ^ c)) (10 * o + sc.T ^ (-(9 / 10 : ℝ))) := by
  refine ⟨0, 5, fun ce _ => ⟨1260, fun c hc => ?_⟩⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ cost_structure h_cost em hy Y
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : sc.T ≠ 0 := ne_of_gt (by linarith)
  have hΘ : (100 : ℝ) ≤ Θ := hy.step.ge
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have hc1 : 1 ≤ c := by omega
  have h_third_3 : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk =>
    (pow_le_pow_right₀ h_defect_lower_bound hk).trans hy.step.pow_le
  have h_scaled_bound_le_threshold : Θ ≤ sc.T := by simpa using h_third_3 1 hc1
  have theta_pow_four_pos : Θ ^ 4 ≤ sc.T := h_third_3 4 (by omega)
  have h_continuous_3 : ∀ k : ℕ, k ≤ c → sc.T ^ k ≤ sc.T ^ c := fun k hk => pow_le_pow_right₀ analytic_approx hk
  have hh : sc.T ≤ h := by
    have := hy.transcendental_adjoin_dedekind_finite.t_pow_le_h
    exact (by simpa using h_continuous_3 1 hc1 : sc.T ≤ sc.T ^ c).trans this
  have norm_le_one_2 : (1 : ℝ) ≤ h := by linarith
  have h_mem_t : (100 : ℝ) ≤ h * sc.T := by nlinarith
  have one_le_ht : (1 : ℝ) ≤ h * sc.T := by linarith
  have field_descent_to_polynomial : (100 : ℝ) ^ 5 ≤ sc.T := by
    refine le_trans ?_ (h_third_3 5 (by omega))
    exact pow_le_pow_left₀ (by norm_num) hΘ 5
  have t_plus_s1_ne : (10 : ℝ) ^ 10 ≤ sc.T := by norm_num at field_descent_to_polynomial ⊢; linarith
  have h_indep_family_2 : sc.T * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right hh (by linarith)
  set S : ℝ := (h * sc.T) ^ 9 with hS
  set S₁ : ℝ := 300 * sc.T with hS₁
  set δ' : ℝ := sc.T ^ (-(9 / 10 : ℝ)) / 300 with h_delta_prime_bound
  have nilpotent_approx_bound : 0 < sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have t_inv_span_singleton : sc.T⁻¹ ≤ sc.T ^ (-(9 / 10 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have rpow_le_one_2 : sc.T ^ (-(9 / 10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num)
  have h_delta_bound_5 : δ' ≤ 1 := by rw [h_delta_prime_bound]; linarith
  have h_delta_nonneg_3 : 0 ≤ δ' := by rw [h_delta_prime_bound]; positivity
  have h_coeff_bound_4 : 300 * sc.T ≤ h * sc.T := by nlinarith
  have h_pow_le_bound_2 : (300 * sc.T) ^ 8 ≤ (h * sc.T) ^ 8 := pow_le_pow_left₀ (by linarith) h_coeff_bound_4 8
  have h_pow_le_pow_28 : (h * sc.T) ^ 8 ≤ (h * sc.T) ^ 9 := pow_le_pow_right₀ one_le_ht (by norm_num)
  have exp_t_lower_bound : (300 * sc.T) ^ 8 ≤ S := h_pow_le_bound_2.trans h_pow_le_pow_28
  have sieve_card_bound : parameter_constraints_predicate_height_bounds S S₁ δ' := by
    refine ⟨?_, ?_, ?_, exp_t_lower_bound, ?_, h_delta_bound_5, ?_⟩
    · have : h * sc.T ≤ (h * sc.T) ^ 9 := le_self_pow₀ one_le_ht (by norm_num)
      linarith
    · rw [hS₁]; norm_num at t_plus_s1_ne ⊢; linarith
    · have h1 : (1 : ℝ) ≤ S₁ := by rw [hS₁]; linarith
      exact (le_self_pow₀ h1 (by norm_num)).trans exp_t_lower_bound
    · rw [hS₁, h_delta_prime_bound, one_div, mul_inv]
      have : (300 : ℝ)⁻¹ * sc.T⁻¹ ≤ (300 : ℝ)⁻¹ * sc.T ^ (-(9 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left t_inv_span_singleton (by norm_num)
      linarith
    · refine ⟨sc.ω, ?_⟩
      rw [hS, ← pow_mul]
      exact (pow_le_pow_right₀ one_le_ht (by omega)).trans hy.transcendental_adjoin_dedekind_finite.scale_bound
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_q1_ge_one : (1 : ℝ) ≤ q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₁)
  have one_le_sc_pow_ten : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
  have h_q1_le_q_3 : (q₁ : ℝ) ≤ q := by nlinarith [hy.q1_t_pow_le_q]
  have hlq : Real.log q ≤ Θ := hy.log_q_le_t
  have h_log_pos_6 : 0 ≤ Real.log q := Real.log_nonneg integral_valued_implies_bounded_denominator
  have log_q_le_z_2 : Real.log q₁ ≤ Real.log q := Real.log_le_log (by linarith) h_q1_le_q_3
  have h_log_nonneg_44 : 0 ≤ Real.log q₁ := Real.log_nonneg h_q1_ge_one
  have hM : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ Θ := hy.step.names
  have height_product_bound_height_invariance_and_dependence : Real.log ((∏ _α : σ₀ × Fin (r + 1), (q : ℝ)) * ∏ _α : σ₀ × Fin (r + 1), (q₁ : ℝ)) ≤
      (2 * Θ) ^ 2 := by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q ≤ Θ * Θ :=
      mul_le_mul hM hlq h_log_pos_6 (by linarith)
    have h2 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q₁ ≤ Θ * Θ :=
      mul_le_mul hM (log_q_le_z_2.trans hlq) h_log_nonneg_44 (by linarith)
    nlinarith
  have hθ : (((1 / 10 : ℝ≥0)) : ℝ) = 1 / 10 := by norm_num
  have eval_sum_result : (((10 : ℝ≥0)) : ℝ) = 10 := by norm_num
  have nonvanishing_log_representation : Real.log (2 * Θ / δ') ≤ 3 * Θ := by
    have hpos : 0 < 2 * Θ / δ' := by rw [h_delta_prime_bound]; positivity
    have hle : 2 * Θ / δ' ≤ sc.T ^ 3 := by
      rw [h_delta_prime_bound, div_le_iff₀ (by positivity)]
      have h1 : sc.T ^ 3 * (sc.T ^ (-(9 / 10 : ℝ)) / 300) ≥ sc.T ^ 3 * (sc.T⁻¹ / 300) := by
        have : sc.T⁻¹ / 300 ≤ sc.T ^ (-(9 / 10 : ℝ)) / 300 := by linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have h2 : sc.T ^ 3 * (sc.T⁻¹ / 300) = sc.T * sc.T / 300 := by
        field_simp
      nlinarith
    calc Real.log (2 * Θ / δ') ≤ Real.log (sc.T ^ 3) := Real.log_le_log hpos hle
      _ = 3 * Real.log sc.T := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * Θ := by
        have h_log_abs_norm : Real.log sc.T ≤ Θ := by
          refine le_trans ?_ hy.step.hT
          exact Real.log_le_log (by linarith) (by nlinarith)
        linarith
  have hK : 100 * (((1 / 10 : ℝ≥0) : ℝ) + 2) * (2 * Θ) * (1 + Real.log (2 * Θ / δ')) + 10 ≤
      1300 * Θ ^ 2 := by
    rw [hθ]
    have h1 : 0 ≤ 420 * Θ := by linarith
    have h2 : 420 * Θ * (1 + Real.log (2 * Θ / δ')) ≤ 420 * Θ * (1 + 3 * Θ) :=
      mul_le_mul_of_nonneg_left (by linarith) h1
    have h3 : 100 * ((1 : ℝ) / 10 + 2) * (2 * Θ) * (1 + Real.log (2 * Θ / δ')) =
        420 * Θ * (1 + Real.log (2 * Θ / δ')) := by ring
    nlinarith
  have mf_height_exponent_bound : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have theta_plus_four_le : Θ ≤ Θ ^ 2 := by nlinarith
  have h_theta_bound_6 : 10000 * Θ ^ 2 ≤ Θ ^ 4 := by
    have : Θ ^ 4 = Θ ^ 2 * Θ ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right mf_height_exponent_bound (by positivity)
  have theta_cubed_bound : (10 : ℝ) ^ 6 ≤ Θ ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hΘ 3
  have theta_pow_le_sc : 10 ^ 6 * Θ ^ 2 ≤ Θ ^ 5 := by
    have : Θ ^ 5 = Θ ^ 2 * Θ ^ 3 := by ring
    rw [this, mul_comm]; exact mul_le_mul_of_nonneg_left theta_cubed_bound (by positivity)
  have hR : R ≤ Θ := hy.theta_K_power_le_T
  have hRS : R ≤ S₁ := by rw [hS₁]; linarith
  have hRK : R + 100 * (((1 / 10 : ℝ≥0) : ℝ) + 2) * (2 * Θ) * (1 + Real.log (2 * Θ / δ')) + 10 ≤ S₁ := by
    rw [hS₁]; linarith
  have hD0 : D ≤ h * sc.T := hy.d_le_h_t
  have iterated_tower_bounds_2 : (10 : ℝ) ^ 20 ≤ sc.T ^ 2 := by
    calc (10 : ℝ) ^ 20 = ((10 : ℝ) ^ 10) ^ 2 := by norm_num
      _ ≤ sc.T ^ 2 := pow_le_pow_left₀ (by norm_num) t_plus_s1_ne 2
  have hX : (10 : ℝ) ^ 20 ≤ h * sc.T := by nlinarith
  have h_large_prime : Real.log S ≤ 9 * sc.T := by
    have : Real.log S ≤ 9 * Θ := by
      rw [hS, Real.log_pow]; push_cast; linarith [hy.step.hT]
    linarith
  have hS1 : (1 : ℝ) ≤ S := by rw [hS]; exact one_le_pow₀ one_le_ht
  have h_poly_coeff_nonneg : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) (Real.log_nonneg hS1)
  have hA : S₁ ^ 6 * Real.log S ≤ 9 * 300 ^ 6 * sc.T ^ 7 := by
    have reduction_coordinate_height_dichotomy : 0 ≤ S₁ ^ 6 := by positivity
    calc S₁ ^ 6 * Real.log S ≤ S₁ ^ 6 * (9 * sc.T) := mul_le_mul_of_nonneg_left h_large_prime reduction_coordinate_height_dichotomy
      _ = 9 * 300 ^ 6 * sc.T ^ 7 := by rw [hS₁]; ring
  have aw_sq_bound : sc.T ^ 7 ≤ (h * sc.T) ^ 4 := by
    have e1 : sc.T ^ 7 ≤ sc.T ^ 8 := pow_le_pow_right₀ analytic_approx (by norm_num)
    have e2 : sc.T ^ 8 = (sc.T * sc.T) ^ 4 := by ring
    have eval_rename_sum_inr_eq_aeval_map : (sc.T * sc.T) ^ 4 ≤ (h * sc.T) ^ 4 := pow_le_pow_left₀ (by positivity) h_indep_family_2 4
    linarith
  have hX1 : h * sc.T ≤ (h * sc.T) ^ 4 := le_self_pow₀ one_le_ht (by norm_num)
  have h_iterated_bound_3 : (10 : ℝ) ^ 100 ≤ (h * sc.T) ^ 5 := by
    calc (10 : ℝ) ^ 100 = ((10 : ℝ) ^ 20) ^ 5 := by norm_num
      _ ≤ (h * sc.T) ^ 5 := pow_le_pow_left₀ (by norm_num) hX 5
  have four_a_sq_bound : 0 ≤ (h * sc.T) ^ 4 := by positivity
  have h_dvd_div : S = (h * sc.T) ^ 4 * (h * sc.T) ^ 5 := by rw [hS]; ring
  have h_det_norm_lower_bound : (10 : ℝ) ^ 100 * (h * sc.T) ^ 4 ≤ (h * sc.T) ^ 4 * (h * sc.T) ^ 5 := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left h_iterated_bound_3 four_a_sq_bound
  have obtain_extra_2 : D + 10 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have h_last_hyp_2 : D ≤ S / 10 ^ 9 := by linarith
  have third_component_5 := matrix_word_data.predicate_zmod_theta_transform_bound (q := fun _ : σ₀ × Fin (r + 1) => q) sieve_card_bound (1 / 10)
    (by rw [hθ, hS₁]; linarith) (fun _ => q₁) (σ := 2 * Θ) (by linarith) (by rw [hS₁]; linarith) height_product_bound_height_invariance_and_dependence hRS
    hRK h_last_hyp_2 Y.rat
  have aeval_homogeneous_scaling_span_integrality_transcendence := matrix_word_data.predicate_smul_bound sieve_card_bound 10 (by rw [eval_sum_result, hS₁]; linarith) hRK obtain_extra_2 third_component_5
  unfold scaled_box_rescaling
  refine predicate_monotone_upper_predicate_height_bounds aeval_homogeneous_scaling_span_integrality_transcendence ?_ ?_ ?_
  · have bounded_height_and_index_main_implication : Θ ^ (5 : ℝ) = Θ ^ 5 := by exact_mod_cast Real.rpow_natCast Θ 5
    rw [eval_sum_result, bounded_height_and_index_main_implication]; linarith
  · have h_pow_le_pow_37 : sc.T ^ 9 ≤ sc.T ^ c := h_continuous_3 9 (by omega)
    have h_pow_nonneg : 0 ≤ sc.T ^ 7 := by positivity
    have bilinear_vanishing_main_implication : sc.T ^ 9 = sc.T ^ 7 * sc.T ^ 2 := by ring
    have h_pow_bound_37 : (10 : ℝ) ^ 20 * sc.T ^ 7 ≤ sc.T ^ 7 * sc.T ^ 2 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left iterated_tower_bounds_2 h_pow_nonneg
    rw [eval_sum_result]; linarith
  · rw [eval_sum_result, hθ, h_delta_prime_bound]
    linarith

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework_2
