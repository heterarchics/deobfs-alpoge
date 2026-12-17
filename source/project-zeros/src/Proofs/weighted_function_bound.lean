module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.sieve_equidistribution_estimate
public import Proofs.weighted_integral_scaling
public import Proofs.normalized_level_factor
public import Proofs.convex_sum_pairing_bounds
public import Proofs.approximation_transfer_2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.weighted_function_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

def weight_coefficient (β : ℝ) (r : ℕ) (l : Fin (ceiling_step_count β r + 1)) : ℝ≥0 :=
  ((ceiling_step_count β r - l + r : ℕ) : ℝ≥0) / (((ceiling_step_count β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r)

def weighted_function_construction {Φ : Type} (h η β : ℝ) (r : ℕ) (local_embedding : Φ × Fin (r + 1) → grid_function_type) : integral_section_main Φ β r → ℕ → ℝ → ℝ≥0 :=
  fun x => weight_coefficient β r x.2 • (local_embedding x.1).iterative_join h η

theorem main_existence_bound_weighted_function_existence : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_real_value US zc : ℝ} {local_embedding : Φ × Fin (r + 1) → grid_function_type} {Q : ℕ} [NeZero Q],
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    (∀ α j k, (local_embedding α j k : ℝ) ≤ r * ((local_embedding α j k : ℝ) - local_embedding α (j + 1) k)) →
    (∀ α j k, local_embedding α j k ≤ sieve_construction_estimates.op_a r η k₀ α.2 j k) → (∀ α j k, ¬ sieve_construction_estimates.exp_in_range_condition η k → local_embedding α j k = 0) →
    h_real_value ≤ Real.log Q → Real.log Q ≤ US →
    ∀ J : ∀ α : Φ × Fin (r + 1), w.field_sieve_data sc Q ((local_embedding α).iterative_join h η),
      ∃ h_approx_field : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc Q (weighted_function_construction h η β r local_embedding x),
        corner_distance_structure (approximation_data_field_sieve_construction.smul (total_step_count β r : ℝ≥0) (lift_scaled_box (β := β) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))
          (sieve_equidistribution.scaled_zmod_module (2 * r : ℝ≥0) h_approx_field)
          ((total_step_count β r : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card (integral_section_main Φ β r))) := by
  refine ⟨0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc local_embedding Q _ hN hR max_reverse_upper_2 hle _ hlo hhi J
  have h_log_cubed_eq_2 : ∀ l : Fin (ceiling_step_count β r + 1), weight_coefficient β r l ≤ 1 := fun l => by
    unfold weight_coefficient
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast (show ceiling_step_count β r - (l : ℕ) + r ≤ ceiling_step_count β r - (l : ℕ) + 2 * r by omega)
  have h_theta_param_2 : ∀ x : integral_section_main Φ β r, (weight_coefficient β r x.2 • local_embedding x.1).valid_encoding_structure_conditional_midpoint_protocol r k₀ (log_two_over_eta_ceil η) := fun x =>
    weighted_integral_smul_bounds.smul_P_satisfies hN (i := x.1.2) _ (h_log_cubed_eq_2 x.2) (max_reverse_upper_2 x.1) (hle x.1)
  have h_step_mean : ∀ x : integral_section_main Φ β r, Nonempty (w.field_sieve_data sc Q (weighted_function_construction h η β r local_embedding x)) := fun x => by
    have hs := (hR.theorem_sieve_with_prime_q0 _ (h_theta_param_2 x)).1 Q hlo hhi
    rw [weighted_integral_smul_bounds.smul_commutes_with] at hs
    exact hs
  refine ⟨fun x => (h_step_mean x).some, ?_⟩
  set h_approx_field : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc Q (weighted_function_construction h η β r local_embedding x) := fun x => (h_step_mean x).some
  set s : ℝ := Real.sqrt (100 * sc.e * sc.T) with hs
  have hr1 := hN.h_r_ge_one_2
  have h_delta_bound_3 : (total_step_count β r : ℝ≥0) ≠ 0 := by
    unfold total_step_count; exact_mod_cast (show ceiling_step_count β r + 2 * r ≠ 0 by omega)
  have hc : ∀ l : Fin (ceiling_step_count β r + 1), (total_step_count β r : ℝ≥0) * normalized_level_factor β r l = ((ceiling_step_count β r - l + r : ℕ) : ℝ≥0) := fun l => by
    unfold normalized_level_factor; rw [mul_div_cancel₀ _ h_delta_bound_3]
  have hd : ∀ l : Fin (ceiling_step_count β r + 1),
      (((ceiling_step_count β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r) * weight_coefficient β r l = ((ceiling_step_count β r - l + r : ℕ) : ℝ≥0) := fun l => by
    unfold weight_coefficient; rw [mul_div_cancel₀]; positivity
  have box_extension_bound : ∀ x : integral_section_main Φ β r,
      corner_distance_structure (approximation_data_field_sieve_construction.smul ((total_step_count β r : ℝ≥0) * normalized_level_factor β r x.2) (J x.1).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
        (approximation_data_field_sieve_construction.smul ((((ceiling_step_count β r - (x.2 : ℕ) : ℕ) : ℝ≥0)) + 2 * r) (h_approx_field x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
        (2 * (total_step_count β r : ℝ) * s) := fun x X hX => by
    have hcd : ((total_step_count β r : ℝ≥0) * normalized_level_factor β r x.2) • (local_embedding x.1).iterative_join h η =
        ((((ceiling_step_count β r - (x.2 : ℕ) : ℕ) : ℝ≥0)) + 2 * r) • weighted_function_construction h η β r local_embedding x := by
      show _ = _ • (weight_coefficient β r x.2 • _)
      rw [smul_smul, hc, hd]
    refine (weighted_integral_smul_bounds.dist_scaled_Y_bound (J x.1) (h_approx_field x) _ _ hcd hX).trans ?_
    have h1 : (((total_step_count β r : ℝ≥0) * normalized_level_factor β r x.2 : ℝ≥0) : ℝ) ≤ total_step_count β r := by
      rw [hc]; unfold total_step_count; push_cast; exact_mod_cast (show ceiling_step_count β r - (x.2 : ℕ) + r ≤ ceiling_step_count β r + 2 * r by omega)
    have h2 : ((((ceiling_step_count β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r : ℝ≥0) : ℝ) ≤ total_step_count β r := by
      have h2' : ((ceiling_step_count β r - (x.2 : ℕ) : ℕ) : ℝ) + 2 * r ≤ (total_step_count β r : ℝ) := by
        unfold total_step_count; exact_mod_cast (show ceiling_step_count β r - (x.2 : ℕ) + 2 * r ≤ ceiling_step_count β r + 2 * r by omega)
      simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using h2'
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    nlinarith
  have hL : ∀ X : product_finite_type → integral_section_main Φ β r → ZMod Q, uniform_random_variable X →
      (approximation_data_field_sieve_construction.smul (total_step_count β r : ℝ≥0) (lift_scaled_box (β := β) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))).Y X =
        (approximation_data_field_sieve_construction.iInf_mem_x fun x : integral_section_main Φ β r =>
          approximation_data_field_sieve_construction.smul ((total_step_count β r : ℝ≥0) * normalized_level_factor β r x.2) (J x.1).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y X := fun X hX => by
    show (total_step_count β r : ℝ≥0) • _ = _
    rw [weighted_indicator_approximation.polynomial_eval_rewrite _ X hX]
    show (total_step_count β r : ℝ≥0) • span_of_finset_pairwise Finset.univ _ = span_of_finset_pairwise Finset.univ _
    rw [additive_combinatorics_sieve.scalar_mul_sum_commutes]
    refine finset_sum_congr_modular_pair_constructions fun x _ => ?_
    show (total_step_count β r : ℝ≥0) • (normalized_level_factor β r x.2 • _) = ((total_step_count β r : ℝ≥0) * normalized_level_factor β r x.2) • _
    rw [mul_smul]
  have h_sum_bound_3 : 2 * s ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := by
    have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
    have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
    have he : sc.e ≤ sc.T ^ (-20 : ℝ) := hR.env.main_hypothesis_implies_conclusion_main_hypothesis_bundle.2.2
    have h_lower_bound_14 : (400 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (400 : ℝ) ≤ 10 ^ 3) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hR.env.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
    have key : 400 * sc.e * sc.T ≤ sc.T ^ (-(2 / 3) : ℝ) := by
      have u_pow_pos : sc.T ^ (-20 : ℝ) * sc.T = sc.T ^ (-19 : ℝ) := by
        rw [show (-19 : ℝ) = -20 + 1 by norm_num, Real.rpow_add valuation_subring_integral, Real.rpow_one]
      have hsplit : sc.T ^ (-(2 / 3) : ℝ) = sc.T ^ (-19 : ℝ) * sc.T ^ (55 / 3 : ℝ) := by
        rw [← Real.rpow_add valuation_subring_integral]; norm_num
      have h_det_norm_lower_bound : sc.T ≤ sc.T ^ (55 / 3 : ℝ) := by
        calc sc.T = sc.T ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ sc.T ^ (55 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
      have hpos : 0 ≤ sc.T ^ (-19 : ℝ) := (Real.rpow_pos_of_pos valuation_subring_integral _).le
      calc 400 * sc.e * sc.T ≤ 400 * (sc.T ^ (-20 : ℝ) * sc.T) := by
            have := sc.chain_edge_lengths_positive; nlinarith
        _ = sc.T ^ (-19 : ℝ) * 400 := by rw [u_pow_pos]; ring
        _ ≤ sc.T ^ (-19 : ℝ) * sc.T ^ (55 / 3 : ℝ) := mul_le_mul_of_nonneg_left (h_lower_bound_14.trans h_det_norm_lower_bound) hpos
        _ = _ := hsplit.symm
    have h2s : 2 * s = Real.sqrt (400 * sc.e * sc.T) := by
      have hA : (0 : ℝ) ≤ 100 * sc.e * sc.T := by have := sc.chain_edge_lengths_positive; positivity
      rw [hs, show (400 : ℝ) * sc.e * sc.T = 2 ^ 2 * (100 * sc.e * sc.T) by ring,
        Real.sqrt_mul' (2 ^ 2) hA, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h2s]
    unfold zmod_equidistribution_main.sieve_decay_power
    calc Real.sqrt (400 * sc.e * sc.T) ≤ Real.sqrt (sc.T ^ (-(2 / 3) : ℝ)) := Real.sqrt_le_sqrt key
      _ = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  intro X hX
  rw [hL X hX]
  refine (matrix_word_data.corner_distance_structure.iInf_mem_x box_extension_bound X hX).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hρ : (0 : ℝ) ≤ total_step_count β r := by positivity
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  rw [show (Fintype.card (integral_section_main Φ β r) : ℝ) * (2 * (total_step_count β r : ℝ) * s) ^ 2 =
      (2 * (total_step_count β r : ℝ) * s) ^ 2 * (Fintype.card (integral_section_main Φ β r) : ℝ) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hcard : 0 ≤ Real.sqrt (Fintype.card (integral_section_main Φ β r)) := Real.sqrt_nonneg _
  calc 2 * (total_step_count β r : ℝ) * s * Real.sqrt (Fintype.card (integral_section_main Φ β r))
      = (total_step_count β r : ℝ) * (2 * s) * Real.sqrt (Fintype.card (integral_section_main Φ β r)) := by ring
    _ ≤ (total_step_count β r : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card (integral_section_main Φ β r)) := by gcongr

end spectral_character_approximation.main_sieve_estimate.weighted_function_existence
