module
public import Proofs.weighted_sum_construction_3
public import Proofs.sieve_inequality_bounds
public import Proofs.sieve_equidist_bound
public import Proofs.sieve_equidistribution_estimate
public import Proofs.l2_tower_comparison_bound
public import Proofs.free_lattice_independence
public import Proofs.bijective_action_lattice_bound
public import Proofs.monotone_approximability_radius

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace spectral_character_approximation.normalization_structure.power_decay_inequalities

theorem root_inequality_from_power {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) {N : ℕ} (hN : N ≠ 0) (h : a ^ N ≤ T) :
    a ≤ T ^ (1 / (N : ℝ)) := by
  rw [← pow_le_pow_iff_left₀ ha (Real.rpow_nonneg hT _) hN, ← Real.rpow_natCast (T ^ (1 / (N : ℝ))),
    ← Real.rpow_mul hT, one_div_mul_cancel (Nat.cast_ne_zero.2 hN), Real.rpow_one]
  exact h

theorem sqrt_mul_sq_le_mul {n D : ℝ} (hn : 1 ≤ n) (hD : 0 ≤ D) : Real.sqrt (n * D ^ 2) ≤ n * D := by
  have h0 : 0 ≤ n * D ^ 2 * (n - 1) := mul_nonneg (mul_nonneg (by linarith) (sq_nonneg D)) (by linarith)
  calc Real.sqrt (n * D ^ 2) ≤ Real.sqrt ((n * D) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = n * D := Real.sqrt_sq (mul_nonneg (by linarith) hD)

theorem power_decay_inequality_power_decay_inequalities {T r : ℝ} (hT : 1 ≤ T) (hr : 0 ≤ r) (hx : r + 100 ≤ T ^ (1 / 1000 : ℝ)) :
    18 * (r + 1) ^ 2 * T ^ (-(1 / 3 : ℝ)) ≤ T ^ (-(1 / 243 : ℝ)) := by
  have valuation_subring_integral : 0 < T := by linarith
  have hx3 : (T ^ (1 / 1000 : ℝ)) ^ 3 = T ^ (3 / 1000 : ℝ) := by
    rw [← Real.rpow_natCast (T ^ (1 / 1000 : ℝ)) 3, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have hle : 18 * (r + 1) ^ 2 ≤ (T ^ (1 / 1000 : ℝ)) ^ 3 := by
    have h1 : (r + 1) ^ 2 ≤ (T ^ (1 / 1000 : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc 18 * (r + 1) ^ 2 ≤ T ^ (1 / 1000 : ℝ) * (T ^ (1 / 1000 : ℝ)) ^ 2 :=
          mul_le_mul (by linarith) h1 (by positivity) (by linarith)
      _ = (T ^ (1 / 1000 : ℝ)) ^ 3 := by ring
  calc 18 * (r + 1) ^ 2 * T ^ (-(1 / 3 : ℝ)) ≤ (T ^ (1 / 1000 : ℝ)) ^ 3 * T ^ (-(1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg valuation_subring_integral.le _)
    _ = T ^ ((3 / 1000 : ℝ) + -(1 / 3 : ℝ)) := by rw [hx3, ← Real.rpow_add valuation_subring_integral]
    _ ≤ T ^ (-(1 / 243 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem linear_power_bound {T β ϖ : ℝ} (hT : 1 ≤ T) (hx : 100 ≤ T ^ (1 / 1000 : ℝ)) (hβ : T ≤ β) (hϖ : 2 / 5 * β ≤ ϖ) :
    3 * (4 * (2 * T ^ (-(1 / 243 : ℝ))) + 20 * T ^ (-(1 / 243 : ℝ)) + 100 / ϖ) ≤ 20 * T ^ (-(1 / 729 : ℝ)) := by
  have valuation_subring_integral : 0 < T := by linarith
  have h5 : 0 ≤ T ^ (-(1 / 243 : ℝ)) := Real.rpow_nonneg valuation_subring_integral.le _
  have reduction_coordinate_height_dichotomy : 0 ≤ T ^ (-(1 / 729 : ℝ)) := Real.rpow_nonneg valuation_subring_integral.le _
  have h1 : 84 * T ^ (-(1 / 243 : ℝ)) ≤ T ^ (-(1 / 729 : ℝ)) := by
    calc 84 * T ^ (-(1 / 243 : ℝ)) ≤ T ^ (1 / 1000 : ℝ) * T ^ (-(1 / 243 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) h5
      _ = T ^ ((1 / 1000 : ℝ) + -(1 / 243 : ℝ)) := (Real.rpow_add valuation_subring_integral _ _).symm
      _ ≤ T ^ (-(1 / 729 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have h_varpi_ne_zero : 0 < ϖ := by linarith
  have h2 : 3 * (100 / ϖ) ≤ 750 / T := by
    rw [← mul_div_assoc, div_le_div_iff₀ h_varpi_ne_zero valuation_subring_integral]
    linarith
  have h3 : 750 / T ≤ T ^ (-(1 / 729 : ℝ)) := by
    have hxx : T ^ (1 / 1000 : ℝ) * T ^ (1 / 1000 : ℝ) = T ^ (2 / 1000 : ℝ) := by
      rw [← Real.rpow_add valuation_subring_integral]
      norm_num
    calc 750 / T ≤ T ^ (2 / 1000 : ℝ) / T := by
          rw [div_le_div_iff_of_pos_right valuation_subring_integral, ← hxx]
          nlinarith
      _ = T ^ ((2 / 1000 : ℝ) - 1) := (Real.rpow_sub_one valuation_subring_integral.ne' _).symm
      _ ≤ T ^ (-(1 / 729 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  generalize 100 / ϖ = A at h2 ⊢
  generalize 750 / T = B at h2 h3
  linarith

end spectral_character_approximation.normalization_structure.power_decay_inequalities

namespace spectral_character_approximation.normalization_structure.sieve_inequality_bounds
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data

set_option maxHeartbeats 800000 in
theorem le_bound_with_parameters {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) {r : ℕ}
    (hx : (r : ℝ) + 100 ≤ sc.T ^ (1 / 1000 : ℝ))
    {Q Q' q q' : ℕ} [NeZero Q] [NeZero Q'] [NeZero q] [NeZero q']
    (h_q_le_q_prime_2 : (q' : ℝ) * sc.T ^ 10 ≤ Q') (h_mem_3 : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (approximation_bound_4 : (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q)
    (h_log_eq : Real.log Q + Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} {g' : Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (hab : ∀ α m μ, g' α m μ ≤ a m μ)
    (extended_configuration_data : ∀ α, w.field_sieve_data sc Q (g' α)) (J : w.field_sieve_data sc q a) (v : option_int_type) (boolean_component_weight : ∀ u : ℤ, v = some u → |u| ≤ 2) :
    Le zmod_shift_add (sieve_equidistribution.indicator_map (fun _ : Unit × Fin (r + 1) => Q') v 0 (sieve_equidistribution.scaled_zmod_module (Q := fun _ => Q) 0 extended_configuration_data))
      (sieve_equidistribution.indicator_map (fun _ : Unit × Fin (r + 1) => q') v 0 (sieve_equidistribution.scaled_zmod_module (Q := fun _ => q) 0 fun _ => J))
      (2 * zmod_equidistribution_main.sieve_decay_power sc 5) := by
  classical
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : 0 < sc.T := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) = r + 1 := by simp
  have hnm : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hcard]; linarith
  have h_log_nonneg_7 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  have log_q_nonneg_3 : 0 ≤ Real.log (Q' : ℝ) := Real.log_natCast_nonneg Q'
  have cumulative_implication : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have hQq : (q : ℝ) * sc.T ^ 4 ≤ Q := le_trans (mul_le_mul_of_nonneg_left cumulative_implication (Nat.cast_nonneg _)) h_mem_3
  have pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_prod_ne_zero : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hxx : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) = sc.T ^ ((1 / 1000 : ℝ) + 1 / 1000) :=
          (Real.rpow_add valuation_subring_integral _ _).symm
      _ ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have weight_product_bound : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := Real.rpow_nonneg valuation_subring_integral.le _
  have he1 : zmod_equidistribution_main.sieve_decay_power sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by rw [zmod_equidistribution_main.sieve_decay_power]; norm_num
  have h_e_sq_le_iterate : zmod_equidistribution_main.sieve_decay_power sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by rw [zmod_equidistribution_main.sieve_decay_power]; norm_num
  have hc : ∀ α : Unit × Fin (r + 1), ((((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + 0 : ℝ≥0) : ℝ) ≤ r := fun α => by
    simp only [add_zero, NNReal.coe_natCast]
    exact_mod_cast Nat.sub_le _ _
  have h1 : ∀ α : Unit × Fin (r + 1), Le (zmod_equidistribution_main.zmod_add_from_other_mod Q q)
      (approximation_data_field_sieve_construction.smul ((((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + 0)) (extended_configuration_data α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
      (approximation_data_field_sieve_construction.smul ((((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + 0)) J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (r * zmod_equidistribution_main.sieve_decay_power sc 1) := fun α =>
    matrix_word_data.le_monotone_in_delta (matrix_word_data.smul_le_mono (zmod_equidistribution_main.l2_comparison_between_families (hab α) (extended_configuration_data α) J hQq hT pair_second_component) _)
      (mul_le_mul_of_nonneg_right (hc α) weight_product_bound)
  have hpi : Le zmod_shift_add (sieve_equidistribution.scaled_zmod_module (Q := fun _ => Q) 0 extended_configuration_data) (sieve_equidistribution.scaled_zmod_module (Q := fun _ => q) 0 fun _ => J)
      (Real.sqrt (∑ _α : Unit × Fin (r + 1), ((r : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 1) ^ 2)) := matrix_word_data.le_pi_root_sum_square h1
  have hsq : Real.sqrt (∑ _α : Unit × Fin (r + 1), ((r : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 1) ^ 2) ≤ (r + 1) * (r * zmod_equidistribution_main.sieve_decay_power sc 1) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    exact power_decay_inequalities.sqrt_mul_sq_le_mul (by linarith) (mul_nonneg hr0 weight_product_bound)
  have infimum_related_value := product_sieve_inequality hT (Φ := Unit) (r := r) 0 hnm (Q := fun _ => Q) (fun _ => pair_second_component) extended_configuration_data
    (S := (r + 1) * Real.log Q) (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard])
  have hS : Real.log (∏ _α : Unit × Fin (r + 1), (Q : ℝ)) ≤ (r + 1) * Real.log Q := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hcard]
  have nonvanishing_log_representation : Real.log (∏ _α : Unit × Fin (r + 1), (Q' : ℝ)) + Real.log (∏ _α : Unit × Fin (r + 1), (Q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Real.log_pow, Real.log_pow, hcard]
    have h2 : ((r : ℝ) + 1) * (Real.log Q + Real.log Q') ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul (by linarith) h_log_eq (by linarith) (Real.rpow_nonneg valuation_subring_integral.le _)
    have h3 : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
      rw [← Real.rpow_add valuation_subring_integral]
      exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    linarith
  have hq : ∀ _α _β : Unit × Fin (r + 1), (3 : ℝ) ^ r * (r + 1) * (q' : ℝ) * sc.T ^ 4 ≤ q := fun _ _ => by
    have h0 : (0 : ℝ) ≤ (q' : ℝ) * 3 ^ r * (r + 1) := by positivity
    calc (3 : ℝ) ^ r * (r + 1) * q' * sc.T ^ 4 = ((q' : ℝ) * 3 ^ r * (r + 1)) * sc.T ^ 4 := by ring
      _ ≤ ((q' : ℝ) * 3 ^ r * (r + 1)) * sc.T ^ 10 := mul_le_mul_of_nonneg_left cumulative_implication h0
      _ ≤ q := approximation_bound_4
  have h_p_divides := sieve_equidistribution.approximation_error_bound_sieve_equidistribution (Q := fun _ => Q) (q := fun _ => q) (Q' := fun _ => Q') (q' := fun _ => q')
    hT v boolean_component_weight 0 (by simp only [NNReal.coe_zero, add_zero]; linarith) _ _ (matrix_word_data.le_monotone_in_delta hpi hsq) infimum_related_value hS
    (fun _ => le_trans (mul_le_mul_of_nonneg_left cumulative_implication (Nat.cast_nonneg _)) h_q_le_q_prime_2) hq nonvanishing_log_representation hnm
  refine matrix_word_data.le_monotone_in_delta h_p_divides ?_
  have h_s_le_bound : ((r : ℝ) + 1) * Real.log Q ≤ sc.T := by
    have : ((r : ℝ) + 1) * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul (by linarith) pair_second_component h_log_nonneg_7 (Real.rpow_nonneg valuation_subring_integral.le _)
    linarith
  have hk : sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) (((r : ℝ) + 1) * Real.log Q) ≤ 2 * zmod_equidistribution_main.sieve_decay_power sc 1 := by
    rw [he1]
    unfold sqrt_three_tau_power_plus_tau_h
    have ha : (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_mul valuation_subring_integral.le]
      exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    have hb : sc.T ^ (-3 : ℝ) * (((r : ℝ) + 1) * Real.log Q) ≤ sc.T ^ (-(2 / 3 : ℝ)) := by
      calc sc.T ^ (-3 : ℝ) * (((r : ℝ) + 1) * Real.log Q) ≤ sc.T ^ (-3 : ℝ) * sc.T :=
            mul_le_mul_of_nonneg_left h_s_le_bound (Real.rpow_nonneg valuation_subring_integral.le _)
        _ = sc.T ^ ((-3 : ℝ) + 1) := by rw [Real.rpow_add valuation_subring_integral, Real.rpow_one]
        _ ≤ sc.T ^ (-(2 / 3 : ℝ)) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    have h_norm_sq_bound_9 : (2 * sc.T ^ (-(1 / 3 : ℝ))) ^ 2 = 4 * sc.T ^ (-(2 / 3 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (sc.T ^ (-(1 / 3 : ℝ))) 2, ← Real.rpow_mul valuation_subring_integral.le]
      norm_num
    have h2n : 0 ≤ 2 * sc.T ^ (-(1 / 3 : ℝ)) := mul_nonneg (by norm_num) (Real.rpow_nonneg valuation_subring_integral.le _)
    calc Real.sqrt (3 * (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + sc.T ^ (-3 : ℝ) * (((r : ℝ) + 1) * Real.log Q))
        ≤ Real.sqrt ((2 * sc.T ^ (-(1 / 3 : ℝ))) ^ 2) := Real.sqrt_le_sqrt (by rw [h_norm_sq_bound_9]; linarith)
      _ = 2 * sc.T ^ (-(1 / 3 : ℝ)) := Real.sqrt_sq h2n
  have eval2_homogeneous_scaling_compatible_embedding_lifting : Real.sqrt (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ r + 1 := by
    rw [hcard]
    calc Real.sqrt ((r : ℝ) + 1) ≤ Real.sqrt (((r : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = r + 1 := Real.sqrt_sq (by linarith)
  have a3 := power_decay_inequalities.power_decay_inequality_power_decay_inequalities analytic_approx hr0 hx
  rw [← he1, ← h_e_sq_le_iterate] at a3
  simp only [NNReal.coe_zero, add_zero]
  have a1 : (r : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤
      r * zmod_equidistribution_main.sieve_decay_power sc 1 * (r + 1) := mul_le_mul_of_nonneg_left eval2_homogeneous_scaling_compatible_embedding_lifting (mul_nonneg hr0 weight_product_bound)
  have a2 : 8 * (r : ℝ) * sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) (((r : ℝ) + 1) * Real.log Q) ≤ 8 * r * (2 * zmod_equidistribution_main.sieve_decay_power sc 1) :=
    mul_le_mul_of_nonneg_left hk (by positivity)
  nlinarith [mul_nonneg (mul_nonneg hr0 hr0) weight_product_bound, mul_nonneg hr0 weight_product_bound]

end spectral_character_approximation.normalization_structure.sieve_inequality_bounds

namespace spectral_character_approximation.normalization_structure
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

set_option maxHeartbeats 800000 in
theorem main_existence_lemma_sieve_approximation : ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → zmod_equidistribution_main.sieve_condition sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ r → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.pairing_map i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q Q' q q' : ℕ) [NeZero Q] [NeZero Q'] [NeZero q] [NeZero q'], (q' : ℝ) * sc.T ^ 10 ≤ Q' → (q : ℝ) * sc.T ^ 10 ≤ Q →
      (Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log Q + Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) →
      10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' →
    ∀ (J₁ : ∀ α, w.field_sieve_data sc Q (truncated_weighted_sum_by_index g f r k α)) (multiplicative_map_structure : ∀ α, w.field_sieve_data sc Q (truncated_weighted_sum_above_index g f r m α))
      (J : w.field_sieve_data sc q (weighted_indicator_sum_sieve_approximation_2 g f)),
      Le zmod_shift_add (construct_from_J1_J2 r k m J₁ multiplicative_map_structure Q' ϖ R) (construct_from_J r 0 J q' ϖ R) (20 * zmod_equidistribution_main.sieve_decay_power sc 6) := by
  refine ⟨2000, ?_⟩
  intro w sc g parameter_constraints_main h_intro_var hT h_intro_30 Θ r m k h_intro_var_5 h_tower_conditions h_intro_51 r_le_theta hΘ h_third_3 h_intro_25 h_extra_hypothesis_2 h_intro_29 ϖ i₀ h_var hϖ f _hf h_remaining_17 R hR
    h_multiplicative Q Q' q q' _ _ _ _ h_q_le_q_prime_2 h_mem_3 h_compat_2 approximation_bound_4 h_log_eq h_log_inverse_eq hτ J₁ multiplicative_map_structure J
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : 0 < sc.T := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have mf_height_exponent_bound : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h := power_decay_inequalities.root_inequality_from_power (pow_nonneg (by linarith : (0 : ℝ) ≤ Θ) 2) valuation_subring_integral.le (N := 1000) (by norm_num)
      (by rw [← pow_mul]; exact h_third_3)
    simpa using h
  have hx : (r : ℝ) + 100 ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  obtain ⟨-, hW⟩ := parameter_constraints_main
  unfold integral_section_main at hW
  obtain ⟨-, -, h_bound_122, -⟩ := hW
  have hβ : sc.T ≤ g.β := le_trans (le_self_pow₀ analytic_approx (by norm_num)) h_bound_122
  have h_varpi_ne_zero : 2 / 5 * g.β ≤ (ϖ : ℝ) := by
    rw [hϖ]
    have := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg i₀) g.h_eta_pos_4.le)
    nlinarith [g.beta_pos_x]
  have h_extra_param : (0 : ℝ) < ϖ := by linarith [g.beta_pos_x]
  have v_positive : (0 : ℝ≥0) < ϖ := NNReal.coe_pos.1 h_extra_param
  have h_smul_collinear : sc.G ^ 2 ≤ (R : ℝ) / (ϖ : ℝ) := (le_div_iff₀ h_extra_param).2 (by linarith)
  have q_norm_bound_2 : (q' : ℝ) ≤ Q' := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ analytic_approx)) h_q_le_q_prime_2
  have h_ineq_q_prime : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' := le_trans hτ (mul_le_mul_of_nonneg_left q_norm_bound_2 sc.tau_positive_2.le)
  have hnm : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by simp; linarith
  have h_aeval_eq_submodule : ∀ v : option_int_type, ((mk_renaming_perm v : ℝ≥0) : ℝ) ≤ 4 := fun v => by cases v <;> norm_num [mk_renaming_perm]
  have h0 : ∀ v : option_int_type, optional_nnreal_val 0 v = 0 := fun v => by cases v <;> simp [optional_nnreal_val]
  have h_e_sq_le_iterate : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := Real.rpow_nonneg valuation_subring_integral.le _
  have hE : ∀ v : option_int_type, (∀ u : ℤ, v = some u → |u| ≤ 2) → ∀ {g' : Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0},
      (∀ α m μ, g' α m μ ≤ weighted_indicator_sum_sieve_approximation_2 g f m μ) → ∀ extended_configuration_data : ∀ α, w.field_sieve_data sc Q (g' α),
      Le zmod_shift_add (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (sieve_equidistribution.indicator_map (fun _ : Unit × Fin (r + 1) => Q') v 0 (sieve_equidistribution.scaled_zmod_module (Q := fun _ => Q) 0 extended_configuration_data)))
        (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (sieve_equidistribution.indicator_map (fun _ : Unit × Fin (r + 1) => q') v (optional_nnreal_val 0 v)
          (sieve_equidistribution.scaled_zmod_module (Q := fun _ => q) (optional_nnreal_val 0 v) fun _ => J))) (4 * (2 * zmod_equidistribution_main.sieve_decay_power sc 5)) := by
    intro v boolean_component_weight g' hab extended_configuration_data
    rw [h0 v]
    refine matrix_word_data.le_monotone_in_delta (matrix_word_data.smul_le_mono (sieve_inequality_bounds.le_bound_with_parameters hT hx h_q_le_q_prime_2 h_mem_3 approximation_bound_4 h_log_eq hab extended_configuration_data J v boolean_component_weight) _) ?_
    exact mul_le_mul_of_nonneg_right (h_aeval_eq_submodule v) (by linarith)
  have hIs : ∀ v : option_int_type, (∀ u : ℤ, v = some u → |u| ≤ 2) → ∀ {g' : Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
      (extended_configuration_data : ∀ α, w.field_sieve_data sc Q (g' α)),
      matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (sieve_equidistribution.indicator_map (fun _ : Unit × Fin (r + 1) => Q') v 0 (sieve_equidistribution.scaled_zmod_module (Q := fun _ => Q) 0 extended_configuration_data)))
        ((R : ℝ) / (ϖ : ℝ)) (zmod_equidistribution_main.sieve_decay_power sc 5) := by
    intro v boolean_component_weight g' extended_configuration_data
    refine main_sieve_estimate.monotone_approximability_radius.bounded_coeff_monotone_increasing (sieve_equidistribution.secondary_sieve_bound (Q' := fun _ => Q') hT v boolean_component_weight 0 (mk_renaming_perm v) ?_ extended_configuration_data (fun _ => h_ineq_q_prime)
      (fun _ => h_log_eq) hnm) h_smul_collinear
    have := h_aeval_eq_submodule v
    simp only [NNReal.coe_zero, add_zero]
    linarith
  have h_remaining_3 : ∀ v : option_int_type, (∀ u : ℤ, v = some u → |u| ≤ 2) →
      matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (sieve_equidistribution.indicator_map (fun _ : Unit × Fin (r + 1) => q') v (optional_nnreal_val 0 v)
          (sieve_equidistribution.scaled_zmod_module (Q := fun _ => q) (optional_nnreal_val 0 v) fun _ => J))) ((R : ℝ) / (ϖ : ℝ)) (zmod_equidistribution_main.sieve_decay_power sc 5) := by
    intro v boolean_component_weight
    rw [h0 v]
    refine main_sieve_estimate.monotone_approximability_radius.bounded_coeff_monotone_increasing (sieve_equidistribution.secondary_sieve_bound (Q' := fun _ => q') hT v boolean_component_weight 0 (mk_renaming_perm v) ?_ (fun _ => J)
      (fun _ => hτ) (fun _ => h_log_inverse_eq) hnm) h_smul_collinear
    have := h_aeval_eq_submodule v
    simp only [NNReal.coe_zero, add_zero]
    linarith
  have ideal_restriction_norm_bound : ∀ α m' μ, truncated_weighted_sum_by_index g f r k α m' μ ≤ weighted_indicator_sum_sieve_approximation_2 g f m' μ := fun α m' μ => by
    unfold truncated_weighted_sum_by_index; split_ifs <;> simp
  have h_pow_bound_20 : ∀ α m' μ, truncated_weighted_sum_above_index g f r m α m' μ ≤ weighted_indicator_sum_sieve_approximation_2 g f m' μ := fun α m' μ => by
    unfold truncated_weighted_sum_above_index; split_ifs <;> simp
  have exponential_inverse_for_level_two : ∀ u : ℤ, (some (-2) : option_int_type) = some u → |u| ≤ 2 := fun u hu => by
    obtain rfl := Option.some.inj hu; norm_num
  have hm1 : ∀ u : ℤ, (some (-1) : option_int_type) = some u → |u| ≤ 2 := fun u hu => by
    obtain rfl := Option.some.inj hu; norm_num
  have hinf : ∀ u : ℤ, (none : option_int_type) = some u → |u| ≤ 2 := fun u hu => by simp at hu
  have existence_special_eigenvector : matrix_word_data.good_point_condition_predicate_height_bounds (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by decide, fun v => by simp⟩
  unfold construct_from_J1_J2 construct_from_J scaled_combination_filter
  refine matrix_word_data.le_monotone_in_delta (matrix_word_data.smul_le_mono (matrix_word_data.lattice_distance_bound_predicate_height_bounds fin3_embedding_injective existence_special_eigenvector (by norm_num) v_positive (δ := 4 * (2 * zmod_equidistribution_main.sieve_decay_power sc 5))
    (o := zmod_equidistribution_main.sieve_decay_power sc 5) ?_ ?_ ?_) 3) ?_
  · intro i
    fin_cases i
    · exact hE none hinf h_pow_bound_20 multiplicative_map_structure
    · exact hE (some (-2)) exponential_inverse_for_level_two ideal_restriction_norm_bound J₁
    · exact hE (some (-1)) hm1 ideal_restriction_norm_bound J₁
  · intro i
    fin_cases i
    · exact hIs none hinf multiplicative_map_structure
    · exact hIs (some (-2)) exponential_inverse_for_level_two J₁
    · exact hIs (some (-1)) hm1 J₁
  · intro i
    fin_cases i
    · exact h_remaining_3 none hinf
    · exact h_remaining_3 (some (-2)) exponential_inverse_for_level_two
    · exact h_remaining_3 (some (-1)) hm1
  · have hF := power_decay_inequalities.linear_power_bound analytic_approx (by linarith) hβ h_varpi_ne_zero
    have h_tail_sum_2 : zmod_equidistribution_main.sieve_decay_power sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by rw [zmod_equidistribution_main.sieve_decay_power]; norm_num
    have approx_const_exp_bound : zmod_equidistribution_main.sieve_decay_power sc 6 = sc.T ^ (-(1 / 729 : ℝ)) := by rw [zmod_equidistribution_main.sieve_decay_power]; norm_num
    rw [← h_tail_sum_2, ← approx_const_exp_bound] at hF
    push_cast
    linarith

end spectral_character_approximation.normalization_structure

