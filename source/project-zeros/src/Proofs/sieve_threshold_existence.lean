module
public import Proofs.weighted_sum_construction_3
public import Proofs.complexity_bound_proof
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.scale_reduction_transfer
public import Proofs.sieve_good_constant_exists
public import Proofs.power_decay_sieve_bounds
public import Proofs.step_function_interval_partition
public import Proofs.sieve_radius_smoothness_bounds
public import Proofs.approximation_construction_bounds
public import Proofs.cone_construction_equidistribution
public import Proofs.measurable_weight_properties
public import Proofs.weight_construction_base
public import Proofs.binomial_truncation_equiv
public import Proofs.zmod_sum_cardinality_bounds_2
public import Proofs.sieve_approximation_bounds_6
public import Proofs.additive_sieve_properties
public import Proofs.good_exponent_existence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.order_main_existence
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.normalization_structure

set_option maxHeartbeats 800000 in
theorem order (hTS : pairing_pattern_structure.main_complexity_bound_statement) (h_diff_implies_strict : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ,
    ∃ A' c : ℕ,
    ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c₀ sc g →
    integral_section_main c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → zmod_equidistribution_main.sieve_condition sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r k : ℕ), 1 ≤ r → k ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.pairing_map i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
      (sc.ω.weight_exception_sum_bound (Θ ^ (-(A' : ℝ))) fun P =>
        approx_pair_shift_probabilistic_independence_bounds_2 (Θ ^ (-(A' : ℝ))) (build_cone_element_from_a (w := w) sc.n (truncation_cone_approximation.index_shift_operator r k (truncation_cone_approximation.shifted_threshold_coefficient r (r - k) k (weighted_sum_over_partition g f))) P)
          (fun E => build_W_prime_M_F_from_E sc.n ϖ (r - k) k g f P (restrict_fin_range k (r - k) E))) →
      sc.ω.weight_exception_sum_bound (Θ ^ (-(A : ℝ))) fun P =>
        approx_pair_shift_probabilistic_independence_bounds_2 (Θ ^ (-(A : ℝ))) (build_cone_element_from_a (w := w) sc.n (truncation_cone_approximation.index_shift_operator r k (truncation_cone_approximation.shifted_threshold_coefficient r (r - k) k (weighted_sum_over_partition g f))) P)
          (build_W_prime_M_F_from_E sc.n ϖ r 0 g f P) := by
  obtain ⟨cS, main_implication⟩ := existence_of_good_c_for_sieve_step
  obtain ⟨tower_height_base, hSB⟩ := main_existence_lemma_sieve_approximation
  obtain ⟨cH, h_approximation_9⟩ := main_existence_theorem_sieve_approximation
  refine ⟨cS + tower_height_base + cH, fun ce _ A => ?_⟩
  obtain ⟨vec_to_int, K, -, left_kernel_of_one_minus_eps⟩ := weight_construction_properties.exists_intermediate_moduli h_diff_implies_strict ce
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = cS + tower_height_base + cH + vec_to_int + 729 * (A + 5) + 1000000 * (K + 2) + 20 * ce + 10000 :=
    ⟨_, rfl⟩
  refine ⟨A + 5, c, ?_⟩
  intro w sc g hR hW hG hT hΛ he Θ r k h1 hk hrn r_le_theta lam_ge_hundred h_third_3 h_sep hβ hη ϖ i₀ hK hϖ f hf ht valuation_quadratic_bounds
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := (one_le_pow₀ analytic_approx).trans hW.2.2.1
  have beta_in_t : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := (one_le_pow₀ beta_in_t).trans hG
  have threshold_max_approximation_framework : ∀ c' : ℕ, c' ≤ c → integral_section_main c' sc g sc.T := fun c' h => integral_section_main.property_downward_in_c hW analytic_approx h
  have mG : ∀ c' : ℕ, c' ≤ c → (g.β * sc.T) ^ c' ≤ sc.G := fun c' h => (pow_le_pow_right₀ beta_in_t h).trans hG
  have h_lambda_in_adjoin : ∀ c' : ℕ, c' ≤ c → sc.G ^ c' ≤ sc.ω.Λ := fun c' h => (pow_le_pow_right₀ wronskian_valuation_bounds_2 h).trans hΛ
  have mΘ : ∀ c' : ℕ, c' ≤ c → Θ ^ c' ≤ sc.T := fun c' h => (pow_le_pow_right₀ h_defect_lower_bound h).trans h_third_3
  have hRS : main_hypothesis_bundle_main_sieve_estimate cS sc g := main_hypothesis_bundle_main_sieve_estimate.mono (by omega) hR
  have h_subalgebra_le : main_hypothesis_bundle_main_sieve_estimate tower_height_base sc g := main_hypothesis_bundle_main_sieve_estimate.mono (by omega) hR
  have h_poly_identity : main_hypothesis_bundle_main_sieve_estimate cH sc g := main_hypothesis_bundle_main_sieve_estimate.mono (by omega) hR
  have main_conjunction_third_group_holds : r - k + k = r := Nat.sub_add_cancel hk
  have h_scaled_bound_le_threshold : Θ ≤ sc.T := by simpa using mΘ 1 (by omega)
  obtain ⟨q', q, Q', Q, q₀, _, _, _, _, _, h_ineq_bound_3, h_q_3, h_general_step, hQq, hQQ', hq₀, general_step, lq, h_step_bound_5, log_card_bound, h_last_3, ⟨J⟩, ⟨J₁⟩,
      ⟨multiplicative_map_structure⟩, ⟨J'⟩⟩ := left_kernel_of_one_minus_eps w sc g hR.1.2 (threshold_max_approximation_framework vec_to_int (by omega)) (mG vec_to_int (by omega)) hT he Θ r k h1 hk hrn r_le_theta lam_ge_hundred
    (mΘ vec_to_int (by omega)) h_sep hβ f hf
  have h_k_leq_theta : (K : ℝ) ≤ Θ ^ K := by
    calc (K : ℝ) ≤ 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self.le
      _ ≤ Θ ^ K := pow_le_pow_left₀ (by norm_num) (by linarith) K
  have hK0 : (0 : ℝ) ≤ K * Θ := mul_nonneg (Nat.cast_nonneg K) h_cast_nonneg_4.le
  obtain ⟨Z, z_def_4⟩ : ∃ Z : ℝ, Z = Θ ^ (K + 2) := ⟨_, rfl⟩
  have k_theta_le_z : 2 * K * Θ ≤ Z := by
    have h2 : (2 : ℝ) * K ≤ Θ * Θ ^ K := mul_le_mul (by linarith) h_k_leq_theta (Nat.cast_nonneg K) h_cast_nonneg_4.le
    calc 2 * K * Θ ≤ Θ * Θ ^ K * Θ := mul_le_mul_of_nonneg_right h2 h_cast_nonneg_4.le
      _ = Z := by rw [z_def_4]; ring
  have h_theta_sq_le_z : Θ ^ 2 ≤ Z := z_def_4 ▸ pow_le_pow_right₀ h_defect_lower_bound (by omega)
  have mf_height_exponent_bound : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right lam_ge_hundred h_cast_nonneg_4.le
  have z_lower_bound_2 : 100 ≤ Z := by linarith
  have h_param_12 : Z ^ 1000000 ≤ sc.T := by rw [z_def_4, ← pow_mul]; exact mΘ _ (by omega)
  have h_radial_scaling_diff : Z ≤ sc.T ^ (1 / 1000 : ℝ) :=
    valuation_and_integral_element_tools.power_inequality_exponent_scale_reduction_transfer (N := 1000) (by norm_num) (by linarith) analytic_approx
      (by rw [z_def_4, ← pow_mul]; exact mΘ _ (by omega)) (by norm_num)
  have h_l_ne_zero_2 : ∀ x : ℝ, x ≤ K * Θ → x ≤ Z := fun x hx => by linarith
  have h_log_inverse_eq : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_log_eq : Real.log Q + Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_log_q0_bound : Real.log q₀ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_lin_indep_3 : (r : ℝ) ≤ Z := by linarith
  have h_r_le_r_pow4 : (r : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hσ : (Fintype.card (Unit × Fin (r + 1)) : ℝ) = r + 1 := by simp
  have hnm : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hσ]; linarith
  have map_homogeneous_eq : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ Z := by rw [hσ]; linarith
  have hc' : ((10 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by push_cast; linarith
  have h_aux_11 : sc.n * Real.log sc.Y ≤ Z := by linarith
  have h_group_bound : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ := h_lambda_in_adjoin _ (by omega)
  have g_pow_le_omega : sc.G ^ 100 ≤ sc.ω.Λ := h_lambda_in_adjoin _ (by omega)
  obtain ⟨h_open_condition, h_varpi_le_sc, R, hR1, valuation_compat⟩ := approximation_relation_substitution.main_bound_T_G hW (by omega) hG hK hϖ
  have h_aeval_in_p_2 := approximation_relation_substitution.prime_exceeds_bound_r hW (by omega) (r_le_theta.trans h_scaled_bound_le_threshold)
  let sup_over_finset : ∀ P : Nat.Primes, (product_finite_type → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F :=
    fun P E => if r < (P : ℕ) then build_W_prime_M_F_from_E sc.n ϖ (r - k) k g f P (restrict_fin_range k (r - k) E) else 0
  have hyS : ∀ P ∈ sc.ω.S, sup_over_finset P = fun E => build_W_prime_M_F_from_E sc.n ϖ (r - k) k g f P (restrict_fin_range k (r - k) E) := by
    intro P hP
    funext E
    simp only [sup_over_finset, if_pos (h_aeval_in_p_2 P hP)]
  have h_sup_over_finset_equiv : ∀ P, Eqv (sup_over_finset P) := by
    intro P
    by_cases hP : r < (P : ℕ)
    · have hy : sup_over_finset P = fun E => build_W_prime_M_F_from_E sc.n ϖ (r - k) k g f P (restrict_fin_range k (r - k) E) := by
        funext E
        simp only [sup_over_finset, if_pos hP]
      rw [hy]
      exact truncated_construction.equivalence_of_truncated_construction sc.n ϖ main_conjunction_third_group_holds g hf P hP
    · have hy : sup_over_finset P = fun _ => 0 := by
        funext E
        simp only [sup_over_finset, if_neg hP]
      rw [hy]
      intro γ E _
      exact smul_zero_eq_zero_indexed_family_kernel_3 γ
  have hτ1 : sc.τ ≤ 1 := by
    have he1 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one valuation_subring_integral]
      have := sc.linear_log_cubic_bound
      have : 1 / sc.T ≤ 1 := by rw [div_le_one valuation_subring_integral]; exact analytic_approx
      linarith
    exact sc.tau_le_bound_2.trans (pow_le_one₀ (div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le) he1)
  have g_nonzero_tau := sc.tau_positive_2
  have h_q_le_q_prime_2 : (q' : ℝ) ≤ Q' := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ analytic_approx)) h_general_step
  have y_t_le_tau_q : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' := h_ineq_bound_3.trans (mul_le_mul_of_nonneg_left h_q_le_q_prime_2 g_nonzero_tau.le)
  have bound_inequality_3 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q₀ := by
    have pair_second_component : (Q' : ℝ) ≤ Q' * sc.T := le_mul_of_one_le_right (by positivity) analytic_approx
    have h_tau_2 : sc.τ * Q' ≤ Q' := mul_le_of_le_one_left (by positivity) hτ1
    linarith
  have reindexed_eq_t : 0 < sc.τ / sc.T := div_pos g_nonzero_tau valuation_subring_integral
  have h_tendsto_5 : sc.τ / sc.T ≤ sc.τ := div_le_self g_nonzero_tau.le analytic_approx
  have log_height_division_bound : ∀ x y : ℝ, x * sc.T ≤ sc.τ * y → x ≤ sc.τ / sc.T * y := fun x y h => by
    rw [div_mul_eq_mul_div, le_div_iff₀ valuation_subring_integral]
    exact h
  have h_e_eq_zero : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := by unfold zmod_equidistribution_main.sieve_decay_power; positivity
  obtain ⟨h_approx_bounds, h_lift_sequence⟩ := sieve_equidistribution.approximation_bounds.main_construction_bounds_approximation_bounds_3 (Φ := Unit) (r := r) hT q₀ (10 * r) hc'
    (measurable_weight_properties.normalized_construction_satisfies_property k g hf) (measurable_weight_properties.le_one_measurable_weight_properties h1 hk g f) J' hnm bound_inequality_3
    (fun _ => h_log_q0_bound)
  have valuation_subring_exists : approximation_condition_sieve_approximation sc (sc.τ / sc.T) (approximation_data_field_sieve_construction.smul (10 * r : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
      (build_cone_element_from_a (w := w) sc.n (truncation_cone_approximation.index_shift_operator r k (truncation_cone_approximation.shifted_threshold_coefficient r (r - k) k (weighted_sum_over_partition g f)))) (20 * zmod_equidistribution_main.sieve_decay_power sc 6) :=
    approximation_relation_substitution.relation_monotone_error (approximation_relation_substitution.relation_substitution_all h_approx_bounds fun P E hE =>
      measurable_weight_properties.scaled_sum_equals_counting_function h1 hk g hf P hE) (by linarith)
  have sY := main_implication w sc g hRS (mG cS (by omega)) hT (h_lambda_in_adjoin cS (by omega)) Θ r (r - k) k h1 main_conjunction_third_group_holds hrn r_le_theta lam_ge_hundred
    (mΘ cS (by omega)) h_sep hβ hη ϖ i₀ hK hϖ f hf ht R hR1 valuation_compat Q Q' hQQ' h_log_eq y_t_le_tau_q J₁ multiplicative_map_structure
  have relation_substitution := approximation_relation_substitution.relation_substitution_on_set sY hyS
  have transformed_z := h_approximation_9 w sc g h_poly_identity (mG cH (by omega)) hT (h_lambda_in_adjoin cH (by omega)) Θ r r 0 h1 (by omega) hrn r_le_theta lam_ge_hundred
    (mΘ cH (by omega)) h_sep hβ hη ϖ i₀ hK hϖ f hf ht R hR1 valuation_compat q q' h_q_3 h_log_inverse_eq h_ineq_bound_3 J
  obtain ⟨h_bound_127, h_elim_le_n, h_bounds_five_six⟩ := approximation_relation_substitution.bounds_five_six hT
  have h_valuation_base_change_2 := matrix_word_data.predicate_monotone_upper_predicate_height_bounds h_lift_sequence (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num : 4 ≤ 5))
    (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num : 30 ≤ 31)) h_bounds_five_six
  have root_threshold := (sieving_bound_with_log_constraints hT hf h_r_le_r_pow4 J₁ multiplicative_map_structure (by linarith [hQQ']) h_log_eq y_t_le_tau_q g_pow_le_omega h_open_condition h_varpi_le_sc hR1 valuation_compat).1
  have count_bound_formula := (main_smoothness_and_radius_result hT (m := r) (k := 0) (by rw [Nat.cast_zero, add_zero]; exact h_r_le_r_pow4)
    (measurable_weight_properties.satisfies_measurable_weight_properties g hf) (measurable_weight_properties.reindexed_value_bounded_by_one g f) J (by linarith [h_q_3]) h_log_inverse_eq
    h_ineq_bound_3 g_pow_le_omega h_open_condition h_varpi_le_sc hR1 valuation_compat).1
  have h_eval_eq_5 : zmod_equidistribution_main.sieve_decay_power sc 6 ≤ Θ ^ (-((A + 5 : ℕ) : ℝ)) := approximation_relation_substitution.sieve_decay_bound h_defect_lower_bound (mΘ _ (by omega))
  obtain ⟨hvu, hu1⟩ := approximation_relation_substitution.power_bound_for_large_theta lam_ge_hundred A
  have cons_le_sum_pairs : 0 ≤ Θ ^ (-((A + 5 : ℕ) : ℝ)) := by positivity
  have hD : sc.ω.weight_exception_sum_bound (1 / 4) fun P => approx_pair_shift_probabilistic_independence_bounds_2 (Θ ^ (-((A + 5 : ℕ) : ℝ)))
      (build_cone_element_from_a (w := w) sc.n (truncation_cone_approximation.index_shift_operator r k (truncation_cone_approximation.shifted_threshold_coefficient r (r - k) k (weighted_sum_over_partition g f))) P) (sup_over_finset P) :=
    prime_weight_structure.weight_exception_sum_bound.mono sc.ω valuation_quadratic_bounds (by linarith) fun P hP h => by
      rw [hyS P hP]
      exact h
  have hUp := valuation_and_integral_element_tools.up (σ := Unit × Fin (r + 1)) (Q := fun _ => q₀) (q := fun _ => Q') hT he h_group_bound z_lower_bound_2 h_param_12 h_aux_11
    reindexed_eq_t h_tendsto_5 map_homogeneous_eq (fun _ => log_height_division_bound _ _ (by linarith)) (fun _ => h_l_ne_zero_2 _ h_step_bound_5) (fun _ => log_height_division_bound _ _ hq₀)
    (fun _ => h_l_ne_zero_2 _ h_last_3) (by linarith) h_bound_127 h_valuation_base_change_2 root_threshold
    (fun P => measurable_weight_properties.is_equivalence_x g hf P) h_sup_over_finset_equiv valuation_subring_exists relation_substitution hD
  have hSub := hSB w sc g h_subalgebra_le (mG tower_height_base (by omega)) hT (h_lambda_in_adjoin tower_height_base (by omega)) Θ r (r - k) k h1 main_conjunction_third_group_holds hrn r_le_theta lam_ge_hundred
    (mΘ tower_height_base (by omega)) h_sep hβ hη ϖ i₀ hK hϖ f hf ht R hR1 valuation_compat Q Q' q q' h_general_step hQq hQQ' h_q_3 h_log_eq h_log_inverse_eq h_ineq_bound_3
    J₁ multiplicative_map_structure J
  have h_module_ext := zmod_sum_cardinality_bounds.transitivity_of_le_with_error hT hnm h_general_step h_log_q0_bound J' (10 * r) hUp hSub
  have hsq : √((Fintype.card (Unit × Fin (r + 1)) : ℝ)) ≤ Z := by
    rw [hσ]
    have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hle : (r : ℝ) + 1 ≤ ((r : ℝ) + 1) ^ 2 := by
      have height_zero_one_bound_2 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith
      calc (r : ℝ) + 1 = ((r : ℝ) + 1) * 1 := (mul_one _).symm
        _ ≤ ((r : ℝ) + 1) * ((r : ℝ) + 1) := mul_le_mul_of_nonneg_left height_zero_one_bound_2 (by linarith)
        _ = ((r : ℝ) + 1) ^ 2 := (sq _).symm
    have hs : √((r : ℝ) + 1) ≤ (r : ℝ) + 1 := (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by linarith))
    linarith
  have hchain := approximation_relation_substitution.bound_product_approximation_relation_substitution hT h_radial_scaling_diff h_lin_indep_3 (Real.sqrt_nonneg _) hsq
  have h_height_bound_22 := matrix_word_data.le_monotone_in_delta h_module_ext (show _ ≤ 2 * Θ ^ (-((A + 5 : ℕ) : ℝ)) + 300 * zmod_equidistribution_main.sieve_decay_power sc 6 by linarith)
  have h_clearable_product := valuation_and_integral_element_tools.submodule_fst_comap (σ := Unit × Fin (r + 1)) (Q := fun _ => q₀) (q := fun _ => q') hT he h_group_bound z_lower_bound_2 h_param_12
    h_aux_11 reindexed_eq_t h_tendsto_5 map_homogeneous_eq (fun _ => log_height_division_bound _ _ (by linarith)) (fun _ => h_l_ne_zero_2 _ general_step)
    (fun _ => log_height_division_bound _ _ ((mul_le_mul_of_nonneg_right h_q_le_q_prime_2 valuation_subring_integral.le).trans hq₀)) (fun _ => h_l_ne_zero_2 _ h_last_3) h_height_bound_22 h_bound_127 h_valuation_base_change_2 count_bound_formula
    (fun P => measurable_weight_properties.is_equivalence_x g hf P) (fun P => cone_construction_equidistribution.eqv_of_cone_construction_equidistribution_3 sc.n ϖ r 0 g hf P) valuation_subring_exists transformed_z
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω h_clearable_product (by linarith) fun P _ hP => ?_
  intro E E' hE
  exact (hP E E' hE).trans (by linarith)

end spectral_character_approximation.normalization_structure.order_main_existence
