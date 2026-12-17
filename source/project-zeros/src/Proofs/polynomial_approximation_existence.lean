module
public import Proofs.weighted_sum_construction_3
public import Proofs.complexity_bound_proof
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.asymptotic_existence_bound
public import Proofs.step_function_interval_partition
public import Proofs.sieve_radius_smoothness_bounds
public import Proofs.scale_reduction_transfer
public import Proofs.cone_construction_equidistribution
public import Proofs.geometric_grid_existence
public import Proofs.three_branch_norm_identity
public import Proofs.random_variable_preservation
public import Proofs.spectral_weight_bounds
public import Proofs.smooth_numbers_log_bound
public import Proofs.additive_sieve_properties
public import Proofs.good_exponent_existence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.galois_compositum_lift
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.normalization_structure

set_option maxHeartbeats 800000 in
theorem existence_of_c0_for_polynomial_approximation (hTS : pairing_pattern_structure.main_complexity_bound_statement) (h_diff_implies_strict : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ,
    ∃ C c : ℕ, 1 ≤ C ∧ ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c₀ sc g →
    integral_section_main c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → zmod_equidistribution_main.sieve_condition sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.pairing_map i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
      sc.ω.weight_exception_sum_bound (Θ ^ (-(A : ℝ))) fun P =>
        ∀ E : product_finite_type → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable E →
          dist (build_W_prime_M_F_from_E (w := w) sc.n ϖ r 0 g f P E) (build_cone_element_from_a (w := w) sc.n (truncation_cone_approximation.taylor_coefficient_matrix r (weighted_sum_over_partition g f)) P E) ≤
            Θ ^ (-(A : ℝ)) := by
  obtain ⟨conditional_weight_function, h_degree_bound_13⟩ := main_asympotic_existence hTS h_diff_implies_strict
  obtain ⟨cS, h_intro_59⟩ := main_existence_theorem_sieve_approximation
  refine ⟨conditional_weight_function + cS, fun ce hce A => ?_⟩
  obtain ⟨computable_function_closure_3, h_comm_result, h_pairwise_indep⟩ := h_degree_bound_13 ce (by omega) (2 * A + 10)
  obtain ⟨cF, hF⟩ := spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.main_existence_theorem_geometric_grid_existence h_diff_implies_strict ce
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = h_comm_result + cS + cF + (10000 + 20 * ce) + 2000000 + 1000 * (cF + 31) +
      729 * (2 * A + 10) := ⟨_, rfl⟩
  refine ⟨computable_function_closure_3 + 1, c, by omega, ?_⟩
  intro w sc g parameter_constraints_main h_extra_27 h_beta_in_g h_omega_tends_zero h_pow_le_17 he Θ r hr1 hrn r_le_theta hΘ h_scaled_bound_le_threshold h_sep h_valuation_bound_14 hη ϖ i₀ hi₀ h_archimedean_val hϖ f bilinear_form_neg_left hf
  rcases sc.ω.S.eq_empty_or_nonempty with hS | ⟨P₀, hP₀⟩
  · refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.zero_of_all sc.ω (Q := fun _ => False) fun P hP => ?_)
      (Real.rpow_nonneg (by linarith) _) fun _ _ h => h.elim
    rw [hS] at hP
    exact absurd hP (Finset.notMem_empty P)
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_cast_nonneg_4 : 0 < Θ := by linarith
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := analytic_approx.trans sc.t_upper_bound
  have h_scale_lower : (100 : ℝ) ≤ sc.G := sc.sc_T_lower_bound.trans sc.t_upper_bound
  obtain ⟨-, exp_nilpotent_intertiner, h_bound_122, term_rcuemq, -, -, -, -⟩ := id h_extra_27
  have beta_ne_zero : 0 < g.β := g.beta_pos_x
  have h_norm_sq : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ analytic_approx (by omega)).trans h_bound_122
  have h_indep_family_2 : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right sc.sc_T_lower_bound valuation_subring_integral.le
  have h_beta_lower : 100 ≤ g.β := by linarith [sc.sc_T_lower_bound]
  have h_beta_times_t : 100 ≤ g.β * sc.T := h_beta_lower.trans (le_mul_of_one_le_right beta_ne_zero.le analytic_approx)
  have pow_le_pow_scaled : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left valuation_subring_integral.le (by linarith)
  have h_product_ge_one : (1 : ℝ) ≤ g.β * sc.T := by linarith
  have h_beta_times_t_ge_ten : 10 * (g.β * sc.T) ≤ (g.β * sc.T) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h_pow_le_3 : (g.β * sc.T) ^ 2 ≤ sc.lo := (pow_le_pow_right₀ h_product_ge_one (by omega)).trans term_rcuemq
  have h_decay_bound_10 : g.β * sc.T ≤ sc.G :=
    (le_self_pow₀ h_product_ge_one (by omega : c ≠ 0)).trans h_beta_in_g
  have theta_le_sc : Θ ≤ sc.T := (le_self_pow₀ h_defect_lower_bound (by omega)).trans h_scaled_bound_le_threshold
  have h_dim_extension : i₀ ≤ g.K := by omega
  have h_poly_ineq_6 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.h_eta_pos_4.le)
  have h_log_bound_96 : Real.exp (i₀ * g.η) ≤ sc.T :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h_dim_extension) g.h_eta_pos_4.le)) exp_nilpotent_intertiner
  have h_final_2 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right beta_ne_zero.le h_poly_ineq_6
  have h_exp_bound_24 : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h_log_bound_96 beta_ne_zero.le
  have h_open_condition : sc.T ≤ (ϖ : ℝ) := by rw [hϖ]; linarith
  have h_varpi_le_sc : (ϖ : ℝ) ≤ sc.G := by rw [hϖ]; linarith
  have v_positive : (0 : ℝ) < ϖ := by linarith
  have h_varpi_ne_zero : 0 < ϖ := by exact_mod_cast v_positive
  have p_lt_p : ∀ P ∈ sc.ω.S, 7 ≤ (P : ℕ) ∧ r < (P : ℕ) ∧ 4 * (ϖ : ℝ) < ((P : ℕ) : ℝ) ∧
      ((P : ℕ) : ℝ) ≤ sc.Y := by
    intro P hP
    have hw := sc.scaled_component_has P hP
    have h4 : 4 * (ϖ : ℝ) < sc.lo := by rw [hϖ]; linarith
    have lead_neq_r : (r : ℝ) < sc.lo := by linarith
    have h7 : (7 : ℝ) ≤ sc.lo := by linarith
    refine ⟨by exact_mod_cast h7.trans hw.1, by exact_mod_cast lead_neq_r.trans_le hw.1, by linarith [hw.1], hw.2⟩
  have h_pow_lt_one : (7 : ℝ) ≤ sc.Y := by
    have h := p_lt_p P₀ hP₀
    have : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast h.1
    linarith [h.2.2.2]
  have h_r_bound_le_qy : (1 : ℝ) ≤ sc.Y := by linarith
  have h_strict_witness : (1 : ℝ) ≤ sc.Y ^ sc.n := one_le_pow₀ h_r_bound_le_qy
  have h_extra_bound_2 : 0 ≤ Real.log sc.Y := Real.log_nonneg h_r_bound_le_qy
  have h_param_bound_5 : 0 ≤ sc.n * Real.log sc.Y := mul_nonneg (Nat.cast_nonneg _) h_extra_bound_2
  have log_nonneg_10 : 0 ≤ Real.log (g.β * sc.T) := Real.log_nonneg h_product_ge_one
  have h_pos_10 : sc.Y ^ sc.n ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos h_strict_witness)
  have h_product_pos : g.β * sc.T ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos h_product_ge_one)
  have linear_le_tower : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have bounded_integral_power_and_root : ∀ k m : ℕ, 0 < m → k * m ≤ c → Θ ^ k ≤ sc.T ^ (1 / (m : ℝ)) := fun k m hm final_assembly_result =>
    weight_property_preservation.power_bound_from_exponent h_defect_lower_bound h_scaled_bound_le_threshold (by exact_mod_cast hm) (by exact_mod_cast final_assembly_result)
  have mf_height_exponent_bound : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h := bounded_integral_power_and_root 2 1000 (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have h_theta_sq_bound : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hΘ h_cast_nonneg_4.le
  have hcF : cF ≤ c := by omega
  have log_y_pow_le_theta : Real.log (sc.Y ^ sc.n) ≤ Θ := by rw [Real.log_pow]; exact h_sep
  have h_aeval_zero_4 : Θ ^ (cF + 31) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h := bounded_integral_power_and_root (cF + 31) 1000 (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  obtain ⟨q, q', zero_character_bounded_denominator, q_ne_zero_6, h_q_3, frobenius_power_eq, h_log_bound_143, h_l_eq_q, h_ineq_bound_3⟩ := weight_property_preservation.exists_intermediate_moduli (r := r) (c := cF) h_strict_witness
    log_y_pow_le_theta h_beta_times_t h_valuation_bound_14 analytic_approx pow_le_pow_scaled r_le_theta hΘ h_aeval_zero_4 beta_ne_zero rfl parameter_constraints_main.1.2
  haveI : NeZero q := ⟨zero_character_bounded_denominator.ne'⟩
  haveI : NeZero q' := ⟨q_ne_zero_6.ne'⟩
  have h_log_q_le_t : Real.log q ≤ sc.T := by
    have log_nonneg_11 : 0 ≤ Real.log q' := Real.log_nonneg (Nat.one_le_cast.2 q_ne_zero_6)
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
        _ = sc.T := Real.rpow_one _
    linarith
  set R : ℕ := ⌈(ϖ : ℝ) * sc.G ^ 2⌉₊ with h_has_fderiv_2
  have decomposition_x : (ϖ : ℝ) * sc.G ^ 2 ≤ R := Nat.le_ceil _
  have h_radius_bound_2 : (R : ℝ) ≤ sc.G ^ 4 := by
    have h1 : (R : ℝ) < (ϖ : ℝ) * sc.G ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (ϖ : ℝ) * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 := mul_le_mul_of_nonneg_right h_varpi_le_sc (sq_nonneg _)
    have h3 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ wronskian_valuation_bounds_2
    have h4 : 100 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul_of_nonneg_right h_scale_lower (by linarith)
    have e1 : sc.G * sc.G ^ 2 = sc.G ^ 3 := by ring
    have e2 : sc.G * sc.G ^ 3 = sc.G ^ 4 := by ring
    linarith
  obtain ⟨J⟩ := hF w sc g (integral_section_main.property_downward_in_c h_extra_27 analytic_approx hcF) ((pow_le_pow_right₀ h_product_ge_one hcF).trans h_beta_in_g) he parameter_constraints_main.1.2
    (weighted_indicator_sum_sieve_approximation_2 g f) q (spectral_character_approximation.three_branch_norm_bounds.step_function_bounded_three_branch_norm_bounds g f bilinear_form_neg_left) (weight_property_preservation.reindexing_preserves_property g f)
    (weight_property_preservation.reindexed_value_bounded_by_one g f) frobenius_power_eq h_log_q_le_t
  have imag_lower_bound : cS ≤ c := by omega
  have h_approx_cond_14 := h_intro_59 w sc g (main_hypothesis_bundle_main_sieve_estimate.mono (by omega) parameter_constraints_main) ((pow_le_pow_right₀ h_product_ge_one imag_lower_bound).trans h_beta_in_g) h_omega_tends_zero
    ((pow_le_pow_right₀ wronskian_valuation_bounds_2 imag_lower_bound).trans h_pow_le_17) Θ r r 0 hr1 (by simp) hrn r_le_theta hΘ ((pow_le_pow_right₀ h_defect_lower_bound imag_lower_bound).trans h_scaled_bound_le_threshold)
    h_sep h_valuation_bound_14 hη ϖ i₀ h_archimedean_val hϖ f bilinear_form_neg_left hf R decomposition_x h_radius_bound_2 q q' h_q_3 h_log_bound_143 h_ineq_bound_3 J
  have g_pow_le_omega : sc.G ^ 100 ≤ sc.ω.Λ := (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by omega)).trans h_pow_le_17
  have main_conjunction_third_group_holds : (r : ℝ) + ((0 : ℕ) : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by push_cast; linarith
  have h_one_le_gr : (3 : ℝ) ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 10 ≤ (q : ℝ) :=
    le_trans (le_of_eq (by ring)) h_q_3
  have log_height_rational_bound := (main_smoothness_and_radius_result (w := w) h_omega_tends_zero main_conjunction_third_group_holds (spectral_character_approximation.three_branch_norm_bounds.step_function_bounded_three_branch_norm_bounds g f bilinear_form_neg_left)
    (weight_property_preservation.reindexed_value_bounded_by_one g f) J h_one_le_gr h_log_bound_143 h_ineq_bound_3 g_pow_le_omega h_open_condition h_varpi_le_sc decomposition_x h_radius_bound_2).1
  have h_sum_nonneg_3 : 10 * zmod_equidistribution_main.sieve_decay_power sc 5 ≤ sc.T ^ (-(1 / 400 : ℝ)) := by
    unfold zmod_equidistribution_main.sieve_decay_power
    exact weight_property_preservation.large_T_power_bound h_omega_tends_zero.1
  have hZT : (100 * Θ) ^ 1000000 ≤ sc.T := by
    calc (100 * Θ) ^ 1000000 ≤ (Θ ^ 2) ^ 1000000 := pow_le_pow_left₀ (by positivity) h_theta_sq_bound _
      _ = Θ ^ 2000000 := by rw [← pow_mul]
      _ ≤ Θ ^ c := pow_le_pow_right₀ h_defect_lower_bound (by omega)
      _ ≤ sc.T := h_scaled_bound_le_threshold
  have hτ' : 0 < sc.τ / sc.T := div_pos sc.tau_positive_2 valuation_subring_integral
  have h_tendsto_5 : sc.τ / sc.T ≤ sc.τ := div_le_self sc.tau_positive_2.le analytic_approx
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ 100 * Θ := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have q_bracket_ne_zero : 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * q' := by
    rw [div_mul_eq_mul_div, le_div_iff₀ valuation_subring_integral]
    linarith
  have five_times_bound : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ := (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by omega)).trans h_pow_le_17
  have M2 := valuation_and_integral_element_tools.sieve_prime_extension_bound h_omega_tends_zero he five_times_bound (by linarith : (100 : ℝ) ≤ 100 * Θ) hZT (by linarith) hτ' h_tendsto_5 hcard
    (q := fun _ : Unit × Fin (r + 1) => q') (fun _ => q_bracket_ne_zero) (fun _ => by linarith) h_sum_nonneg_3 log_height_rational_bound
    (fun P => cone_construction_equidistribution.eqv_of_cone_construction_equidistribution_3 sc.n ϖ r 0 g bilinear_form_neg_left P) h_approx_cond_14
  have next_witness : h_comm_result ≤ c := by omega
  have h_ceil_bound_20 : ⌈(computable_function_closure_3 : ℝ) * Real.log Θ / g.η⌉₊ ≤ i₀ := by
    refine le_trans (Nat.ceil_mono ?_) hi₀
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg h_defect_lower_bound)) g.h_eta_pos_4.le
    push_cast
    linarith
  have gram_determinant_properties := prime_weight_structure.weight_condition_finset_sum sc.ω (Finset.range (r + 1)) (fun _ => Θ ^ (-((2 * A + 10 : ℕ) : ℝ)))
    (fun k P => approx_pair_shift_probabilistic_independence_bounds_2 (Θ ^ (-((2 * A + 10 : ℕ) : ℝ)))
      (build_cone_element_from_a (w := w) sc.n (truncation_cone_approximation.index_shift_operator r k (truncation_cone_approximation.shifted_threshold_coefficient r (r - k) k (weighted_sum_over_partition g f))) P) (build_W_prime_M_F_from_E sc.n ϖ r 0 g f P))
    (fun k hk => h_pairwise_indep w sc g (main_hypothesis_bundle_main_sieve_estimate.mono (by omega) parameter_constraints_main) (integral_section_main.property_downward_in_c h_extra_27 analytic_approx next_witness)
      ((pow_le_pow_right₀ h_product_ge_one next_witness).trans h_beta_in_g) h_omega_tends_zero ((pow_le_pow_right₀ wronskian_valuation_bounds_2 next_witness).trans h_pow_le_17) he Θ r k hr1
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hrn r_le_theta hΘ ((pow_le_pow_right₀ h_defect_lower_bound next_witness).trans h_scaled_bound_le_threshold) h_sep h_valuation_bound_14 hη
      ϖ i₀ h_ceil_bound_20 h_archimedean_val hϖ f bilinear_form_neg_left hf)
  set a : ℝ := Θ ^ A with a_norm_sq
  have ha : 1 ≤ a := one_le_pow₀ h_defect_lower_bound
  have pow_ineq : Θ ^ (2 * A + 10) = a ^ 2 * Θ ^ 10 := by rw [a_norm_sq]; ring
  have hA' : Θ ^ (-((2 * A + 10 : ℕ) : ℝ)) = (a ^ 2 * Θ ^ 10)⁻¹ := by
    rw [Real.rpow_neg h_cast_nonneg_4.le, Real.rpow_natCast, pow_ineq]
  have hA : Θ ^ (-(A : ℝ)) = a⁻¹ := by rw [Real.rpow_neg h_cast_nonneg_4.le, Real.rpow_natCast]
  have cons_le_sum_pairs : 0 ≤ (a ^ 2 * Θ ^ 10)⁻¹ := by positivity
  have h_sum_bound_3 : ∀ j ≤ 6, zmod_equidistribution_main.sieve_decay_power sc j ≤ (a ^ 2 * Θ ^ 10)⁻¹ := by
    intro j hj
    have h1 := weight_property_preservation.negative_power_monotonicity analytic_approx hj
    have h2 : Θ ^ (2 * A + 10) ≤ sc.T ^ (1 / 729 : ℝ) := by
      have h := bounded_integral_power_and_root (2 * A + 10) 729 (by norm_num) (by omega)
      norm_num at h ⊢
      exact h
    unfold zmod_equidistribution_main.sieve_decay_power
    refine h1.trans ?_
    rw [Real.rpow_neg valuation_subring_integral.le, ← pow_ineq]
    exact inv_anti₀ (by positivity) h2
  have h5 := h_sum_bound_3 5 (by norm_num)
  have reduction_coordinate_height_dichotomy := h_sum_bound_3 6 le_rfl
  have scaled_lambda_le : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := Real.rpow_nonneg valuation_subring_integral.le _
  have h_div_le_self : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := Real.rpow_nonneg valuation_subring_integral.le _
  have h_const_inv_le_one : 62 * (a ^ 2 * Θ ^ 10)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    have h1 : (100 : ℝ) ^ 10 ≤ Θ ^ 10 := pow_le_pow_left₀ (by norm_num) hΘ 10
    have h2 : Θ ^ 10 ≤ a ^ 2 * Θ ^ 10 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ ha)
    norm_num at h1
    linarith
  rw [hA]
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω gram_determinant_properties M2) ?_ fun P hP hQ E hE => ?_
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hA']
    have := weight_property_preservation.linear_bound_in_inverse hΘ ha r_le_theta h_div_le_self reduction_coordinate_height_dichotomy
    push_cast
    linarith
  · obtain ⟨h7, h_aeval_in_p_2, h_point_bound, h_diag⟩ := p_lt_p P hP
    have h_bdd_support := weight_property_preservation.prime_counting_bound_weight_property_preservation w.rational_linear_map_integrality g f bilinear_form_neg_left hf P (by linarith) h_point_bound
    have h_delta_nonneg_3 : 0 ≤ (a ^ 2 * Θ ^ 10)⁻¹ + (20 * zmod_equidistribution_main.sieve_decay_power sc 6 + 4 * (10 * zmod_equidistribution_main.sieve_decay_power sc 5) + zmod_equidistribution_main.sieve_decay_power sc 6) := by
      linarith
    have inverse_bound_sum : (a ^ 2 * Θ ^ 10)⁻¹ + (20 * zmod_equidistribution_main.sieve_decay_power sc 6 + 4 * (10 * zmod_equidistribution_main.sieve_decay_power sc 5) + zmod_equidistribution_main.sieve_decay_power sc 6) ≤
        62 * (a ^ 2 * Θ ^ 10)⁻¹ := by linarith
    have hd := weight_property_preservation.approximation_error_bound_weight_property_preservation (w := w) hr1 sc.n_at_least_one h_varpi_ne_zero g f P h7 h_aeval_in_p_2 h_bdd_support h_delta_nonneg_3 (by linarith)
      (fun k hk => by
        intro E₁ E₂ h
        refine (hQ.1 k (Finset.mem_range.2 (by omega)) E₁ E₂ h).trans ?_
        rw [hA']
        linarith)
      (fun E hE => (hQ.2 E hE).trans (by linarith)) hE
    refine hd.trans ?_
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
    have hL : ((r : ℝ) + 1) * sc.n * Real.log (P : ℕ) ≤ ((r : ℝ) + 1) * Θ := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 h_diag) (Nat.cast_nonneg _)) h_sep
    exact weight_property_preservation.algebraic_inequality_sqrt hΘ ha (Nat.cast_nonneg r) r_le_theta hL h_delta_nonneg_3 inverse_bound_sum

end spectral_character_approximation.normalization_structure.galois_compositum_lift
