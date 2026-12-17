module
public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.composition_existence_bounds
public import Proofs.density_increment
public import Proofs.major_minor_arc_lift
public import Proofs.weight_decomposition
public import Proofs.weighted_sum_inequality_2
public import Proofs.predicate_monotonicity
public import Proofs.admissible_function_sieve
public import Proofs.predicate_height_bounds
public import Proofs.valuation_ordering_property
public import Proofs.free_lattice_independence

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

open Classical

namespace power_bounds_and_monotonicity

theorem monotone_parameter_extension {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {q q₁ : ℕ} [NeZero q]
    [NeZero q₁] {a b : σ → grid_function_type} {θ c : ℝ≥0} {D R o ν e lo U δ δ₁ cost_structure h_cost em : ℝ}
    (S : solution_data_structure_sieve_construction_estimates w sc h η σ q q₁ a b θ c D R o ν e lo U δ δ₁ cost_structure h_cost em) {D' R' o' ν' e' U' δ' delta_prime h_cost_param em' : ℝ}
    (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o') (hν : ν ≤ ν') (he : e ≤ e') (hU : U' ≤ U) (hδ : δ ≤ δ')
    (hδ₁ : δ₁ ≤ delta_prime) (hΛ : h_cost ≤ h_cost_param) (hem : em ≤ em') :
    Nonempty (solution_data_structure_sieve_construction_estimates w sc h η σ q q₁ a b θ c D' R' o' ν' e' lo U' δ' delta_prime cost_structure h_cost_param em') := by
  obtain ⟨ζ, hG, hN⟩ := S.Z_satisfies_relation
  exact ⟨{ y := S.y
           rat := spectral_character_approximation.matrix_word_data.predicate_monotone_upper_predicate_height_bounds S.rat hR hD ho
           ball_bounds := S.ball_bounds.trans hν
           Z_satisfies_relation := ⟨ζ, hG, fun X hX => (hN X hX).trans (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))⟩
           abv := spectral_character_approximation.canonical_submodule_pair.mono_in_U_delta hU hδ S.abv
           upper := fun ζ₁ hζ₁ => spectral_character_approximation.matrix_word_data.le_monotone_in_delta (S.upper ζ₁ hζ₁)
             (mul_le_mul_of_nonneg_right hδ₁ (Real.sqrt_nonneg _))
           mod := spectral_character_approximation.matrix_word_data.monotone_predicate_height_bounds_3 S.mod hΛ hem }⟩

theorem Y_at_least_one_additive_combinatorics_sieve (sc : sieve_parameter_context) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra kernel_nonzero_2
    rw [Finset.not_nonempty_iff_eq_empty] at kernel_nonzero_2
    have h1 := sc.ω.gaussian_sum_one_dim_bound
    rw [kernel_nonzero_2, Finset.sum_empty] at h1
    norm_num at h1
  have h7 := sc.ω.prime_lower_bound_2 P hP
  have h1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ (P : ℕ))
  exact h1.trans (sc.scaled_component_has P hP).2

theorem Theta_power_bound {sc : sieve_parameter_context} {Θ : ℝ} {c : ℕ} (hΘ : 1 ≤ Θ) (hc : 39366 ≤ c) (hT : Θ ^ c ≤ sc.T) :
    zmod_equidistribution_main.sieve_decay_power sc 9 * Θ ^ 2 ≤ 1 := by
  have valuation_subring_integral : 0 < sc.T := by linarith [sc.sc_T_lower_bound]
  have h1 : Θ ^ 2 ≤ sc.T ^ ((1 / 3 : ℝ) ^ 9) := by
    have house_pow_le_pow_house : (Θ ^ 2) ^ (19683 : ℕ) ≤ sc.T := by
      rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ hΘ (by omega)) hT
    have h2 := Real.rpow_le_rpow (by positivity) house_pow_le_pow_house (by positivity : (0 : ℝ) ≤ ((19683 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at h2
    convert h2 using 2; norm_num
  unfold zmod_equidistribution_main.sieve_decay_power
  rw [Real.rpow_neg valuation_subring_integral.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos valuation_subring_integral _)]
  linarith

theorem T_power_inequality (sc : sieve_parameter_context) : 2 * sc.T ^ (-(9 / 10 : ℝ)) ≤ sc.T ^ (-(6 / 10 : ℝ)) := by
  have valuation_subring_integral : 0 < sc.T := by linarith [sc.sc_T_lower_bound]
  have e : sc.T ^ (-(6 / 10 : ℝ)) = sc.T ^ ((3 : ℝ) / 10) * sc.T ^ (-(9 / 10 : ℝ)) := by
    rw [← Real.rpow_add valuation_subring_integral]; norm_num
  have hy0 : 0 ≤ sc.T ^ ((3 : ℝ) / 10) := Real.rpow_nonneg valuation_subring_integral.le _
  have eval_sum_result : (sc.T ^ ((3 : ℝ) / 10)) ^ (10 : ℕ) = sc.T ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast (sc.T ^ ((3 : ℝ) / 10)) 10, ← Real.rpow_mul valuation_subring_integral.le,
      show (3 : ℝ) / 10 * ((10 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h2 : 2 ≤ sc.T ^ ((3 : ℝ) / 10) := by
    rcases lt_or_ge (sc.T ^ ((3 : ℝ) / 10)) 2 with hlt | independent_on_Z
    · have h := pow_lt_pow_left₀ hlt hy0 (by norm_num : (10 : ℕ) ≠ 0)
      rw [eval_sum_result] at h
      have implies_chain_step : (100 : ℝ) ^ 3 ≤ sc.T ^ 3 := pow_le_pow_left₀ (by norm_num) sc.sc_T_lower_bound 3
      norm_num at h implies_chain_step
      linarith
    · exact independent_on_Z
  rw [e]
  have h_sub_ne_zero : 0 ≤ sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg valuation_subring_integral.le _
  nlinarith

theorem power_monotonicity_power_bounds_and_monotonicity {Θ y z : ℝ} {k : ℕ} (hΘ : 1 ≤ Θ) (h : y * k ≤ z) : (Θ ^ y) ^ k ≤ Θ ^ z := by
  rw [← Real.rpow_mul_natCast (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hΘ h

theorem pow_lower_bound_with_offset {Θ a C : ℝ} (hΘ : 100 ≤ Θ) (ha : 0 ≤ a) (hC : a + 1 ≤ C) : Θ ^ a + 20 ≤ Θ ^ C := by
  have h_cast_nonneg_4 : 0 < Θ := by linarith
  have h1 : 1 ≤ Θ ^ a := Real.one_le_rpow (by linarith) ha
  have h2 : Θ ^ (a + 1) ≤ Θ ^ C := Real.rpow_le_rpow_of_exponent_le (by linarith) hC
  rw [Real.rpow_add_one h_cast_nonneg_4.ne'] at h2
  nlinarith

theorem pow_succ_dominates_and_bound {Θ C₅ : ℝ} (hΘ : 100 ≤ Θ) (obtain_cover : 1 ≤ C₅) :
    Θ ≤ Θ ^ (C₅ + 1) ∧ ∀ R : ℝ, R ≤ Θ → R + Θ ^ C₅ ≤ Θ ^ (C₅ + 1) := by
  have h_cast_nonneg_4 : 0 < Θ := by linarith
  have h_defect_lower_bound : 1 ≤ Θ := by linarith
  have h1 : Θ ≤ Θ ^ C₅ := by simpa using Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound obtain_cover
  have e : Θ ^ (C₅ + 1) = Θ ^ C₅ * Θ := Real.rpow_add_one h_cast_nonneg_4.ne' C₅
  refine ⟨?_, fun R hR => ?_⟩
  · rw [e]; nlinarith
  · rw [e]; nlinarith

theorem halved_weight_bound {a : grid_function_type} {η : ℝ} {m : ℕ} (ha : a.valid_encoding_structure_conditional_midpoint_protocol m 0 (log_threshold_exponent η)) (hη : 0 < η) (h_bound_117 : η ≤ 1 / 10000) :
    grid_function_type.wt (subtract_threshold_sieve_construction_estimates a (1 / 2)) η m 0 (log_threshold_exponent η) ≤ 2 * m := by
  have h_w_nonneg_2 : 0 ≤ log_threshold_exponent η := by
    unfold log_threshold_exponent; exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have h1 := weight_exp_upper_bound (subtract_threshold_sieve_construction_estimates a (1 / 2)) (fun j k => tsub_le_self.trans (ha.2.1 j k)) hη.le m h_w_nonneg_2
  have exp_nilpotent_intertiner : Real.exp ((log_threshold_exponent η : ℝ) * η) ≤ 2 := by
    have hc := Int.ceil_lt_add_one (Real.log 1.8 / η)
    have h_kronecker_delta_lt_one : (log_threshold_exponent η : ℝ) * η ≤ Real.log 1.8 + η := by
      have h2 := mul_le_mul_of_nonneg_right hc.le hη.le
      rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h2
      unfold log_threshold_exponent; exact h2
    have nonvanishing_log_representation : η ≤ Real.log (10 / 9) := by
      have h3 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 10 / 9 by norm_num)
      norm_num at h3
      linarith
    calc Real.exp ((log_threshold_exponent η : ℝ) * η) ≤ Real.exp (Real.log 1.8 + Real.log (10 / 9)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = 2 := by rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]; norm_num
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc grid_function_type.wt (subtract_threshold_sieve_construction_estimates a (1 / 2)) η m 0 (log_threshold_exponent η) ≤ m * (Real.exp ((log_threshold_exponent η : ℝ) * η) - 1) := h1
    _ ≤ m * (2 - 1) := mul_le_mul_of_nonneg_left (by linarith) hm0
    _ ≤ 2 * m := by linarith

end power_bounds_and_monotonicity

open power_bounds_and_monotonicity

set_option maxHeartbeats 800000 in
theorem main_composition_existence_main_existence_framework_2 (hH : uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (N' eq e₁ e₁' eq₂ e₃ : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ h_cost em X : ℝ),
    sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → 1 ≤ x → threshold_conditions c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) →
    c * Real.log (h * sc.T) ≤ sc.n / 100 → c * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) / 20 →
    1 ≤ r → (m : ℝ) ≤ sc.n → (r : ℝ) ≤ sc.n → exponential_growth_condition η m g → Nonempty σ₀ →
    k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ Θ →
    Θ ^ (25 * C) ≤ N' → (N' : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    (2 : ℝ) ^ e₁ * sc.T ^ 10 ≤ 2 ^ eq → (2 : ℝ) ^ eq₂ * sc.T ^ 10 ≤ 2 ^ eq →
    (2 : ℝ) ^ e₁' * sc.T ^ 10 ≤ 2 ^ e₁ → (2 : ℝ) ^ e₁' * sc.T ^ 10 ≤ 2 ^ eq₂ →
    (2 : ℝ) ^ e₃ * sc.T ^ 10 ≤ 2 ^ e₁' → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ e₃ →
    eq ≤ eq₂ + sc.n → eq * Real.log 2 ≤ Θ → η ≤ (eq * Real.log 2) ^ (-3 : ℝ) →
    1 ≤ R → R ≤ Θ → 0 ≤ D → N' * (D + sc.T ^ c) ≤ h * sc.T / 2 → 0 ≤ X →
    D ≤ h * (∑ α : σ₀ × Fin (r + 1), grid_function_type.wt (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) η m 0 (log_threshold_exponent η)) * (eq * Real.log 2) +
      h * Fintype.card (σ₀ × Fin (r + 1)) * X →
    0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) / 2 → 0 ≤ e → e ≤ 1 / 4 → e * sc.n * (eq * Real.log 2) ^ 2 ≤ sc.n ^ 2 →
    0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 5 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ δ₁ → 0 ≤ em → 0 ≤ h_cost → h_cost + 20 ≤ sc.T ^ (1 / 100 : ℝ) →
    solution_data_structure_sieve_construction_estimates w sc h η (σ₀ × Fin (r + 1)) (2 ^ eq) (2 ^ e₁) (fun α => piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2)
      (fun α => exponential_decay_weight r η k₀ α.2) (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) h_cost em →
    Nonempty (solution_data_structure_sieve_construction_estimates w sc h η ((σ₀ × Fin N') × Fin (r + 1)) (2 ^ eq₂) (2 ^ e₃)
      (fun α => subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1.1) α.2) (1 / 2)) (fun α => exponential_decay_weight r η k₀ α.2) 0 (1 / 2)
      (h * (∑ α : (σ₀ × Fin N') × Fin (r + 1), grid_function_type.wt (subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1.1) α.2) (1 / 2)) η m 0
          (log_threshold_exponent η)) * (eq₂ * Real.log 2) +
        C * h * Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) * (X + sc.n ^ 2))
      (Θ ^ C * N') (Real.sqrt N' * (o + 2 * sc.T ^ (-(9 / 10 : ℝ))))
      (C * Real.sqrt ((m + 1) * Fintype.card ((σ₀ × Fin N') × Fin (r + 1))))
      (C * (e + zmod_equidistribution_main.sieve_decay_power sc 9)) (3 * sc.n * Real.log sc.Y) (U - eq * Real.log 2 - c * Real.log sc.T)
      (C * (δ + zmod_equidistribution_main.sieve_decay_power sc 9)) (C * (δ₁ + em + zmod_equidistribution_main.sieve_decay_power sc 9)) (sc.T ^ (1 / 1000 : ℝ))
      (C * N' * (h_cost + Θ ^ C)) (C * N' * em)) := by
  obtain ⟨h_sieve_param, C₅, obtain_cover, h₅⟩ := main_composition_existence_with_adjusted_bounds hH
  obtain ⟨h_bij_pairing, C₆, h_coord_height_2, h₆⟩ := main_density_increment_existence hH
  refine ⟨max h_sieve_param h_bij_pairing, fun ce hce => ?_⟩
  obtain ⟨h_witness_20, ceiling_bound⟩ := h₅ ce (le_of_max_le_left hce)
  obtain ⟨c₆, k_upper_bound_2⟩ := h₆ ce (le_of_max_le_right hce)
  refine ⟨(C₅ + 1) * C₆ + 4 * C₆ + C₅ + 6, by nlinarith [mul_nonneg (show (0 : ℝ) ≤ C₅ + 1 by linarith) (show (0 : ℝ) ≤ C₆ by linarith)], fun C hC => ?_⟩
  refine ⟨h_witness_20 + c₆ + (⌈C₅⌉₊ + 1) * c₆ + 39367, fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g N' eq e₁ e₁' eq₂ e₃ k₀ D R o ν e U δ δ₁ h_cost em X hS hx hSt log_le_log_height h_log_abs_norm hr1
    hmn hrn not_indep_x kernel_nonzero_2 hk₀ exp_nilpotent_intertiner h_natural_bound h_natural_bound_2 integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one hq3 hq4 six_fifths_q_le_pow5 h_six_q_pow_pos heq h_log_bound_32 hη hR1 h_poly_eval_zero_2 hD0 h_nonneg_product_15 hX h_obtain_mid h_o_nonneg ho he0 he
    lift_zeros_mod_nilpotent h_delta_nonneg_3 extension_defect threshold_bound_indexing_construction delta_sum_nonneg h_pow_ne_zero_2 h_norm_nonzero hΛ hUp
  haveI := kernel_nonzero_2
  have hΘ : (100 : ℝ) ≤ Θ := hSt.ge
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith only [hΘ]
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith only [hΘ]
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith only [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith only [analytic_approx]
  have h_scaled_bound_le_threshold : Θ ^ c ≤ sc.T := hSt.pow_le
  have norm_le_one_2 : (1 : ℝ) ≤ h := (one_le_pow₀ analytic_approx).trans hS.t_pow_le_h
  have h_mem_t : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
  have hY : (1 : ℝ) ≤ sc.Y := Y_at_least_one_additive_combinatorics_sieve sc
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.n_at_least_one
  have h_eta_pos : 0 < η := hSt.coeff_at_shifted_index
  have h_bound_117 : η ≤ 1 / 10000 := hSt.eta_le_s_neg_three
  have h_applied_6 : h_witness_20 ≤ c := by omega
  have h_c6_eq : c₆ ≤ c := by omega
  have pow_le_pow_2 : sc.T ^ h_witness_20 ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx h_applied_6
  have h_log_nonneg_30 : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have log_ht_nonneg : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg h_mem_t
  have intro_hypothesis_4 : (C₅ + 1) * C₆ + 4 * C₆ + C₅ + 6 ≤ C := hC
  have product_nonneg_3 : 0 ≤ (C₅ + 1) * C₆ := mul_nonneg (by linarith only [obtain_cover]) (by linarith only [h_coord_height_2])
  have hN1 : (1 : ℝ) ≤ N' := le_trans (Real.one_le_rpow h_defect_lower_bound (by linarith only [intro_hypothesis_4, product_nonneg_3, h_coord_height_2, obtain_cover])) h_natural_bound
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N' := by linarith only [hN1]
  have sc_pow_nonneg : 0 ≤ sc.T ^ c := pow_nonneg valuation_subring_integral.le c
  have h_degree_bound : D ≤ h * sc.T := by
    have h1 : (N' : ℝ) * D ≤ N' * (D + sc.T ^ c) := mul_le_mul_of_nonneg_left (by linarith only [sc_pow_nonneg]) valuation_bound_submodule_2
    linarith only [le_mul_of_one_le_left hD0 hN1, h1, h_nonneg_product_15, h_mem_t]
  have encoding_valid : ∀ α : σ₀ × Fin (r + 1), (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2).valid_encoding_structure_conditional_midpoint_protocol m 0 (log_threshold_exponent η) := fun α =>
    support_finite_window_r hr1 (fun k => not_indep_x.1 α.1 k) (fun k hk => support_bounded_by_log2_over_eta h_eta_pos not_indep_x α.1 k hk) α.2
  have encoding_cond_2 : ∀ α : σ₀ × Fin (r + 1), (exponential_decay_weight r η k₀ α.2).valid_encoding_structure_conditional_midpoint_protocol r k₀ ⌈Real.log 2 / η⌉ := fun α =>
    log_threshold_bound h_eta_pos hr1 hk₀ α.2
  have t_plus_s1_ne : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
  have h31 : (2 : ℝ) ^ e₃ ≤ 2 ^ e₁' := le_trans (le_mul_of_one_le_right (by positivity) t_plus_s1_ne) six_fifths_q_le_pow5
  have pow_two_bound : (2 : ℝ) ^ e₁' ≤ 2 ^ eq₂ := le_trans (le_mul_of_one_le_right (by positivity) t_plus_s1_ne) hq4
  have log_height_nonneg : (0 : ℝ) ≤ sc.Y := by linarith only [hY]
  have h_continuous_ext : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c₆ ≤ (2 : ℝ) ^ e₃ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_t h_c6_eq) (pow_nonneg log_height_nonneg _)) h_six_q_pow_pos
  have h_pow_lower_bound_5 : sc.Y ^ sc.n * (h * sc.T) ^ h_witness_20 ≤ (2 : ℝ) ^ e₃ :=
    le_trans (mul_le_mul (pow_le_pow_right₀ hY (by omega)) (pow_le_pow_right₀ h_mem_t h_applied_6) (pow_nonneg (by linarith only [h_mem_t]) _)
      (pow_nonneg log_height_nonneg _)) h_six_q_pow_pos
  have exp_neg9_bound : zmod_equidistribution_main.sieve_decay_power sc 9 * Θ ^ 2 ≤ 1 := Theta_power_bound h_defect_lower_bound (by omega) h_scaled_bound_le_threshold
  have h_tail_nonneg : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := Real.rpow_nonneg valuation_subring_integral.le _
  have mf_height_exponent_bound : (4 : ℝ) ≤ Θ ^ 2 := by nlinarith only [hΘ]
  have h_tail_bound_3 : zmod_equidistribution_main.sieve_decay_power sc 9 ≤ 1 / 4 := by nlinarith only [exp_neg9_bound, mf_height_exponent_bound, h_tail_nonneg]
  have h_t_sq_ge_9 := T_power_inequality sc
  have h_zpow_nonneg_2 : 0 ≤ sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg valuation_subring_integral.le _
  have h_t_squared : 0 ≤ sc.T ^ (-(6 / 10 : ℝ)) := Real.rpow_nonneg valuation_subring_integral.le _
  have h_rpow_nonneg_8 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg valuation_subring_integral.le _
  have scaled_log_bound : (h_witness_20 : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h_applied_6) h_log_nonneg_30
  have log_nonneg_16 : 0 ≤ (h_witness_20 : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_log_nonneg_30
  obtain ⟨pow_succ_bound, prop_preserved_equiv⟩ := pow_succ_dominates_and_bound hΘ obtain_cover
  have hcR : (C₅ + 1) * (c₆ : ℝ) ≤ (c : ℝ) := by
    have h1 : (⌈C₅⌉₊ + 1) * c₆ ≤ c := by omega
    have h2 : ((⌈C₅⌉₊ : ℝ) + 1) * c₆ ≤ c := by exact_mod_cast h1
    have h3 : C₅ ≤ (⌈C₅⌉₊ : ℝ) := Nat.le_ceil C₅
    nlinarith only [h2, h3, (Nat.cast_nonneg c₆ : (0 : ℝ) ≤ c₆)]
  have h_pow_le_target : (Θ ^ (C₅ + 1)) ^ c₆ ≤ sc.T :=
    ((power_monotonicity_power_bounds_and_monotonicity h_defect_lower_bound hcR).trans_eq (Real.rpow_natCast Θ c)).trans h_scaled_bound_le_threshold
  have power_le : (Θ ^ (C₅ + 1)) ^ 25 ≤ (N' : ℝ) :=
    (power_monotonicity_power_bounds_and_monotonicity h_defect_lower_bound (show (C₅ + 1) * ((25 : ℕ) : ℝ) ≤ 25 * C by push_cast; linarith only [intro_hypothesis_4, product_nonneg_3, h_coord_height_2, obtain_cover])).trans h_natural_bound
  have pow_bound_3 : (Θ ^ (C₅ + 1)) ^ C₆ + 20 ≤ Θ ^ C := by
    rw [← Real.rpow_mul h_cast_nonneg_4.le]; exact pow_lower_bound_with_offset hΘ product_nonneg_3 (by linarith only [intro_hypothesis_4, h_coord_height_2, obtain_cover])
  have h_threshold_conditions_2 : threshold_conditions h_witness_20 Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) :=
    ⟨hSt.ge, (pow_le_pow_right₀ h_defect_lower_bound h_applied_6).trans hSt.pow_le, hSt.names, hSt.eta, hSt.param_b_n_k_product, hSt.hT, hSt.coeff_at_shifted_index,
      hSt.eta_le_s_neg_three, hSt.h_threshold_8⟩
  have h_threshold_conditions : threshold_conditions c₆ (Θ ^ (C₅ + 1)) sc h η (Fintype.card (σ₀ × Fin (r + 1))) :=
    ⟨by linarith only [hΘ, pow_succ_bound], h_pow_le_target, hSt.names.trans pow_succ_bound, hSt.eta.trans pow_succ_bound, hSt.param_b_n_k_product.trans pow_succ_bound, hSt.hT.trans pow_succ_bound,
      hSt.coeff_at_shifted_index, hSt.eta_le_s_neg_three, hSt.h_threshold_8⟩
  obtain ⟨ring_hom_row_transfer⟩ := ceiling_bound Θ B x w sc h η (σ₀ × Fin (r + 1)) (2 ^ eq) (2 ^ e₁) (2 ^ e₁') (2 ^ eq₂) (2 ^ e₃)
    (fun α => piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (fun α => exponential_decay_weight r η k₀ α.2) m r k₀ D R o ν e U δ δ₁
    (sc.T ^ (1 / 1000 : ℝ)) h_cost em (spectral_character_approximation.main_sieve_estimate.grid_index_bounds.predicate_monotone_in_c_grid_index_bounds hx h_applied_6 hS) h_threshold_conditions_2 hmn hrn encoding_valid encoding_cond_2 hk₀ exp_nilpotent_intertiner
    (by exact_mod_cast integral_valued_implies_bounded_denominator) (by exact_mod_cast norm_inv_two_rat_le_one) (by exact_mod_cast hq3) (by exact_mod_cast hq4)
    (by exact_mod_cast six_fifths_q_le_pow5) (by exact_mod_cast h_pow_lower_bound_5) (by push_cast; rw [Real.log_pow]; exact h_log_bound_32) hR1 h_poly_eval_zero_2
    inferInstance hD0 h_degree_bound rfl h_o_nonneg (by linarith only [ho, h_t_squared]) h_delta_nonneg_3 (by linarith only [extension_defect, h_rpow_nonneg_8]) threshold_bound_indexing_construction delta_sum_nonneg h_pow_ne_zero_2
    h_norm_nonzero he0 (by linarith only [he]) (by linarith only [hΛ]) hUp
  have h_scaled_bound_19 : (N' : ℝ) * (D + sc.T ^ h_witness_20) ≤ h * sc.T / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith only [pow_le_pow_2]) valuation_bound_submodule_2).trans h_nonneg_product_15
  have h_w_c6_norm_bound : (c₆ : ℝ) * Real.log (h * sc.T) ≤ sc.n := by
    have h1 : (c₆ : ℝ) * Real.log (h * sc.T) ≤ c * Real.log (h * sc.T) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h_c6_eq) log_ht_nonneg
    linarith only [h1, log_le_log_height, hn1]
  have h_sum_nonneg_5 : 0 ≤ D + sc.T ^ h_witness_20 := add_nonneg hD0 (pow_nonneg valuation_subring_integral.le _)
  have h_sum_leq : D + sc.T ^ h_witness_20 ≤ h * sc.T := by
    linarith only [le_mul_of_one_le_left h_sum_nonneg_5 hN1, h_scaled_bound_19, h_mem_t]
  obtain ⟨matrix_valuation_subring⟩ := k_upper_bound_2 (Θ ^ (C₅ + 1)) B x w sc h η sc.n m r σ₀ N' eq eq₂ (2 ^ e₃) k₀
    (fun α => piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (fun α => exponential_decay_weight r η k₀ α.2) (D + sc.T ^ h_witness_20) (R + Θ ^ C₅)
    (o + sc.T ^ (-(9 / 10 : ℝ))) (C₅ * Real.sqrt ((m + 1) * Fintype.card (σ₀ × Fin (r + 1))))
    (e + zmod_equidistribution_main.sieve_decay_power sc 9) (U - h_witness_20 * Real.log sc.T) (δ + zmod_equidistribution_main.sieve_decay_power sc 9) (C₅ * δ₁ + C₅ * em + zmod_equidistribution_main.sieve_decay_power sc 9)
    (sc.T ^ (1 / 1000 : ℝ)) (h_cost + 20) em (spectral_character_approximation.main_sieve_estimate.grid_index_bounds.predicate_monotone_in_c_grid_index_bounds hx h_c6_eq hS) rfl h_threshold_conditions power_le h_natural_bound_2 h_scaled_bound_19 hmn
    h_eta_pos h_bound_117 encoding_valid encoding_cond_2 hk₀ h_w_c6_norm_bound (h_continuous_ext.trans (h31.trans pow_two_bound)) hη (exp_nilpotent_intertiner.trans pow_succ_bound) norm_inv_two_rat_le_one
    (by exact_mod_cast six_fifths_q_le_pow5.trans pow_two_bound) (by exact_mod_cast h_continuous_ext) (h_log_bound_32.trans pow_succ_bound)
    (by linarith only [hR1, Real.rpow_nonneg h_cast_nonneg_4.le C₅]) (prop_preserved_equiv R h_poly_eval_zero_2) kernel_nonzero_2 hrn rfl h_sum_nonneg_5 h_sum_leq
    (by linarith only [he0, h_tail_nonneg]) (by linarith only [he, h_tail_bound_3]) (by linarith only [h_o_nonneg, h_zpow_nonneg_2])
    (by linarith only [ho, h_t_sq_ge_9]) (by linarith only [h_delta_nonneg_3, h_tail_nonneg]) (by linarith only [extension_defect, scaled_log_bound, h_log_abs_norm, h_rpow_nonneg_8])
    (by linarith only [threshold_bound_indexing_construction, log_nonneg_16])
    (add_nonneg (add_nonneg (mul_nonneg (by linarith only [obtain_cover]) delta_sum_nonneg) (mul_nonneg (by linarith only [obtain_cover]) h_pow_ne_zero_2)) h_tail_nonneg)
    h_pow_ne_zero_2 (by linarith only [h_norm_nonzero]) hΛ ring_hom_row_transfer
  have hsq : (1 : ℝ) ≤ Real.sqrt N' := Real.one_le_sqrt.mpr hN1
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have log_two_nonneg_2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have l_pos : 0 ≤ (eq : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) log_two_nonneg_2
  have hL : (eq : ℝ) * Real.log 2 ≤ eq₂ * Real.log 2 + sc.n := by
    have h1 : (eq : ℝ) ≤ eq₂ + sc.n := by exact_mod_cast heq
    have h2 : (sc.n : ℝ) * Real.log 2 ≤ sc.n := mul_le_of_le_one_right (by linarith only [hn1]) h_log_two_nonneg
    nlinarith only [h1, h2, log_two_nonneg_2]
  have h_house_sum_bound : zmod_equidistribution_main.sieve_decay_power sc 9 * sc.n * ((eq : ℝ) * Real.log 2) ^ 2 ≤ (sc.n : ℝ) ^ 2 := by
    have h_log_neg_2 : ((eq : ℝ) * Real.log 2) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ l_pos h_log_bound_32 2
    calc zmod_equidistribution_main.sieve_decay_power sc 9 * sc.n * ((eq : ℝ) * Real.log 2) ^ 2 ≤ zmod_equidistribution_main.sieve_decay_power sc 9 * sc.n * Θ ^ 2 :=
          mul_le_mul_of_nonneg_left h_log_neg_2 (mul_nonneg h_tail_nonneg (by linarith only [hn1]))
      _ = sc.n * (zmod_equidistribution_main.sieve_decay_power sc 9 * Θ ^ 2) := by ring
      _ ≤ sc.n * 1 := mul_le_mul_of_nonneg_left exp_neg9_bound (by linarith only [hn1])
      _ ≤ (sc.n : ℝ) ^ 2 := by nlinarith only [hn1]
  have hX2 : 0 ≤ X + (sc.n : ℝ) ^ 2 := add_nonneg hX (sq_nonneg _)
  refine monotone_parameter_extension matrix_valuation_subring ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine le_trans (spectral_character_approximation.sieve_construction_estimates.weighted_sum_inequality.log_product_le_pow (σ₀ := σ₀) (r := r) (N' := N')
      (fun α => grid_function_type.wt (subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2)) η m 0 (log_threshold_exponent η))
      (fun α => grid_function_type.wt (cap_at_threshold (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2)) η m 0 (log_threshold_exponent η))
      (fun α => grid_function_type.wt (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) η m 0 (log_threshold_exponent η)) (by linarith only [norm_le_one_2]) hN1 hX hL hn1 hmn he0 lift_zeros_mod_nilpotent
      h_tail_nonneg h_house_sum_bound (pow_le_pow_2.trans hS.t_pow_le_h) (by linarith only [h_coord_height_2]) h_obtain_mid (fun α => weight_split_sum _ _ _ _ _ _)
      (fun α => ⟨weight_nonneg_counting_estimate_sieve _ h_eta_pos.le _ _ _, halved_weight_bound (encoding_valid α) h_eta_pos h_bound_117⟩)) ?_
    have h1 : (4 * C₆ + 4) * h * (Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) : ℝ) * (X + (sc.n : ℝ) ^ 2) ≤
        C * h * (Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) : ℝ) * (X + (sc.n : ℝ) ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ hX2
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right (by linarith only [intro_hypothesis_4, product_nonneg_3, obtain_cover, h_coord_height_2]) (by linarith only [norm_le_one_2])
    linarith only [h1]
  · exact mul_le_mul_of_nonneg_right (by linarith only [pow_bound_3]) valuation_bound_submodule_2
  · nlinarith only [mul_le_mul_of_nonneg_right hsq h_zpow_nonneg_2]
  · exact mul_le_mul_of_nonneg_right (by linarith only [intro_hypothesis_4, product_nonneg_3, obtain_cover, h_coord_height_2]) (Real.sqrt_nonneg _)
  · have h1 := mul_le_mul_of_nonneg_right (show C₆ + 1 ≤ C by linarith only [intro_hypothesis_4, product_nonneg_3, obtain_cover, h_coord_height_2]) (add_nonneg he0 h_tail_nonneg)
    linarith only [h1, he0]
  · have h1 : ((h_witness_20 : ℝ) + c₆) * Real.log sc.T ≤ c * Real.log sc.T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : h_witness_20 + c₆ ≤ c)) h_log_nonneg_30
    linarith only [h1]
  · have h1 := mul_le_mul_of_nonneg_right (show C₆ + 1 ≤ C by linarith only [intro_hypothesis_4, product_nonneg_3, obtain_cover, h_coord_height_2]) (add_nonneg h_delta_nonneg_3 h_tail_nonneg)
    linarith only [h1, h_delta_nonneg_3]
  · have h1 := mul_le_mul_of_nonneg_right (show C₅ ≤ C by linarith only [intro_hypothesis_4, product_nonneg_3, h_coord_height_2, obtain_cover]) (add_nonneg delta_sum_nonneg h_pow_ne_zero_2)
    have h2 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ C by linarith only [intro_hypothesis_4, product_nonneg_3, h_coord_height_2, obtain_cover]) h_tail_nonneg
    linarith only [h1, h2]
  · have h1 : h_cost + 20 + (Θ ^ (C₅ + 1)) ^ C₆ ≤ h_cost + Θ ^ C := by linarith only [pow_bound_3]
    have h2 : C₆ * (N' : ℝ) ≤ C * N' := mul_le_mul_of_nonneg_right        (by linarith only [intro_hypothesis_4, product_nonneg_3, obtain_cover, h_coord_height_2]) valuation_bound_submodule_2
    exact mul_le_mul h2 h1 (by linarith only [h_norm_nonzero, Real.rpow_nonneg   (Real.rpow_nonneg h_cast_nonneg_4.le (C₅ + 1)) C₆])
      (mul_nonneg (by linarith only [intro_hypothesis_4, product_nonneg_3, h_coord_height_2, obtain_cover]) valuation_bound_submodule_2)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [intro_hypothesis_4, product_nonneg_3, obtain_cover, h_coord_height_2]) valuation_bound_submodule_2) h_pow_ne_zero_2

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework
