module
public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.sieve_construction_estimate
public import Proofs.product_split_reindex
public import Proofs.weight_decomposition
public import Proofs.inequality_monotone_ext

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

open Classical

private theorem support_index_bound {σ₀ : Type} {η : ℝ} {m : ℕ} {g : σ₀ → ℤ → ℕ} (hη : 0 < η) (hD : exponential_growth_condition η m g)
    (a : σ₀) : ∀ k, g a k ≠ 0 → 0 ≤ k ∧ k < log_threshold_exponent η := by
  intro k hk
  obtain ⟨h1, h2⟩ := hD.2 a k hk
  constructor
  · by_contra hneg
    have from_membership : k ≤ -1 := by omega
    have transfer_prop_a : (k : ℝ) ≤ -1 := by exact_mod_cast from_membership
    have k_at_least_three : (k : ℝ) * η < 0 := by nlinarith
    have tk_plus_one_le := Real.exp_lt_exp.mpr k_at_least_three
    rw [Real.exp_zero] at tk_plus_one_le
    norm_num at h1
    linarith
  · have hl := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp] at hl
    have one_le_pow_eighteen : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
    have h3 : (k : ℝ) + 1 < Real.log 1.8 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    have h4 : Real.log 1.8 / η ≤ (log_threshold_exponent η : ℝ) := by
      unfold log_threshold_exponent
      exact Int.le_ceil _
    have h5 : ((k + 1 : ℤ) : ℝ) < ((log_threshold_exponent η : ℤ) : ℝ) := by
      push_cast
      linarith
    have reduction_coordinate_height_dichotomy : k + 1 < log_threshold_exponent η := by exact_mod_cast h5
    omega

private theorem sum_replication_identity {σ₀ : Type} [Fintype σ₀] {r : ℕ} (f : σ₀ × Fin (r + 1) → ℝ) (N : ℕ) :
    ∑ α : (σ₀ × Fin N) × Fin (r + 1), f (α.1.1, α.2) = (N : ℝ) * ∑ α : σ₀ × Fin (r + 1), f α := by
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.mul_sum]

private theorem condition_monotone_in_c_main_existence_framework_2 {ce c c' : ℕ} {B x : ℝ} {sc : sieve_parameter_context} {h : ℝ} (hx : 1 ≤ x) (hc : c ≤ c')
    (hs : sieve_bootstrap_existence.sieve_certificate_structure ce c' B x sc h) : sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have hG : (1 : ℝ) ≤ sc.G := hT.trans sc.t_upper_bound
  have hh : (1 : ℝ) ≤ h := (one_le_pow₀ hT).trans hs.t_pow_le_h
  have h_mem_t : (1 : ℝ) ≤ h * sc.T := by nlinarith
  refine ⟨(pow_le_pow_right₀ hx hc).trans hs.sc_T_lower_bound, hs.n_le_two_en, hs.h_inv_le_tau, (pow_le_pow_right₀ hT hc).trans hs.t_pow_le_h,
    (pow_le_pow_right₀ h_mem_t hc).trans hs.lower_endpoint_bound, (pow_le_pow_right₀ h_mem_t hc).trans hs.scale_bound, hs.lo_is_nat_floor, ?_, hs.Y_sandwich_bound,
    hs.log_y_bound_4, (pow_le_pow_right₀ h_mem_t hc).trans hs.threshold_bound_5, (pow_le_pow_right₀ hG hc).trans hs.sieve_bound_2, hs.minimal_poly_degree_equals_height, hs.h_bound_le_tau⟩
  have hz : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hT hc)
  intro P hP
  obtain ⟨h1, h2⟩ := hs.thin P hP
  refine ⟨h1, h2.trans ?_⟩
  have : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

private theorem algebraic_inequality_bound_main_existence_framework_2 {P K Wo L h X D theta_shifted_by_characteristic auxiliary_data_weight_decomposition_proximity C C₇ : ℝ} (hP : 1 ≤ P) (hK : 1 ≤ K) (hh : 0 ≤ h)
    (hX : 0 ≤ X) (h_constant : 1 ≤ C₇) (hC : 10 * C₇ + 200 ≤ C) (hD : D ≤ h * Wo * L + h * K * X) (h_continuous_3 : theta_shifted_by_characteristic ≤ h)
    (h_t : auxiliary_data_weight_decomposition_proximity ≤ 2 * h) :
    P * (10 * (D + theta_shifted_by_characteristic)) + auxiliary_data_weight_decomposition_proximity ≤ h * (P * (10 * Wo)) * L + C * h * (P * K) * (X + 1) := by
  have hP0 : 0 ≤ P := by linarith
  have a1 : P * D ≤ P * (h * Wo * L + h * K * X) := mul_le_mul_of_nonneg_left hD hP0
  have a2 : P * theta_shifted_by_characteristic ≤ P * h := mul_le_mul_of_nonneg_left h_continuous_3 hP0
  have a_le_t_minus_invR_times_J_with_Q : 1 ≤ P * K := one_le_mul_of_one_le_of_one_le hP hK
  have hPK : 0 ≤ h * (P * K) := mul_nonneg hh (by linarith)
  have ackermann_bound_by_A : h ≤ h * (P * K) := le_mul_of_one_le_right hh a_le_t_minus_invR_times_J_with_Q
  have iterate_ack_four_le_ack_six : P * h ≤ h * (P * K) := by
    have := mul_le_mul_of_nonneg_left hK (mul_nonneg hP0 hh)
    nlinarith [this]
  have a7 : 0 ≤ (C - 12) * (h * (P * K) * (X + 1)) :=
    mul_nonneg (by linarith) (mul_nonneg hPK (by linarith))
  have iterated_ackermann_bound_galois_descent_iterated_bounds : 0 ≤ 2 * (h * (P * K) * X) := mul_nonneg (by norm_num) (mul_nonneg hPK hX)
  nlinarith [a1, a2, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7, iterated_ackermann_bound_galois_descent_iterated_bounds]

set_option maxHeartbeats 800000 in
theorem main_existence_with_parameters_main_existence_framework_2 (hH : uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (N'' eq₂ e₃ : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ h_cost em X : ℝ),
    sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → 1 ≤ x → threshold_conditions c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) →
    c * Real.log (h * sc.T) ≤ sc.n / 100 →
    0 < β → β ≤ 1 / 500 → 1 ≤ r → r ≤ m → (m : ℝ) ≤ sc.n → exponential_growth_condition η m g →
    (∀ α k, exp_approximation_condition η β k → r ≤ g α k) → Nonempty σ₀ → k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ Θ →
    (2 : ℝ) ^ e₃ * sc.T ^ 10 ≤ 2 ^ eq₂ → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ 2 ^ e₃ → eq₂ * Real.log 2 ≤ Θ →
    1 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * sc.T → 0 ≤ X →
    D ≤ h * (∑ α : σ₀ × Fin (r + 1), grid_function_type.wt (subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2)) η m 0 (log_threshold_exponent η)) *
        (eq₂ * Real.log 2) + h * Fintype.card (σ₀ × Fin (r + 1)) * X →
    (10 * R + Θ ^ C) ^ 2 ≤ N'' → (N'' : ℝ) ≤ sc.T → N'' * (10 * (D + sc.T ^ c)) ≤ h * sc.T ^ 2 / 10 ^ 9 →
    0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ e → e ≤ 1 → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ δ₁ → 0 ≤ em → 0 ≤ h_cost → h_cost ≤ sc.T ^ (1 / 100 : ℝ) →
    solution_data_structure_sieve_construction_estimates w sc h η (σ₀ × Fin (r + 1)) (2 ^ eq₂) (2 ^ e₃) (fun α => subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2))
      (fun α => exponential_decay_weight r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) h_cost em →
    ∃ S : weight_structure_sieve_construction_estimates w sc h η β r (σ₀ × Fin N'') (2 ^ eq₂) (2 ^ e₃) (fun α => capped_linear_profile r (g α.1.1) α.2) k₀
        (h * (∑ α : (σ₀ × Fin N'') × Fin (r + 1), grid_function_type.wt (capped_linear_profile r (g α.1.1) α.2) η r 0
            ⌈Real.log 1.9 / η⌉) * (eq₂ * Real.log 2) +
          C * h * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)) * (X + 1))
        (C * Real.sqrt ((r + 1) * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1))) * Real.log sc.T)
        (10 * Real.sqrt N'' * (o + sc.T ^ (-(9 / 10 : ℝ))))
        (C * Real.sqrt ((r + 1) * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1))))
        (3 * sc.n * Real.log sc.Y) (U - C * r - c * Real.log sc.T) (10 * δ + zmod_equidistribution_main.sieve_decay_power sc 9)
        (C * δ₁ + C * em + zmod_equidistribution_main.sieve_decay_power sc 9) (sc.T ^ (1 / 1000 : ℝ)) (N'' * (10 * h_cost + 300)) (10 * N'' * em),
      ∃ ζ : ∀ α : (σ₀ × Fin N'') × Fin (r + 1), structure_with_cell_distance_bound w sc (2 ^ eq₂) ((capped_linear_profile r (g α.1.1) α.2).iterative_join h η),
        (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) ∧
        corner_distance_structure S.y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)
          ((10 * e + zmod_equidistribution_main.sieve_decay_power sc 9) * Real.sqrt (Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)))) := by
  obtain ⟨h_threshold, C₇, h_constant, h_t_pow_le_ceil⟩ := main_existence_theorem_sieve_construction_estimates_2 hH
  refine ⟨h_threshold, fun ce hce => ?_⟩
  obtain ⟨c7_nonneg, h_eq_x⟩ := h_t_pow_le_ceil ce hce
  refine ⟨10 * C₇ + 200, by linarith, fun C intro_hypothesis_4 => ?_⟩
  refine ⟨max (max (c7_nonneg + 1) 300) (⌈C₇⌉₊ + 2), fun cc hcc => ?_⟩
  have h_succ_le : c7_nonneg + 1 ≤ cc := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hcc
  have cc_ge_300 : 300 ≤ cc := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hcc
  have ceil_add_le_2 : ⌈C₇⌉₊ + 2 ≤ cc := le_trans (le_max_right _ _) hcc
  intro Θ B x w sc h η β m r σ₀ _ _ g N'' eq₂ e₃ k₀ D R o ν e U δ δ₁ h_cost em X
    hS hx hSt derivation_valuation_transfer_from_hypotheses beta_ne_zero one_le_exp_beta hr1 hrm hmn h_intro_ctx h_ball_bound_2 kernel_nonzero_2 hk₀ h_regime_param hq hq₁ heq geometric_fiber_pullbacks h_fiber_pullbacks zero_lt_D_one h_norm_quotient schwarz_form_and_metric_smoothness h_diff_det big_ineq_result h_product_struct h_nonneg_product_15
    approx_zero_diophantine_approximation_main_3 h_lift_algebra e0 e1 δ0 independent_set_extension_defect_element derivation_integrality c7_nonneg_2 bounded_approximation_holds_transfer_approximation approx_holds h_approx_holds hUp
  have le_cc : c7_nonneg ≤ cc := by omega
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_t_pos_2 : (0 : ℝ) < sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hSt.ge
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have pow_le_sc : ∀ k, k ≤ cc → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ h_defect_lower_bound hk).trans hSt.pow_le
  have h_scaled_bound_le_threshold : Θ ≤ sc.T := by simpa using pow_le_sc 1 (by omega)
  have t_pow_le_truncation : ∀ k, k ≤ cc → sc.T ^ k ≤ h := fun k hk => (pow_le_pow_right₀ analytic_approx hk).trans hS.t_pow_le_h
  have norm_le_one_2 : (1 : ℝ) ≤ h := by simpa using t_pow_le_truncation 0 (by omega)
  have h_nonneg_7 : (0 : ℝ) < h := by linarith
  have one_le_ht : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
  have h_cc_nonzero := hSt.coeff_at_shifted_index
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have h_sum_bound_3 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_nonneg h_t_pos_2.le _
  set K : ℝ := (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) with hK
  have hK1 : (1 : ℝ) ≤ K := by
    have : 0 < Fintype.card (σ₀ × Fin (r + 1)) := Fintype.card_pos
    rw [hK]
    exact_mod_cast this
  have hcard : ((Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)) : ℕ) : ℝ) = N'' * K := by
    rw [hK]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  set a : ℝ := ((r : ℝ) + 1) * K with ha
  have imaginary_part_inequality : (1 : ℝ) ≤ a := by
    have : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    exact one_le_mul_of_one_le_of_one_le this hK1
  have hsa : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr imaginary_part_inequality
  have h_pair_data := condition_monotone_in_c_main_existence_framework_2 hx le_cc hS
  have threshold_conditions_holds : threshold_conditions c7_nonneg Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) :=
    { hSt with pow_le := (pow_le_pow_right₀ h_defect_lower_bound le_cc).trans hSt.pow_le }
  have hq' : ((2 ^ e₃ : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ eq₂ : ℕ) : ℝ) := by
    push_cast
    exact hq
  have h_in_weight_le : sc.Y ^ sc.n * (h * sc.T) ^ c7_nonneg ≤ ((2 ^ e₃ : ℕ) : ℝ) := by
    push_cast
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_ht le_cc) hY).trans hq₁
    · have h1 : sc.Y ^ sc.n * (h * sc.T) ^ c7_nonneg < 0 := mul_neg_of_neg_of_pos hY (pow_pos (by linarith) _)
      have h2 : (0 : ℝ) ≤ 2 ^ e₃ := by positivity
      linarith
  have h_log_inverse_eq : Real.log ((2 ^ eq₂ : ℕ) : ℝ) ≤ Θ := by
    push_cast
    rw [Real.log_pow]
    exact heq
  have hrn : (r : ℝ) ≤ sc.n := le_trans (by exact_mod_cast hrm) hmn
  obtain ⟨h_witness_50, ζ, hζ, box_extension_bound⟩ := h_eq_x Θ B x w sc h η β m r σ₀ g (2 ^ eq₂) (2 ^ e₃) k₀ D R o ν e U δ δ₁
    (sc.T ^ (1 / 1000 : ℝ)) h_cost em h_pair_data threshold_conditions_holds beta_ne_zero one_le_exp_beta h_cc_nonzero hSt.eta_le_s_neg_three hr1 h_intro_ctx h_ball_bound_2 hk₀ hmn h_regime_param hq' h_in_weight_le h_log_inverse_eq
    geometric_fiber_pullbacks h_fiber_pullbacks kernel_nonzero_2 hrn rfl zero_lt_D_one h_norm_quotient approx_zero_diophantine_approximation_main_3 h_lift_algebra δ0 independent_set_extension_defect_element derivation_integrality c7_nonneg_2 bounded_approximation_holds_transfer_approximation approx_holds e0 e1 h_approx_holds hUp
  have h_one_le_n_2 : (1 : ℝ) ≤ N'' := by
    have h1 : (0 : ℝ) ≤ Θ ^ C := Real.rpow_nonneg (by linarith) _
    exact (one_le_pow₀ (by linarith)).trans big_ineq_result
  have hN1 : 1 ≤ N'' := by exact_mod_cast h_one_le_n_2
  have hsN : 1 ≤ Real.sqrt N'' := Real.one_le_sqrt.mpr h_one_le_n_2
  have half_pow_sq : Real.sqrt ((r + 1) * ((Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)) : ℕ) : ℝ)) =
      Real.sqrt N'' * Real.sqrt a := by
    rw [hcard, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    congr 1
    rw [ha]
    ring
  have h_matrix_eq : parameter_constraints_predicate_height_bounds (h * sc.T ^ 2) sc.T (1 / sc.T) := by
    have valuation_power_ratio_2 : sc.T ^ 6 ≤ h := t_pow_le_truncation 6 (by omega)
    have field_descent_to_polynomial : (100 : ℝ) ^ 5 ≤ sc.T :=
      (pow_le_pow_left₀ (by norm_num) hΘ 5).trans (pow_le_sc 5 (by omega))
    have t_le_pow_bound : sc.T ≤ sc.T ^ 2 := le_self_pow₀ analytic_approx (by norm_num)
    have h_bound_chain : sc.T ^ 2 ≤ h * sc.T ^ 2 := le_mul_of_one_le_left (pow_nonneg h_t_pos_2.le 2) norm_le_one_2
    refine ⟨by linarith, by norm_num at field_descent_to_polynomial ⊢; linarith, by linarith, ?_, le_refl _, ?_, ⟨sc.ω, ?_⟩⟩
    · have opaque_ten_hypothesis_implication_chain : sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
      rw [opaque_ten_hypothesis_implication_chain]
      exact mul_le_mul_of_nonneg_right valuation_power_ratio_2 (by positivity)
    · rw [div_le_one h_t_pos_2]
      exact analytic_approx
    · have e1 : h * sc.T ^ 2 ≤ (h * sc.T) ^ 2 := by
        calc h * sc.T ^ 2 ≤ h * (h * sc.T ^ 2) :=
              le_mul_of_one_le_left (mul_nonneg h_nonneg_7.le (pow_nonneg h_t_pos_2.le 2)) norm_le_one_2
          _ = (h * sc.T) ^ 2 := by ring
      calc (h * sc.T ^ 2) ^ 140 ≤ ((h * sc.T) ^ 2) ^ 140 :=
            pow_le_pow_left₀ (mul_nonneg h_nonneg_7.le (pow_nonneg h_t_pos_2.le 2)) e1 _
        _ = (h * sc.T) ^ 280 := by rw [← pow_mul]
        _ ≤ (h * sc.T) ^ cc := pow_le_pow_right₀ one_le_ht (by omega)
        _ ≤ sc.ω.Λ := hS.scale_bound
  have h_scale_bound_2 : 10 * R + Θ ^ C₇ ≤ sc.T := by
    set k := ⌈C₇⌉₊ with hk
    have from_membership : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
      rw [hk]
      exact (Nat.ceil_pos.mpr (by linarith)).ne')
    have p1 : Θ ^ C₇ ≤ Θ ^ (k + 1) := by
      calc Θ ^ C₇ ≤ Θ ^ ((k + 1 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound (by push_cast; linarith [Nat.le_ceil C₇])
        _ = Θ ^ (k + 1) := Real.rpow_natCast _ _
    have p2 : Θ ^ 2 ≤ Θ ^ (k + 1) := pow_le_pow_right₀ h_defect_lower_bound (by omega)
    have two_pow_le_ack_three : Θ ^ (k + 2) = Θ * Θ ^ (k + 1) := by ring
    have pow_four_le_two_pow : Θ ^ (k + 2) ≤ sc.T := pow_le_sc _ (by omega)
    have primrec2_const_second : 0 ≤ Θ ^ (k + 1) := by positivity
    have hecke_Hv_satisfies_condition : 100 * Θ ≤ Θ ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hΘ (by linarith)
    have prime_bound_2 : 2 * Θ ^ (k + 1) ≤ Θ * Θ ^ (k + 1) := mul_le_mul_of_nonneg_right (by linarith) primrec2_const_second
    linarith
  have h_s_eq : (10 * R + Θ ^ C₇) ^ 2 ≤ N'' := by
    have h1 : Θ ^ C₇ ≤ Θ ^ C := Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound (by linarith)
    have h2 : 0 ≤ 10 * R + Θ ^ C₇ := by
      have := Real.rpow_nonneg (show (0 : ℝ) ≤ Θ by linarith) C₇
      linarith
    exact (pow_le_pow_left₀ h2 (by linarith) 2).trans big_ineq_result
  have h_bound_npp : (N'' : ℝ) * (10 * (D + sc.T ^ c7_nonneg)) ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) h_nonneg_product_15
    have := pow_le_pow_right₀ analytic_approx le_cc
    linarith
  have h_t_sq_ge_9 : 0 ≤ sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg h_t_pos_2.le _
  have neg_rpow_le_one : sc.T ^ (-(9 / 10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num)
  have h_eq_image : o ≤ 1 := h_lift_algebra.trans (Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num))
  have h_one_le_bound_4 : 1 ≤ C₇ * Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ)) +
      (10 * o + sc.T ^ (-(9 / 10 : ℝ))) := by
    have : C₇ * Real.sqrt a ≥ 1 := one_le_mul_of_one_le_of_one_le h_constant hsa
    rw [ha, hK] at this
    linarith
  have h_tail_sum_nonneg_5 : 0 ≤ 10 * δ + zmod_equidistribution_main.sieve_decay_power sc 9 := by linarith
  have h_nonneg_sum_3 : 0 ≤ C₇ * δ₁ + C₇ * em + zmod_equidistribution_main.sieve_decay_power sc 9 := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ C₇) c7_nonneg_2
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ C₇) bounded_approximation_holds_transfer_approximation
    linarith
  obtain ⟨I', hI'⟩ := weight_structure_sieve_construction_estimates.nsmul_2 h_matrix_eq N'' hN1 h_scale_bound_2 h_product_struct h_bound_npp h_s_eq h_one_le_bound_4 h_tail_sum_nonneg_5 h_nonneg_sum_3 h_witness_50
  have hW : 10 * (∑ α : σ₀ × Fin (r + 1), grid_function_type.wt (subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2)) η m 0 (log_threshold_exponent η)) =
      ∑ α : σ₀ × Fin (r + 1), grid_function_type.wt (capped_linear_profile r (g α.1) α.2) η r 0 ⌈Real.log 1.9 / η⌉ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    exact weight_scaled_identity h_cc_nonzero hr1 hrm (fun k => h_intro_ctx.1 α.1 k) (support_index_bound h_cc_nonzero h_intro_ctx α.1)
      (Nat.lt_succ_iff.mp α.2.isLt)
  have hsum : (∑ α : (σ₀ × Fin N'') × Fin (r + 1), grid_function_type.wt (capped_linear_profile r (g α.1.1) α.2) η r 0 ⌈Real.log 1.9 / η⌉) =
      N'' * ∑ α : σ₀ × Fin (r + 1), grid_function_type.wt (capped_linear_profile r (g α.1) α.2) η r 0 ⌈Real.log 1.9 / η⌉ :=
    sum_replication_identity (fun α => grid_function_type.wt (capped_linear_profile r (g α.1) α.2) η r 0 ⌈Real.log 1.9 / η⌉) N''
  set Wo := ∑ α : σ₀ × Fin (r + 1), grid_function_type.wt (subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2)) η m 0 (log_threshold_exponent η) with h_is_open_w
  have h_constants_bound : sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ 2 * h := by
    have e1 : h * sc.T ^ 2 = (h * sc.T) * sc.T := by ring
    have e2 : Real.log (h * sc.T ^ 2) = Real.log (h * sc.T) + Real.log sc.T := by
      rw [e1, Real.log_mul (by positivity) (by positivity)]
    have eval_rename_sum_inr_eq_aeval_map : Real.log sc.T ≤ sc.T := by
      have := Real.log_le_sub_one_of_pos h_t_pos_2
      linarith
    have bounded_rational_projection_from_linear_map : Real.log (h * sc.T ^ 2) ≤ 2 * sc.T := by
      rw [e2]
      linarith [hSt.hT]
    have bounded_height_and_index_main_implication : sc.T ^ 6 ≤ h := t_pow_le_truncation 6 (by omega)
    calc sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 5 * (2 * sc.T) :=
          mul_le_mul_of_nonneg_left bounded_rational_projection_from_linear_map (by positivity)
      _ = 2 * sc.T ^ 6 := by ring
      _ ≤ 2 * h := by linarith
  have hD' : (N'' : ℝ) * (10 * (D + sc.T ^ c7_nonneg)) + sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤
      h * (∑ α : (σ₀ × Fin N'') × Fin (r + 1), grid_function_type.wt (capped_linear_profile r (g α.1.1) α.2) η r 0
          ⌈Real.log 1.9 / η⌉) * (eq₂ * Real.log 2) +
        C * h * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)) * (X + 1) := by
    rw [hsum, hcard, ← hW]
    exact algebraic_inequality_bound_main_existence_framework_2 h_one_le_n_2 hK1 h_nonneg_7.le schwarz_form_and_metric_smoothness h_constant intro_hypothesis_4 h_diff_det (t_pow_le_truncation c7_nonneg (by omega)) h_constants_bound
  have option_equiv_eq : 10 * Real.sqrt N'' * (C₇ * Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ)) +
      (10 * o + sc.T ^ (-(9 / 10 : ℝ))) + 1) * Real.log sc.T ≤
      C * Real.sqrt ((r + 1) * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1))) * Real.log sc.T := by
    rw [half_pow_sq]
    have e0 : Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ)) = Real.sqrt a := by rw [ha, hK]
    rw [e0]
    have inner : C₇ * Real.sqrt a + (10 * o + sc.T ^ (-(9 / 10 : ℝ))) + 1 ≤ C₇ * Real.sqrt a + 20 * Real.sqrt a := by
      linarith
    have h_sqrt_nonneg_11 : 0 ≤ Real.sqrt N'' := Real.sqrt_nonneg _
    calc 10 * Real.sqrt N'' * (C₇ * Real.sqrt a + (10 * o + sc.T ^ (-(9 / 10 : ℝ))) + 1) * Real.log sc.T
        ≤ 10 * Real.sqrt N'' * (C₇ * Real.sqrt a + 20 * Real.sqrt a) * Real.log sc.T := by
          apply mul_le_mul_of_nonneg_right _ h_log_abs_norm
          exact mul_le_mul_of_nonneg_left inner (by linarith)
      _ = (10 * C₇ + 200) * (Real.sqrt N'' * Real.sqrt a) * Real.log sc.T := by ring
      _ ≤ C * (Real.sqrt N'' * Real.sqrt a) * Real.log sc.T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right intro_hypothesis_4 (by positivity)) h_log_abs_norm
  have measurable_precomp : Real.sqrt N'' * (10 * o + sc.T ^ (-(9 / 10 : ℝ))) + 1 / sc.T ≤
      10 * Real.sqrt N'' * (o + sc.T ^ (-(9 / 10 : ℝ))) := by
    have ceiling_quotient_formula : sc.T ^ (-1 : ℝ) ≤ sc.T ^ (-(9 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    have degree_formula_local_embedding_approximation : 1 / sc.T = sc.T ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    have unit_shift_lemma : sc.T ^ (-(9 / 10 : ℝ)) ≤ Real.sqrt N'' * sc.T ^ (-(9 / 10 : ℝ)) := le_mul_of_one_le_left h_t_sq_ge_9 hsN
    have e1 : Real.sqrt N'' * (10 * o + sc.T ^ (-(9 / 10 : ℝ))) =
        10 * (Real.sqrt N'' * o) + Real.sqrt N'' * sc.T ^ (-(9 / 10 : ℝ)) := by ring
    have e2 : 10 * Real.sqrt N'' * (o + sc.T ^ (-(9 / 10 : ℝ))) =
        10 * (Real.sqrt N'' * o) + 10 * (Real.sqrt N'' * sc.T ^ (-(9 / 10 : ℝ))) := by ring
    rw [e1, e2, degree_formula_local_embedding_approximation]
    linarith
  have h_nu_pos : Real.sqrt N'' * (C₇ * Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ))) ≤
      C * Real.sqrt ((r + 1) * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1))) := by
    rw [half_pow_sq]
    have e0 : Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ)) = Real.sqrt a := by rw [ha, hK]
    rw [e0]
    have h0 : 0 ≤ Real.sqrt N'' * Real.sqrt a := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h1 := mul_le_mul_of_nonneg_right (show C₇ ≤ C by linarith) h0
    linarith
  have hUt : U - C * r - cc * Real.log sc.T ≤ U - C₇ * r - c7_nonneg * Real.log sc.T := by
    have h1 : C₇ * r ≤ C * r :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have h2 : (c7_nonneg : ℝ) * Real.log sc.T ≤ cc * Real.log sc.T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le_cc) h_log_abs_norm
    linarith
  have h_sum_ineq : C₇ * δ₁ + C₇ * em + zmod_equidistribution_main.sieve_decay_power sc 9 ≤ C * δ₁ + C * em + zmod_equidistribution_main.sieve_decay_power sc 9 := by
    have h1 : C₇ * δ₁ ≤ C * δ₁ := mul_le_mul_of_nonneg_right (by linarith) c7_nonneg_2
    have h2 : C₇ * em ≤ C * em := mul_le_mul_of_nonneg_right (by linarith) bounded_approximation_holds_transfer_approximation
    linarith
  have mul_assoc_rearrange : (N'' : ℝ) * (10 * em) ≤ 10 * N'' * em := le_of_eq (by ring)
  obtain ⟨I'', h_index_monotone⟩ := inequality_system_monotone_extension I' hD' option_equiv_eq measurable_precomp h_nu_pos hUt (le_refl _) h_sum_ineq (le_refl _) mul_assoc_rearrange
  refine ⟨I'', fun α => ζ (α.1.1, α.2), fun α => hζ _, ?_⟩
  rw [h_index_monotone]
  have h_measure_bound : 0 ≤ (10 * e + zmod_equidistribution_main.sieve_decay_power sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hfin := hI' ζ _ h_measure_bound box_extension_bound
  convert hfin using 1
  rw [hcard, Real.sqrt_mul (Nat.cast_nonneg _), hK]
  ring

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework
