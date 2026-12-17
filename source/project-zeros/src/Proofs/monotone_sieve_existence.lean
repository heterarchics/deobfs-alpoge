module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.scaled_box_rescaling
public import Proofs.capped_linear_profile
public import Proofs.major_minor_arc_lift
public import Proofs.sieve_truncation_bounds
public import Proofs.lwe_rounding_error_bound
public import Proofs.admissible_function_sieve
public import Proofs.polytope_approximation_bound
public import Proofs.trunc_shift_coefficients

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework_2.monotone_map_inequalities

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

theorem monotone_map_preserves_property_monotone_map_inequalities {P : grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : Monotone f)
    (rational_in_zmultiples_implies_zero : f 0 = 0) (hf1 : ∀ z, z ≤ 1 → f z ≤ 1) : grid_function_type.valid_encoding_structure_conditional_midpoint_protocol (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨hanti, hle, house_zero_eq_zero_house_function_and_theta_polynomials, hsupp⟩ := hP
  refine ⟨fun k i j hij => hf (hanti k hij), fun j k => hf1 _ (hle j k),
    fun j k hj => by simp only [house_zero_eq_zero_house_function_and_theta_polynomials j k hj, rational_in_zmultiples_implies_zero], fun j k kernel_nonzero_2 => hsupp j k ?_⟩
  intro h0
  apply kernel_nonzero_2
  simp only [h0, rational_in_zmultiples_implies_zero]

theorem commute_with_transform (P : grid_function_type) (f : ℝ≥0 → ℝ≥0) (rational_in_zmultiples_implies_zero : f 0 = 0) (h η : ℝ) :
    grid_function_type.iterative_join (fun j k => f (P j k)) h η = fun j μ => f (P.iterative_join h η j μ) := by
  funext j μ
  unfold grid_function_type.iterative_join
  split_ifs <;> simp [rational_in_zmultiples_implies_zero]

theorem log_linear_bound_large {S : ℝ} (hS : (10 : ℝ) ^ 20 ≤ S) : 1000000 * Real.log S ≤ S := by
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  have ht := Real.sqrt_nonneg S
  have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0.le
  have ten_le_t : (10000000000 : ℝ) ≤ Real.sqrt S := by
    have := Real.sqrt_le_sqrt hS
    rwa [show ((10 : ℝ) ^ 20) = (10000000000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have nonvanishing_log_representation : Real.log S = 2 * Real.log (Real.sqrt S) := by
    rw [Real.log_sqrt hS0.le]; ring
  have hl := Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) ten_le_t)
  have hm : (10000000000 : ℝ) * Real.sqrt S ≤ Real.sqrt S * Real.sqrt S :=
    mul_le_mul_of_nonneg_right ten_le_t ht
  linarith

theorem half_times_le_one {z : ℝ≥0} (hz : z ≤ 2) : (1 / 2 : ℝ≥0) * z ≤ 1 := by
  rw [← NNReal.coe_le_coe] at hz ⊢
  push_cast at hz ⊢
  linarith

theorem bound_on_main_existence_framework_3 {sc : sieve_parameter_context} (analytic_approx : 1 ≤ sc.T) (hS : (21 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    10 * zmod_equidistribution_main.sieve_decay_power sc 4 + 11 * zmod_equidistribution_main.sieve_decay_power sc 1 ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := by
  have valuation_subring_integral : 0 < sc.T := by linarith
  have one_minus_s_sq : zmod_equidistribution_main.sieve_decay_power sc 1 ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have bounded_rational_projection_from_linear_map : zmod_equidistribution_main.sieve_decay_power sc 4 = zmod_equidistribution_main.sieve_decay_power sc 9 * (sc.T ^ (242 / 19683 : ℝ))⁻¹ := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [← Real.rpow_neg valuation_subring_integral.le, ← Real.rpow_add valuation_subring_integral]
    norm_num
  have hE : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (242 / 19683 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hpos : 0 < sc.T ^ (242 / 19683 : ℝ) := Real.rpow_pos_of_pos valuation_subring_integral _
  have hinv : 21 * (sc.T ^ (242 / 19683 : ℝ))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hpos]
    linarith
  have h_sub_ne_zero : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_nonneg valuation_subring_integral.le _
  have h21 : 21 * zmod_equidistribution_main.sieve_decay_power sc 4 ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := by
    rw [bounded_rational_projection_from_linear_map]
    calc 21 * (zmod_equidistribution_main.sieve_decay_power sc 9 * (sc.T ^ (242 / 19683 : ℝ))⁻¹)
        = zmod_equidistribution_main.sieve_decay_power sc 9 * (21 * (sc.T ^ (242 / 19683 : ℝ))⁻¹) := by ring
      _ ≤ zmod_equidistribution_main.sieve_decay_power sc 9 * 1 := mul_le_mul_of_nonneg_left hinv h_sub_ne_zero
      _ = zmod_equidistribution_main.sieve_decay_power sc 9 := mul_one _
  linarith

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework_2.monotone_map_inequalities

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

open Classical

theorem main_existence_theorem_main_existence_framework_3_3 (hH : uniform_nonempty_property) : ∃ (h_threshold : ℕ) (C : ℝ), ∀ ce : ℕ, h_threshold ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ cost_structure h_cost em : ℝ),
    hypotheses ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ cost_structure h_cost em →
    ∀ Y : solution_data_structure_sieve_construction_estimates w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2))
      (fun α => exponential_decay_weight r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ cost_structure h_cost em,
    zmod_equidistribution_main.lwe_rounding_error_bound sc (fun α => (capped_linear_profile r (g α.1) α.2).iterative_join h η) (scaled_box_rescaling q₁ Y.y) (3 * sc.n * Real.log sc.Y)
      (U - C * r - c * Real.log sc.T) (10 * δ + zmod_equidistribution_main.sieve_decay_power sc 9) := by
  obtain ⟨mod_Mprime_lift, hC⟩ := bijective_pairing_existence.monotone_map_inequalities.main_existence_theorem_polytope_transform_property_preservation hH
  refine ⟨max mod_Mprime_lift 20, 0, fun ce hce => ?_⟩
  have h_decay_le_ce : mod_Mprime_lift ≤ ce := le_trans (le_max_left _ _) hce
  have h_ce_lower_bound : 20 ≤ ce := le_trans (le_max_right _ _) hce
  obtain ⟨c₁, hc₁⟩ := hC ce h_decay_le_ce
  refine ⟨c₁ + 10000, fun c hc => ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ cost_structure h_cost em H Y
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have l_pos : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have hΘ : (100 : ℝ) ≤ Θ := H.step.ge
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_third_3 : Θ ^ 10000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_defect_lower_bound (by omega)) H.step.pow_le
  have h_theta_ge_ten : Θ ^ 10 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e1 : ((Θ ^ 10) ^ 1000) ^ ((1000 : ℕ) : ℝ)⁻¹ = Θ ^ 10 :=
      Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    have e2 : (Θ ^ 10) ^ 1000 = Θ ^ 10000 := by rw [← pow_mul]
    rw [e2] at e1
    rw [← e1, show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_le_rpow (by positivity) h_third_3 (by positivity)
  have s_pow_20_pos : (10 : ℝ) ^ 20 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (100 : ℝ) ^ 10 ≤ Θ ^ 10 := pow_le_pow_left₀ (by norm_num) hΘ 10
    have e : (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
    linarith
  have h_log_le_7 := monotone_map_inequalities.log_linear_bound_large s_pow_20_pos
  have h_log_abs_norm : Real.log sc.T = 1000 * Real.log (sc.T ^ (1 / 1000 : ℝ)) := by
    rw [Real.log_rpow valuation_subring_integral]; ring
  have h_100_le_pow9 : (100 : ℝ) ≤ Θ ^ 9 := le_trans hΘ (le_self_pow₀ h_defect_lower_bound (by norm_num))
  have log_sum_height_bound : 100 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e : Θ ^ 10 = Θ ^ 9 * Θ := by ring
    have := mul_le_mul_of_nonneg_right h_100_le_pow9 (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have hST : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le analytic_approx (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have h_omega_tends_zero : zmod_equidistribution_main.sieve_condition sc := by
    refine ⟨?_, by linarith [H.step.param_b_n_k_product], ?_⟩
    · have h1 : (100 : ℝ) ^ c ≤ Θ ^ c := pow_le_pow_left₀ (by norm_num) hΘ c
      have h2 : (100 : ℝ) ^ 2500 ≤ 100 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (10 : ℝ) ^ 5000 = 100 ^ 2500 := by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
      calc (10 : ℝ) ^ 5000 = 100 ^ 2500 := h3
        _ ≤ 100 ^ c := h2
        _ ≤ Θ ^ c := h1
        _ ≤ sc.T := H.step.pow_le
    · rw [H.transcendental_adjoin_dedekind_finite.minimal_poly_degree_equals_height, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg valuation_subring_integral.le, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx h_ce_lower_bound)
  have hσ : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [H.step.names]
  have hU' : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [H.upper_monotone_in_level]
  have hθ : (1 / 10 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  have h_siegel_exists : (sc.T)⁻¹ ≤ ((1 / 10 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h_sc_lower_bound
    have e : ((1 / 10 : ℝ≥0) : ℝ) = 1 / 10 := by push_cast; ring
    rw [e]; linarith
  have hsupp := main_existence_framework.support_bounded_by_log2_over_eta H.h_eta_pos_4 H.depth
  have a_components_have_property : ∀ α : σ₀ × Fin (r + 1), (subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2)).valid_encoding_structure_conditional_midpoint_protocol m 0 (log_threshold_exponent η) :=
    fun α => bijective_pairing_existence.monotone_map_inequalities.shift_preserves_property_polytope_transform_property_preservation (main_existence_framework.support_finite_window_r H.h_r_ge_one_2 (H.depth.1 α.1) (hsupp α.1) α.2) _
  have hp : ∀ (α : σ₀ × Fin (r + 1)) j μ, (subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2)).iterative_join h η j μ ≤ 1 := fun α j μ => by
    unfold grid_function_type.iterative_join
    split_ifs
    exacts [(a_components_have_property α).2.1 _ _, zero_le_one]
  have hq4 : (q₁ : ℝ) * sc.T ^ 4 ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by norm_num)) (Nat.cast_nonneg _)) H.q1_t_pow_le_q
  have tail_in_u : Real.log q + 30 * Real.log sc.T ≤ U := by linarith [H.log_q_le_t, H.U_at_least_100]
  have h_applied_8 : ∀ z : ℝ, 0 ≤ z → z ≤ z * sc.T ^ 10 := fun z hz => le_mul_of_one_le_right hz (one_le_pow₀ analytic_approx)
  have c1 : (q₁ : ℝ) ≤ q := (h_applied_8 _ (Nat.cast_nonneg _)).trans H.q1_t_pow_le_q
  have hη : 0 < η := H.h_eta_pos_4
  have eta_bound : η ≤ 1 / 50 := by linarith [H.eta_bound_7]
  have h_bounded_dependence_3 : η⁻¹ ≤ sc.T - 1 := by linarith [H.step.eta]
  have hmn : m ≤ sc.n := by exact_mod_cast H.m_leq_D_n
  have sufficient_condition_up_map_and_cross_product_valuation : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ z, z ≤ 1 → f z ≤ 1) →
      ∀ (gg : ℕ → ℝ → ℝ≥0) (α : σ₀ × Fin (r + 1)),
      (∀ j μ, gg j μ = f ((subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2)).iterative_join h η j μ)) →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ U + 30 * Real.log sc.T →
      Nonempty (w.field_sieve_data sc Q gg) := by
    intro f hf rational_in_zmultiples_implies_zero hf1 gg α hg Q _ hQ h_l_bound
    have independent_on_Z : gg = fun j μ => f ((subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2)).iterative_join h η j μ) :=
      funext fun j => funext fun μ => hg j μ
    subst independent_on_Z
    have key := (hc₁ c (by omega) B x w sc h η m (fun j k => f (subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2) j k))
      H.transcendental_adjoin_dedekind_finite hη eta_bound h_bounded_dependence_3 hmn (monotone_map_inequalities.monotone_map_preserves_property_monotone_map_inequalities (a_components_have_property α) f hf rational_in_zmultiples_implies_zero hf1)).1 Q ?_ (by linarith)
    · rwa [monotone_map_inequalities.commute_with_transform _ _ rational_in_zmultiples_implies_zero] at key
    · calc sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₁ := H.quad_form_bound
        _ ≤ q := c1
        _ ≤ q * sc.T ^ 10 := h_applied_8 _ (Nat.cast_nonneg _)
        _ ≤ Q := hQ
  have hex : ∀ (Q : σ₀ × Fin (r + 1) → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.field_sieve_data sc (Q α) ((subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2)).iterative_join h η)) ∧
        Nonempty (w.field_sieve_data sc (Q α)
          (fun j μ => min ((subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2)).iterative_join h η j μ) (1 / 10))) ∧
        Nonempty (w.field_sieve_data sc (Q α)
          (fun j μ => (subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2)).iterative_join h η j μ - 1 / 10)) ∧
        Nonempty (w.field_sieve_data sc (Q α) ((1 / 2 : ℝ≥0) • (subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2)).iterative_join h η)) ∧
        Nonempty (w.field_sieve_data sc (Q α) ((1 / 2 : ℝ≥0) • ((subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2)).iterative_join h η +
          fun j μ => min ((subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2)).iterative_join h η j μ) (1 / 10)))) ∧
        Nonempty (w.field_sieve_data sc (Q α) ((1 / 2 : ℝ≥0) • ((subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2)).iterative_join h η +
          fun j μ => (subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2)).iterative_join h η j μ - 1 / 10))) := by
    intro Q _ hQ h_l_bound α
    have coeff_eq_one := hQ α
    have alpha_snd := (h_l_bound α).2
    refine ⟨sufficient_condition_up_map_and_cross_product_valuation (fun z => z) monotone_id rfl (fun z hz => hz) _ α (fun _ _ => rfl) (Q α) coeff_eq_one alpha_snd,
      sufficient_condition_up_map_and_cross_product_valuation (fun z => min z (1 / 10)) (fun _ _ z_decomposition => min_le_min_right _ z_decomposition) (min_eq_left (by positivity))
        (fun z hz => (min_le_left _ _).trans hz) _ α (fun _ _ => rfl) (Q α) coeff_eq_one alpha_snd,
      sufficient_condition_up_map_and_cross_product_valuation (fun z => z - 1 / 10) (fun _ _ z_decomposition => tsub_le_tsub_right z_decomposition _) (zero_tsub _)
        (fun z hz => tsub_le_self.trans hz) _ α (fun _ _ => rfl) (Q α) coeff_eq_one alpha_snd,
      sufficient_condition_up_map_and_cross_product_valuation (fun z => (1 / 2 : ℝ≥0) * z) (fun _ _ z_decomposition => by dsimp only; gcongr) (mul_zero _)
        (fun z hz => monotone_map_inequalities.half_times_le_one (hz.trans one_le_two)) _ α (fun _ _ => rfl) (Q α) coeff_eq_one alpha_snd,
      sufficient_condition_up_map_and_cross_product_valuation (fun z => (1 / 2 : ℝ≥0) * (z + min z (1 / 10)))
        (fun _ _ z_decomposition => by dsimp only; gcongr) (by simp)
        (fun z hz => monotone_map_inequalities.half_times_le_one ((add_le_add hz ((min_le_left _ _).trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) coeff_eq_one alpha_snd,
      sufficient_condition_up_map_and_cross_product_valuation (fun z => (1 / 2 : ℝ≥0) * (z + (z - 1 / 10)))
        (fun _ _ z_decomposition => by dsimp only; gcongr) (by simp)
        (fun z hz => monotone_map_inequalities.half_times_le_one ((add_le_add hz (tsub_le_self.trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) coeff_eq_one alpha_snd⟩
  have h_lo_bounded : sc.lo ≤ sc.Y := by
    obtain ⟨well_typed_assignment, h_t_2⟩ :=
      Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.gaussian_sum_one_dim_bound]; norm_num)
    exact ((sc.scaled_component_has well_typed_assignment h_t_2).1).trans (sc.scaled_component_has well_typed_assignment h_t_2).2
  have norm_le_one_2 : 1 ≤ h := le_trans (one_le_pow₀ analytic_approx) H.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have h_mem_t : sc.T ≤ h * sc.T := le_mul_of_one_le_left valuation_subring_integral.le norm_le_one_2
  have h_pow_lower_bound_5 : (5 : ℝ) ≤ sc.Y := by
    have : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ (by linarith) (by omega)
    linarith [H.transcendental_adjoin_dedekind_finite.lower_endpoint_bound]
  have hcell : ∀ α : σ₀ × Fin (r + 1), ∃ ζ : structure_with_cell_distance_bound w sc q₁
      (fun j μ => (subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2)).iterative_join h η j μ - 1 / 10), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := by
    intro α
    have key := (hc₁ c (by omega) B x w sc h η m (subtract_threshold_sieve_construction_estimates (subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2)) (1 / 10))
      H.transcendental_adjoin_dedekind_finite hη eta_bound h_bounded_dependence_3 hmn (bijective_pairing_existence.monotone_map_inequalities.shift_preserves_property_polytope_transform_property_preservation (a_components_have_property α) _)).2 q₁ ?_ ?_
    · rwa [bijective_pairing_existence.monotone_map_inequalities.subtraction_shift_eval] at key
    · calc (5 : ℝ) ^ m * sc.T ^ c ≤ sc.Y ^ sc.n * (h * sc.T) ^ c := by
            refine mul_le_mul ?_ (pow_le_pow_left₀ valuation_subring_integral.le h_mem_t c) (pow_nonneg valuation_subring_integral.le _)
              (pow_nonneg (by linarith) _)
            exact (pow_le_pow_right₀ (by norm_num) hmn).trans (pow_le_pow_left₀ (by norm_num) h_pow_lower_bound_5 _)
        _ ≤ q₁ := H.quad_form_bound
    · have h_q1_pos_2 : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
      have := Real.log_le_log h_q1_pos_2 c1
      linarith [H.log_q_le_t]
  have cross_product_proportionality := zmod_equidistribution_main.truncation_preserves_distribution_property (p := fun α => (subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2)).iterative_join h η)
    (θ := (1 / 10 : ℝ≥0)) (q' := fun _ : σ₀ × Fin (r + 1) => q₁)
    h_omega_tends_zero hσ hU' hθ h_siegel_exists hp (fun _ => hq4) (fun _ => tail_in_u) Y.y hex hcell Y.abv
  have threshold_bound_indexing_construction : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have exists_entropy_bound : ∀ (Q : σ₀ × Fin (r + 1) → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q α) ∧
        Real.log (Q α) ≤ U - 10 * Real.log sc.T + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.field_sieve_data sc (Q α)
        (fun j μ => min ((subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2)).iterative_join h η j μ) (1 / 10))) := by
    intro Q _ hQ h_l_bound α
    exact (hex Q hQ (fun α' => ⟨(h_l_bound α').1, by linarith [(h_l_bound α').2]⟩) α).2.1
  have graded_eigenvector_fixed := zmod_equidistribution_main.smul_preserves h_omega_tends_zero hσ threshold_bound_indexing_construction 10 _ exists_entropy_bound cross_product_proportionality
  have h_sum_elim_eq : (fun α : σ₀ × Fin (r + 1) => (capped_linear_profile r (g α.1) α.2).iterative_join h η) =
      fun α => (10 : ℝ≥0) • fun j μ => min ((subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2)).iterative_join h η j μ) (1 / 10) := by
    funext α
    rw [capped_linear_profile_decomposition r H.h_r_ge_one_2 (g α.1) α.2 (Fin.is_le α.2), scaled_capped_sup_step_function]
    funext j μ
    simp [Pi.smul_apply, smul_eq_mul]
  have hy : scaled_box_rescaling q₁ Y.y = approximation_data_field_sieve_construction.smul 10 (push_product_fst_snd (1 / 10) (fun _ : σ₀ × Fin (r + 1) => q₁) Y.y) := rfl
  rw [h_sum_elim_eq, hy]
  refine canonical_submodule_pair.mono_in_U_delta ?_ ?_ graded_eigenvector_fixed
  · have eval_sum_result : (10 : ℝ) ≤ c := by exact_mod_cast (show 10 ≤ c by omega)
    have := mul_le_mul_of_nonneg_right eval_sum_result l_pos
    linarith
  · have hb := monotone_map_inequalities.bound_on_main_existence_framework_3 analytic_approx (by linarith : (21 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : ((10 : ℝ≥0) : ℝ) = 10 := by norm_num
    rw [frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]
    linarith

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework_2
