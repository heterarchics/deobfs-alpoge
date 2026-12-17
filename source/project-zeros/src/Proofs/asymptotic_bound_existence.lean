module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.scaled_box_rescaling
public import Proofs.capped_linear_profile
public import Proofs.equidistribution_threshold
public import Proofs.monotone_filter_transport
public import Proofs.zmod_equidistribution_projection
public import Proofs.sieve_gauss_sum_distance
public import Proofs.pairing_convexity_zmod
public import Proofs.free_lattice_independence
public import Proofs.combined_error_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

open Classical

set_option maxHeartbeats 800000 in
theorem asymptotic_le_bound_existence (hH : uniform_nonempty_property) : ∃ (h_threshold : ℕ) (C : ℝ), ∀ ce : ℕ, h_threshold ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ cost_structure h_cost em : ℝ),
    hypotheses ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ cost_structure h_cost em →
    ∀ Y : solution_data_structure_sieve_construction_estimates w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2))
      (fun α => exponential_decay_weight r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ cost_structure h_cost em,
    ∀ ζ₁ : ∀ α : σ₀ × Fin (r + 1), structure_with_cell_distance_bound w sc q₁ ((op_a r η k₀ α.2).iterative_join h η), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ₁ α)) →
      Le zmod_shift_add (scaled_box_rescaling q₁ Y.y) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ₁ α).toapproximation_data_field_sieve_construction)
        ((C * δ₁ + C * em + zmod_equidistribution_main.sieve_decay_power sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨h_threshold, h_aeval_eq_submodule⟩ := equidistribution_result.main_equidistribution_result_equidistribution_result hH
  refine ⟨h_threshold, 10, fun ce hce => ?_⟩
  obtain ⟨c₁, hc₁⟩ := h_aeval_eq_submodule ce hce
  refine ⟨c₁ + 2500, fun c hc => ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ cost_structure h_cost em H Y h_27 cost_bound_hypothesis
  obtain ⟨hT, hcell⟩ := hc₁ c (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ cost_structure h_cost em H
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.step.ge
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := H.step.ge
  have house_pow_le_pow_house : Θ ^ 2000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_defect_lower_bound (by omega)) H.step.pow_le
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_defect_lower_bound) house_pow_le_pow_house
  have valuation_subring_integral : (0 : ℝ) ≤ sc.T := by linarith
  have h_t_pos_2 : (0 : ℝ) < sc.T := by linarith
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have key : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 valuation_subring_integral (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact house_pow_le_pow_house
  have h_pow_bound_12 : Θ ^ 20 ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 20 := by positivity
    rw [show (1 / 100 : ℝ) = (100 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 valuation_subring_integral (by norm_num),
      show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact house_pow_le_pow_house
  have h_scaled_bound_le_threshold : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans (by nlinarith) key
  have hσ : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans H.step.names h_scaled_bound_le_threshold
  have zero_character_bounded_denominator : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_q1_ne_zero : (0 : ℝ) < q₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁))
  have h_q1_le_q_3 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right h_q1_ne_zero.le (one_le_pow₀ analytic_approx)) H.q1_t_pow_le_q
  have h_log_inverse_eq : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans H.log_q_le_t h_scaled_bound_le_threshold
  have log_q_le_theta : Real.log q₁ ≤ Θ := le_trans (Real.log_le_log h_q1_ne_zero h_q1_le_q_3) H.log_q_le_t
  have h_le_mul_pow : (q₁ : ℝ) ≤ q₁ * sc.T ^ 11 := le_mul_of_one_le_right h_q1_ne_zero.le (one_le_pow₀ analytic_approx)
  have h_q_leq : (q₁ : ℝ) ≤ q * sc.T ^ 11 := le_trans h_q1_le_q_3 (le_mul_of_one_le_right (by linarith) (one_le_pow₀ analytic_approx))
  have norm_le_one_2 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ analytic_approx) H.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have h_log_abs_norm : Real.log sc.T ≤ Θ :=
    le_trans (Real.log_le_log h_t_pos_2 (le_mul_of_one_le_left valuation_subring_integral norm_le_one_2)) H.step.hT
  have hY : (1 : ℝ) ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have := sc.ω.gaussian_sum_one_dim_bound
      rw [h0, Finset.sum_empty] at this
      norm_num at this
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.prime_lower_bound_2 P hP
    have h_diag := (sc.scaled_component_has P hP).2
    linarith
  have h_t_power_bound_2 : sc.T ^ 20 ≤ (q₁ : ℝ) := by
    have a1 : sc.T ^ 20 ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx (by omega)
    have a2 : sc.T ^ c ≤ (h * sc.T) ^ c := pow_le_pow_left₀ valuation_subring_integral (le_mul_of_one_le_left valuation_subring_integral norm_le_one_2) c
    have a3 : (h * sc.T) ^ c ≤ sc.Y ^ sc.n * (h * sc.T) ^ c :=
      le_mul_of_one_le_left (pow_nonneg (mul_nonneg (by linarith) valuation_subring_integral) _) (one_le_pow₀ hY)
    linarith [H.quad_form_bound]
  have h_meet_step : sc.T ≤ (⌈sc.T⌉₊ : ℝ) := Nat.le_ceil _
  have hN2 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by have := Nat.ceil_lt_add_one valuation_subring_integral; linarith
  have h_ceil_pos_4 : (0 : ℝ) < (⌈sc.T⌉₊ : ℝ) := by linarith
  have h_pos_n : 0 < ⌈sc.T⌉₊ ^ 10 := pow_pos (Nat.cast_pos.mp h_ceil_pos_4) 10
  have h_pow_lower_bound_6 : (2048 : ℝ) ≤ sc.T := le_trans (by nlinarith) (le_trans (pow_le_pow_right₀ h_defect_lower_bound (by norm_num : 2 ≤ 2000)) house_pow_le_pow_house)
  have h_log_le_transfer : ⌈sc.T⌉₊ ^ 10 ≤ q₁ := by
    have : ((⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ q₁ := by
      push_cast
      calc (⌈sc.T⌉₊ : ℝ) ^ 10 ≤ (2 * sc.T) ^ 10 := pow_le_pow_left₀ h_ceil_pos_4.le hN2 10
        _ = 1024 * sc.T ^ 10 := by ring
        _ ≤ sc.T ^ 10 * sc.T ^ 10 := by
          gcongr
          exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_sc_lower_bound 10)
        _ = sc.T ^ 20 := by ring
        _ ≤ q₁ := h_t_power_bound_2
    exact_mod_cast this
  have h_deriv_ne_zero : 1 ≤ q₁ / ⌈sc.T⌉₊ ^ 10 := Nat.div_pos h_log_le_transfer h_pos_n
  haveI : NeZero (q₁ / ⌈sc.T⌉₊ ^ 10) := ⟨by omega⟩
  have h_ratio_ge_one : (1 : ℝ) ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by exact_mod_cast h_deriv_ne_zero
  have h_coeff_eq_5 : ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 10 ≤ q₁ := by
    have hm : q₁ / ⌈sc.T⌉₊ ^ 10 * ⌈sc.T⌉₊ ^ 10 ≤ q₁ := Nat.div_mul_le_self q₁ _
    calc ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 10 ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (⌈sc.T⌉₊ : ℝ) ^ 10 := by
          gcongr
      _ = ((q₁ / ⌈sc.T⌉₊ ^ 10 * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ q₁ := by exact_mod_cast hm
  have h2' : (q₁ : ℝ) ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 11 := by
    have hlt := Nat.lt_div_mul_add (a := q₁) h_pos_n
    have hlt' : (q₁ : ℝ) ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (⌈sc.T⌉₊ : ℝ) ^ 10 + (⌈sc.T⌉₊ : ℝ) ^ 10 := by
      have := (Nat.cast_le (α := ℝ)).mpr hlt.le
      push_cast at this
      exact this
    have n_le_iterate_g : (0 : ℝ) ≤ (⌈sc.T⌉₊ : ℝ) ^ 10 := by positivity
    have h_ceil_pow_le : (⌈sc.T⌉₊ : ℝ) ^ 10 ≤ (2 * sc.T) ^ 10 := pow_le_pow_left₀ h_ceil_pos_4.le hN2 10
    have t_plus_s1_ne : (0 : ℝ) ≤ sc.T ^ 10 := by positivity
    calc (q₁ : ℝ) ≤ 2 * ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (⌈sc.T⌉₊ : ℝ) ^ 10 := by nlinarith
      _ ≤ 2 * ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (2 * sc.T) ^ 10 := by gcongr
      _ = ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (2048 * sc.T ^ 10) := by ring
      _ ≤ ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * (sc.T * sc.T ^ 10) := by gcongr
      _ = ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 11 := by ring
  have h_g3_fixed : ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 4 ≤ q₁ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by norm_num)) (by positivity)) h_coeff_eq_5
  have log_q_le_sc : Real.log ((q₁ / ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ Θ :=
    le_trans (Real.log_le_log (by linarith) (le_trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ analytic_approx)) h_coeff_eq_5))
      log_q_le_theta
  haveI : NeZero (q * ⌈sc.T⌉₊ ^ 10) := ⟨Nat.mul_ne_zero (NeZero.ne q) h_pos_n.ne'⟩
  have hQ₂ : (q : ℝ) * sc.T ^ 10 ≤ ((q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by
    push_cast
    gcongr
  have h_log_split : Real.log ((q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have log_bound_26 : Real.log (⌈sc.T⌉₊ : ℝ) ≤ 1 + Θ := by
      calc Real.log (⌈sc.T⌉₊ : ℝ) ≤ Real.log (2 * sc.T) := Real.log_le_log h_ceil_pos_4 hN2
        _ = Real.log 2 + Real.log sc.T := Real.log_mul (by norm_num) (by linarith)
        _ ≤ 1 + Θ := add_le_add (le_trans Real.log_two_lt_d9.le (by norm_num)) h_log_abs_norm
    push_cast
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
    have := H.log_q_le_t
    push_cast
    nlinarith
  have h_q1_bound_2 : (q₁ : ℝ) ≤ ((q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) * sc.T ^ 11 := by
    refine le_trans h_q_leq ?_
    gcongr
    exact_mod_cast Nat.le_mul_of_pos_right q h_pos_n
  set q₁' := q₁ / ⌈sc.T⌉₊ ^ 10 with q_one_def
  set Q₂ := q * ⌈sc.T⌉₊ ^ 10 with q_two_def
  have h_theta_param_2 : ∀ i : ℕ, (exponential_decay_weight r η k₀ i).valid_encoding_structure_conditional_midpoint_protocol r k₀ ⌈Real.log 2 / η⌉ :=
    fun i => transport_and_filter_properties.log_threshold_bound r H.h_r_ge_one_2 H.h_eta_pos_4 H.k_nonpositive i
  have lead_coefficient_criterion_for_group_membership : ∀ (i : ℕ) (f : ℝ≥0 → ℝ≥0), f 0 = 0 → Monotone f → f 1 ≤ 1 →
      ∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 → Real.log Q ≤ Θ →
      ∃ ζ : structure_with_cell_distance_bound w sc Q (fun j μ => f ((exponential_decay_weight r η k₀ i).iterative_join h η j μ)), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := by
    intro i f rational_in_zmultiples_implies_zero hfm hf1 Q _ hQ h_l_bound
    have := (hcell _ (transport_and_filter_properties.monotone_map_preserves_property_monotone_map_inequalities (h_theta_param_2 i) f rational_in_zmultiples_implies_zero hfm fun x hx => le_trans (hfm hx) hf1)).1 Q hQ h_l_bound
    rwa [transport_and_filter_properties.commute_with_transform _ f rational_in_zmultiples_implies_zero] at this
  have h_mono_ineq : ∀ (i : ℕ) (f : ℝ≥0 → ℝ≥0), f 0 = 0 → Monotone f → f 1 ≤ 1 →
      ∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
      Nonempty (w.field_sieve_data sc Q (fun j μ => f ((exponential_decay_weight r η k₀ i).iterative_join h η j μ))) := by
    intro i f rational_in_zmultiples_implies_zero hfm hf1 Q _ hQ h_l_bound
    have := (hcell _ (transport_and_filter_properties.monotone_map_preserves_property_monotone_map_inequalities (h_theta_param_2 i) f rational_in_zmultiples_implies_zero hfm fun x hx => le_trans (hfm hx) hf1)).2 Q hQ h_l_bound
    rwa [transport_and_filter_properties.commute_with_transform _ f rational_in_zmultiples_implies_zero] at this
  have nn : ∀ {a b : ℝ≥0}, (a : ℝ) ≤ b → a ≤ b := fun h => NNReal.coe_le_coe.mp h
  have mem_span_singleton_iff_dvd : Monotone fun x : ℝ≥0 => x := monotone_id
  have A_j_le_F : Monotone fun x : ℝ≥0 => 1 / 2 * x := fun a b hab => by dsimp only; gcongr
  have mM : Monotone fun x : ℝ≥0 => min (1 / 2 * x) (1 / 10) := fun a b hab => by dsimp only; gcongr
  have nonconstant_ideal : Monotone fun x : ℝ≥0 => 1 / 2 * x - 1 / 10 := fun a b hab => by dsimp only; gcongr
  have h_monotone_6 : Monotone fun x : ℝ≥0 => 1 / 2 * (1 / 2 * x) := fun a b hab => by dsimp only; gcongr
  have power_of_four_bound : Monotone fun x : ℝ≥0 => 1 / 2 * (1 / 2 * x + min (1 / 2 * x) (1 / 10)) :=
    fun a b hab => by dsimp only; gcongr
  have h_monotone_fn : Monotone fun x : ℝ≥0 => 1 / 2 * (1 / 2 * x + (1 / 2 * x - 1 / 10)) :=
    fun a b hab => by dsimp only; gcongr
  have h_monotone_2 : Monotone fun x : ℝ≥0 => 1 / 2 * (x + 1 / 2 * x) := fun a b hab => by dsimp only; gcongr
  have h_aeval_in_o : Monotone fun x : ℝ≥0 => 10 * min (1 / 2 * x) (1 / 10) := fun a b hab => by dsimp only; gcongr
  have monotone_fn : Monotone fun x : ℝ≥0 => 1 / 2 * (min (1 / 2 * x) (1 / 10) + 10 * min (1 / 2 * x) (1 / 10)) :=
    fun a b hab => by dsimp only; gcongr
  have A_j_is_valid_bound : (1 / 2 * 1 : ℝ≥0) ≤ 1 := nn (by norm_num)
  have bM : min (1 / 2 * 1 : ℝ≥0) (1 / 10) ≤ 1 := le_trans (min_le_right _ _) (nn (by norm_num))
  have weight_function_for_triple : (1 / 2 * 1 - 1 / 10 : ℝ≥0) ≤ 1 := le_trans tsub_le_self A_j_is_valid_bound
  have half_le_one : (1 / 2 * (1 / 2 * 1) : ℝ≥0) ≤ 1 := nn (by norm_num)
  have log_bound_height_and_lattice_definitions : (1 / 2 * (1 / 2 * 1 + min (1 / 2 * 1) (1 / 10)) : ℝ≥0) ≤ 1 :=
    le_trans (by gcongr <;> exact min_le_right _ _) (nn (by norm_num : ((1 / 2 * (1 / 2 * 1 + 1 / 10) : ℝ≥0) : ℝ) ≤ 1))
  have h_expr_le_one : (1 / 2 * (1 / 2 * 1 + (1 / 2 * 1 - 1 / 10)) : ℝ≥0) ≤ 1 :=
    le_trans (by gcongr <;> exact tsub_le_self) (nn (by norm_num : ((1 / 2 * (1 / 2 * 1 + 1 / 2 * 1) : ℝ≥0) : ℝ) ≤ 1))
  have h_half_bound : (1 / 2 * (1 + 1 / 2 * 1) : ℝ≥0) ≤ 1 := nn (by norm_num)
  have unit_submodule_one : (10 * min (1 / 2 * 1) (1 / 10) : ℝ≥0) ≤ 1 :=
    le_trans (by gcongr <;> exact min_le_right _ _) (nn (by norm_num : ((10 * (1 / 10) : ℝ≥0) : ℝ) ≤ 1))
  have half_min_bound : (1 / 2 * (min (1 / 2 * 1) (1 / 10) + 10 * min (1 / 2 * 1) (1 / 10)) : ℝ≥0) ≤ 1 :=
    le_trans (by gcongr <;> exact min_le_right _ _)
      (nn (by norm_num : ((1 / 2 * (1 / 10 + 10 * (1 / 10)) : ℝ≥0) : ℝ) ≤ 1))
  choose ζ₁ hζ₁ using fun α : σ₀ × Fin (r + 1) =>
    (lead_coefficient_criterion_for_group_membership α.2 _ rfl mem_span_singleton_iff_dvd (le_refl _) q₁ h_le_mul_pow log_q_le_theta :
      ∃ ζ : structure_with_cell_distance_bound w sc q₁ ((exponential_decay_weight r η k₀ α.2).iterative_join h η), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ)
  choose choose_witness_2 root_in_integral_closure using fun α : σ₀ × Fin (r + 1) =>
    (lead_coefficient_criterion_for_group_membership α.2 _ (by simp) A_j_le_F A_j_is_valid_bound q₁ h_le_mul_pow log_q_le_theta :
      ∃ ζ : structure_with_cell_distance_bound w sc q₁ ((1 / 2 : ℝ≥0) • (exponential_decay_weight r η k₀ α.2).iterative_join h η), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ)
  choose h_choose_exists chosen_witness_2 using fun α : σ₀ × Fin (r + 1) =>
    (lead_coefficient_criterion_for_group_membership α.2 _ (by simp) h_monotone_2 h_half_bound q₁ h_le_mul_pow log_q_le_theta :
      ∃ ζ : structure_with_cell_distance_bound w sc q₁ ((1 / 2 : ℝ≥0) • ((exponential_decay_weight r η k₀ α.2).iterative_join h η +
        (1 / 2 : ℝ≥0) • (exponential_decay_weight r η k₀ α.2).iterative_join h η)), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ)
  choose h_prim h_extra_hypothesis_5 using fun α : σ₀ × Fin (r + 1) =>
    (lead_coefficient_criterion_for_group_membership α.2 _ (by simp) mM bM q₁ h_le_mul_pow log_q_le_theta :
      ∃ ζ : structure_with_cell_distance_bound w sc q₁ (fun m μ => min (((1 / 2 : ℝ≥0) • (exponential_decay_weight r η k₀ α.2).iterative_join h η) m μ) (1 / 10 : ℝ≥0)),
        zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ)
  choose choice_fn zeta_in_lie_algebra using fun α : σ₀ × Fin (r + 1) =>
    (lead_coefficient_criterion_for_group_membership α.2 _ (by simp) nonconstant_ideal weight_function_for_triple q₁' h2' log_q_le_sc :
      ∃ ζ : structure_with_cell_distance_bound w sc q₁' (fun m μ => ((1 / 2 : ℝ≥0) • (exponential_decay_weight r η k₀ α.2).iterative_join h η) m μ - (1 / 10 : ℝ≥0)),
        zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ)
  choose h_choose_8 h_choice_5 using fun α : σ₀ × Fin (r + 1) =>
    (lead_coefficient_criterion_for_group_membership α.2 _ (by simp) nonconstant_ideal weight_function_for_triple q₁ h_le_mul_pow log_q_le_theta :
      ∃ ζ : structure_with_cell_distance_bound w sc q₁ (fun m μ => ((1 / 2 : ℝ≥0) • (exponential_decay_weight r η k₀ α.2).iterative_join h η) m μ - (1 / 10 : ℝ≥0)),
        zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ)
  choose h_choice_fn_2 choice_snd using fun α : σ₀ × Fin (r + 1) =>
    (lead_coefficient_criterion_for_group_membership α.2 _ (by simp) h_monotone_6 half_le_one q₁ h_le_mul_pow log_q_le_theta :
      ∃ ζ : structure_with_cell_distance_bound w sc q₁ ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (exponential_decay_weight r η k₀ α.2).iterative_join h η)), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ)
  choose h_choice_10 h_chosen_2 using fun α : σ₀ × Fin (r + 1) =>
    (lead_coefficient_criterion_for_group_membership α.2 _ (by simp) power_of_four_bound log_bound_height_and_lattice_definitions q₁ h_le_mul_pow log_q_le_theta :
      ∃ ζ : structure_with_cell_distance_bound w sc q₁ ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (exponential_decay_weight r η k₀ α.2).iterative_join h η +
        fun m μ => min (((1 / 2 : ℝ≥0) • (exponential_decay_weight r η k₀ α.2).iterative_join h η) m μ) (1 / 10 : ℝ≥0))), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ)
  choose h_choice_fn chosen_function using fun α : σ₀ × Fin (r + 1) =>
    (lead_coefficient_criterion_for_group_membership α.2 _ (by simp) h_monotone_fn h_expr_le_one q₁ h_le_mul_pow log_q_le_theta :
      ∃ ζ : structure_with_cell_distance_bound w sc q₁ ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (exponential_decay_weight r η k₀ α.2).iterative_join h η +
        fun m μ => ((1 / 2 : ℝ≥0) • (exponential_decay_weight r η k₀ α.2).iterative_join h η) m μ - (1 / 10 : ℝ≥0))), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ)
  choose h_chosen h_choice using fun α : σ₀ × Fin (r + 1) =>
    (lead_coefficient_criterion_for_group_membership α.2 _ (by simp) monotone_fn half_min_bound q₁ h_le_mul_pow log_q_le_theta :
      ∃ ζ : structure_with_cell_distance_bound w sc q₁ ((1 / 2 : ℝ≥0) •
        ((fun m μ => min (((1 / 2 : ℝ≥0) • (exponential_decay_weight r η k₀ α.2).iterative_join h η) m μ) (1 / 10 : ℝ≥0)) +
          (10 : ℝ≥0) • fun m μ => min (((1 / 2 : ℝ≥0) • (exponential_decay_weight r η k₀ α.2).iterative_join h η) m μ) (1 / 10 : ℝ≥0))),
        zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ)
  have automorphic_form_level_and_invariance := fun α : σ₀ × Fin (r + 1) =>
    (h_mono_ineq α.2 _ rfl mem_span_singleton_iff_dvd (le_refl _) q h_q_leq h_log_inverse_eq : Nonempty (w.field_sieve_data sc q ((exponential_decay_weight r η k₀ α.2).iterative_join h η)))
  have wrapped_auxiliary_combination := fun α : σ₀ × Fin (r + 1) =>
    (h_mono_ineq α.2 _ (by simp) A_j_le_F A_j_is_valid_bound q h_q_leq h_log_inverse_eq :
      Nonempty (w.field_sieve_data sc q ((1 / 2 : ℝ≥0) • (exponential_decay_weight r η k₀ α.2).iterative_join h η)))
  have pairwise_fn := fun α : σ₀ × Fin (r + 1) =>
    (h_mono_ineq α.2 _ (by simp) h_monotone_2 h_half_bound q h_q_leq h_log_inverse_eq :
      Nonempty (w.field_sieve_data sc q ((1 / 2 : ℝ≥0) • ((exponential_decay_weight r η k₀ α.2).iterative_join h η +
        (1 / 2 : ℝ≥0) • (exponential_decay_weight r η k₀ α.2).iterative_join h η))))
  have alpha_fun := fun α : σ₀ × Fin (r + 1) =>
    (h_mono_ineq α.2 _ (by simp) mM bM q h_q_leq h_log_inverse_eq :
      Nonempty (w.field_sieve_data sc q (fun m μ => min (((1 / 2 : ℝ≥0) • (exponential_decay_weight r η k₀ α.2).iterative_join h η) m μ) (1 / 10 : ℝ≥0))))
  have alpha_def := fun α : σ₀ × Fin (r + 1) =>
    (h_mono_ineq α.2 _ (by simp) mM bM Q₂ h_q1_bound_2 h_log_split :
      Nonempty (w.field_sieve_data sc Q₂ (fun m μ => min (((1 / 2 : ℝ≥0) • (exponential_decay_weight r η k₀ α.2).iterative_join h η) m μ) (1 / 10 : ℝ≥0))))
  have FS := fun α : σ₀ × Fin (r + 1) =>
    (h_mono_ineq α.2 _ (by simp) nonconstant_ideal weight_function_for_triple q h_q_leq h_log_inverse_eq :
      Nonempty (w.field_sieve_data sc q (fun m μ => ((1 / 2 : ℝ≥0) • (exponential_decay_weight r η k₀ α.2).iterative_join h η) m μ - (1 / 10 : ℝ≥0))))
  have h_alpha_fun := fun α : σ₀ × Fin (r + 1) =>
    (h_mono_ineq α.2 _ (by simp) h_monotone_6 half_le_one q h_q_leq h_log_inverse_eq :
      Nonempty (w.field_sieve_data sc q ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (exponential_decay_weight r η k₀ α.2).iterative_join h η))))
  have h_alpha_map_2 := fun α : σ₀ × Fin (r + 1) =>
    (h_mono_ineq α.2 _ (by simp) power_of_four_bound log_bound_height_and_lattice_definitions q h_q_leq h_log_inverse_eq :
      Nonempty (w.field_sieve_data sc q ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (exponential_decay_weight r η k₀ α.2).iterative_join h η +
        fun m μ => min (((1 / 2 : ℝ≥0) • (exponential_decay_weight r η k₀ α.2).iterative_join h η) m μ) (1 / 10 : ℝ≥0)))))
  have h_sigma_map_2 := fun α : σ₀ × Fin (r + 1) =>
    (h_mono_ineq α.2 _ (by simp) h_monotone_fn h_expr_le_one q h_q_leq h_log_inverse_eq :
      Nonempty (w.field_sieve_data sc q ((1 / 2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • (exponential_decay_weight r η k₀ α.2).iterative_join h η +
        fun m μ => ((1 / 2 : ℝ≥0) • (exponential_decay_weight r η k₀ α.2).iterative_join h η) m μ - (1 / 10 : ℝ≥0)))))
  have group_action_lie_algebra := fun α : σ₀ × Fin (r + 1) =>
    (h_mono_ineq α.2 _ (by simp) h_aeval_in_o unit_submodule_one q h_q_leq h_log_inverse_eq :
      Nonempty (w.field_sieve_data sc q ((10 : ℝ≥0) •
        fun m μ => min (((1 / 2 : ℝ≥0) • (exponential_decay_weight r η k₀ α.2).iterative_join h η) m μ) (1 / 10 : ℝ≥0))))
  have h_alpha_map := fun α : σ₀ × Fin (r + 1) =>
    (h_mono_ineq α.2 _ (by simp) monotone_fn half_min_bound q h_q_leq h_log_inverse_eq :
      Nonempty (w.field_sieve_data sc q ((1 / 2 : ℝ≥0) •
        ((fun m μ => min (((1 / 2 : ℝ≥0) • (exponential_decay_weight r η k₀ α.2).iterative_join h η) m μ) (1 / 10 : ℝ≥0)) +
          (10 : ℝ≥0) • fun m μ => min (((1 / 2 : ℝ≥0) • (exponential_decay_weight r η k₀ α.2).iterative_join h η) m μ) (1 / 10 : ℝ≥0)))))
  have L1 := Y.upper ζ₁ hζ₁
  have h_le_zmod_shift : Le zmod_shift_add Y.y (approximation_data_field_sieve_construction.smul (1 / 2) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ₁ α).toapproximation_data_field_sieve_construction))
      (δ₁ * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) :=
    ⟨L1.1, fun A X h_mul_le_16 => by simpa only [transport_and_filter_properties.add_zero_left_identity_Y] using L1.2 A X h_mul_le_16⟩
  have N2 := transport_and_filter_properties.smul_pair_proximity (1 / 2) (F := fun α => (ζ₁ α).toapproximation_data_field_sieve_construction) (G := fun α => (choose_witness_2 α).toapproximation_data_field_sieve_construction)
    (fun α => zmod_equidistribution_main.convex_combination_bound_zmod_equidistribution_main (1 / 2) (Q := q) H.q1_t_pow_le_q h_log_inverse_eq hT (automorphic_form_level_and_invariance α).some (wrapped_auxiliary_combination α).some (pairwise_fn α).some (chosen_witness_2 α)
      (hζ₁ α) (root_in_integral_closure α))
  have L2 := le_approximate_triangle_y h_le_zmod_shift N2
  have pade_approximation_main := zmod_equidistribution_main.leq_scaled_projection_error_bound (q' := fun _ => q₁) (q₁ := fun _ => q₁) (q₁' := fun _ => q₁') (1 / 10) Y.y
    (approximation_data_field_sieve_construction.iInf_mem_x fun α => (choose_witness_2 α).toapproximation_data_field_sieve_construction) L2 Y.mod hT hσ (fun _ => H.q1_t_pow_le_q) (fun _ => h_coeff_eq_5) (fun _ => h_coeff_eq_5)
  have h_siegel_exists : (sc.T)⁻¹ ≤ ((1 / 10 : ℝ≥0) : ℝ) := by
    have : (sc.T)⁻¹ ≤ (1 / 10 : ℝ) := by
      rw [inv_le_comm₀ h_t_pos_2 (by norm_num)]
      norm_num
      linarith
    exact_mod_cast this
  have h_theta_le_bound_2 : (1 / 10 : ℝ≥0) ≤ 1 := nn (by norm_num)
  have ideal_power_membership := zmod_equidistribution_main.main_bound_finite_product (q := fun _ : σ₀ × Fin (r + 1) => q₁) (q' := fun _ => q₁') (Q := fun _ => q)
    (a := fun α => (1 / 2 : ℝ≥0) • (exponential_decay_weight r η k₀ α.2).iterative_join h η) (θ := 1 / 10) h_siegel_exists h_theta_le_bound_2 hT hσ
    choose_witness_2 h_prim choice_fn h_choose_8 root_in_integral_closure h_extra_hypothesis_5 zeta_in_lie_algebra h_choice_5 h_choice_fn_2 h_choice_10 h_choice_fn choice_snd h_chosen_2 chosen_function (fun _ => h_g3_fixed) (fun _ => H.q1_t_pow_le_q)
    (fun _ => h_log_inverse_eq) (fun α => ⟨wrapped_auxiliary_combination α, alpha_fun α, FS α⟩) (fun α => ⟨h_alpha_fun α, h_alpha_map_2 α, h_sigma_map_2 α⟩) (fun _ => Q₂)
    (fun _ => hQ₂) (fun _ => h_log_split) alpha_def
  have analytic_coordinate_subalgebra := le_approximate_triangle_y pade_approximation_main ideal_power_membership
  have gram_matrix_determinant := smul_le_mono analytic_coordinate_subalgebra 10
  have monoid_inequality_bound : ∀ α : σ₀ × Fin (r + 1), (op_a r η k₀ α.2).iterative_join h η =
      (10 : ℝ≥0) • fun m μ => min (((1 / 2 : ℝ≥0) • (exponential_decay_weight r η k₀ α.2).iterative_join h η) m μ) (1 / 10 : ℝ≥0) := by
    intro α
    rw [eta_function_decomposition r H.h_r_ge_one_2 η k₀ α.2]
    exact transport_and_filter_properties.commute_with_transform _ (fun x => 10 * min (1 / 2 * x) (1 / 10)) (by simp) h η
  have ideal_map_homogeneous_saturation := transport_and_filter_properties.smul_pair_proximity (10 : ℝ≥0) (F := fun α => (h_prim α).toapproximation_data_field_sieve_construction)
    (G := fun α => (transport_and_filter_properties.transport_along_function_equality (monoid_inequality_bound α) (h_27 α)).toapproximation_data_field_sieve_construction)
    (fun α => zmod_equidistribution_main.convex_combination_bound_zmod_equidistribution_main 10 (Q := q) H.q1_t_pow_le_q h_log_inverse_eq hT (alpha_fun α).some (group_action_lie_algebra α).some (h_alpha_map α).some (h_choice α) (h_extra_hypothesis_5 α)
      (transport_and_filter_properties.congr_preserves_property_under_eq (monoid_inequality_bound α) (cost_bound_hypothesis α)))
  have field_extension_approximation := le_approximate_triangle_y gram_matrix_determinant ideal_map_homogeneous_saturation
  have hpi : (approximation_data_field_sieve_construction.iInf_mem_x fun α => (transport_and_filter_properties.transport_along_function_equality (monoid_inequality_bound α) (h_27 α)).toapproximation_data_field_sieve_construction) = approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_27 α).toapproximation_data_field_sieve_construction :=
    congrArg approximation_data_field_sieve_construction.iInf_mem_x (funext fun α => transport_and_filter_properties.transport_preserves_underlying_data (monoid_inequality_bound α) (h_27 α))
  rw [hpi] at field_extension_approximation
  refine le_monotone_in_delta field_extension_approximation ?_
  haveI : Nonempty (σ₀ × Fin (r + 1)) := by
    haveI := H.nonempty
    infer_instance
  have hs : (1 : ℝ) ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
  have h_tail_sum_nonneg : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 2 := Real.rpow_nonneg valuation_subring_integral _
  have h_tail_sum_nonneg_6 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := Real.rpow_nonneg valuation_subring_integral _
  have tail_sum_le : zmod_equidistribution_main.sieve_decay_power sc 2 ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_finrank_bound_4 : (1000 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 27 - (1 / 3) ^ 9) := by
    have a1 : Θ ^ 2 ≤ Θ ^ 20 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
    have a2 : (1000 : ℝ) ≤ Θ ^ 20 := by nlinarith
    exact le_trans a2 (le_trans h_pow_bound_12 (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)))
  have h_sum_bound_3 : 1000 * zmod_equidistribution_main.sieve_decay_power sc 3 ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 9)) = sc.T ^ (-((1 / 3 : ℝ) ^ 3)) * sc.T ^ ((1 : ℝ) / 27 - (1 / 3) ^ 9) := by
      rw [← Real.rpow_add h_t_pos_2]
      norm_num
    rw [hsplit, mul_comm (1000 : ℝ)]
    exact mul_le_mul_of_nonneg_left h_finrank_bound_4 (Real.rpow_nonneg valuation_subring_integral _)
  have cost_structure_3 : 0 ≤ cost_structure := by rw [H.cost_structure_2]; exact Real.rpow_nonneg valuation_subring_integral _
  have h_smooth_pullback : cost_structure ≤ sc.T ^ 2 := by
    rw [H.cost_structure_2]
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
      _ ≤ sc.T ^ 2 := le_self_pow₀ analytic_approx (by norm_num)
  have h_nonneg_expression : sqrt_three_tau_power_plus_tau_h ((sc.T ^ 9)⁻¹) cost_structure ≤ 2 * (sc.T ^ 2)⁻¹ :=
    box_coordinate_decomposition.bound_by_inv_T_sq_box_coordinate_decomposition_3 h_sc_lower_bound (by positivity) le_rfl cost_structure_3 h_smooth_pullback
  have h_log_cubed_nonneg : 0 ≤ sqrt_three_tau_power_plus_tau_h ((sc.T ^ 9)⁻¹) cost_structure := Real.sqrt_nonneg _
  have h_trivial_implies_inclusion : h_cost ≤ sc.T := by
    refine le_trans H.le_t_pow ?_
    calc sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_three_over_s : sc.T⁻¹ ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hκ : h_cost * sqrt_three_tau_power_plus_tau_h ((sc.T ^ 9)⁻¹) cost_structure ≤ 2 * zmod_equidistribution_main.sieve_decay_power sc 3 := by
    calc h_cost * sqrt_three_tau_power_plus_tau_h ((sc.T ^ 9)⁻¹) cost_structure ≤ sc.T * (2 * (sc.T ^ 2)⁻¹) := mul_le_mul h_trivial_implies_inclusion h_nonneg_expression h_log_cubed_nonneg valuation_subring_integral
      _ = 2 * sc.T⁻¹ := by field_simp
      _ ≤ 2 * zmod_equidistribution_main.sieve_decay_power sc 3 := by linarith
  rw [transport_and_filter_properties.sqrt_sum_const (by positivity), transport_and_filter_properties.sqrt_sum_const (by positivity)]
  set s := Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))
  have f1 : em ≤ em * s := le_mul_of_one_le_right H.h_em_nonneg hs
  have f2 : zmod_equidistribution_main.sieve_decay_power sc 3 ≤ zmod_equidistribution_main.sieve_decay_power sc 3 * s := le_mul_of_one_le_right h_tail_sum_nonneg_6 hs
  have swap_first_second_components : zmod_equidistribution_main.sieve_decay_power sc 2 * s ≤ zmod_equidistribution_main.sieve_decay_power sc 3 * s := mul_le_mul_of_nonneg_right tail_sum_le (by linarith)
  have pair_four_eq_and : 1000 * zmod_equidistribution_main.sieve_decay_power sc 3 * s ≤ zmod_equidistribution_main.sieve_decay_power sc 9 * s := mul_le_mul_of_nonneg_right h_sum_bound_3 (by linarith)
  have pair_five_eq_ex : 0 ≤ δ₁ * s := mul_nonneg H.delta_nonneg_3 (by linarith)
  push_cast
  nlinarith
end spectral_character_approximation.sieve_construction_estimates.main_existence_framework_2
