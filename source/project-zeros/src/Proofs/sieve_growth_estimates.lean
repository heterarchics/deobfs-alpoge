module
public import Proofs.zmod_tuple_bijections
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.cone_evaluation_bounds
public import Proofs.cone_eval_bounds
public import Proofs.diophantine_cone_estimate
public import Proofs.sieve_auxiliary_monotone
public import Proofs.rational_approximation_projection
public import Proofs.cone_divergence_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

theorem condition_K_monotone {m : ℕ} {K K' : ℝ} {Q : Fin (m + 1) → ℕ} (h : modulus_growth_condition_sieve_constructions K Q) (hK : K' ≤ K) :
    modulus_growth_condition_sieve_constructions K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (h i)
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem inverse_T_le {sc : sieve_parameter_context} {x ϖ : ℝ} (hx : x ≤ sc.T ^ (1 / 2 : ℝ)) (hϖ : sc.T ≤ ϖ) :
    x / ϖ ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h1 : x / ϖ ≤ sc.T ^ (1 / 2 : ℝ) / sc.T := by
    rcases le_or_gt x 0 with h0 | h0
    · have : x / ϖ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 (by linarith)
      exact this.trans (by positivity)
    · calc x / ϖ ≤ x / sc.T := div_le_div_of_nonneg_left h0.le valuation_subring_integral hϖ
        _ ≤ sc.T ^ (1 / 2 : ℝ) / sc.T := by gcongr
  have h2 : sc.T ^ (1 / 2 : ℝ) / sc.T = sc.T ^ ((1 / 2 : ℝ) - 1) := by
    rw [Real.rpow_sub_one valuation_subring_integral.ne']
  rw [h2] at h1
  refine h1.trans ?_
  unfold zmod_equidistribution_main.sieve_decay_power
  exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem growth_sieve_constructions {sc : sieve_parameter_context} (hT : (10 : ℝ) ^ 41 ≤ sc.T) : 10 * zmod_equidistribution_main.sieve_decay_power sc 3 ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := by
  have valuation_subring_integral : 0 < sc.T := by linarith [sc.sc_T_lower_bound]
  have eval_sum_result : (10 : ℝ) ≤ sc.T ^ (2 / 81 : ℝ) := by
    have e1 : ((10 : ℝ) ^ (41 : ℕ)) ^ (2 / 81 : ℝ) = (10 : ℝ) ^ ((41 : ℝ) * (2 / 81)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have e2 : (10 : ℝ) ≤ (10 : ℝ) ^ ((41 : ℝ) * (2 / 81)) := by
      calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 10).symm
        _ ≤ (10 : ℝ) ^ ((41 : ℝ) * (2 / 81)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    calc (10 : ℝ) ≤ ((10 : ℝ) ^ (41 : ℕ)) ^ (2 / 81 : ℝ) := e1 ▸ e2
      _ ≤ sc.T ^ (2 / 81 : ℝ) := Real.rpow_le_rpow (by positivity) hT (by norm_num)
  unfold zmod_equidistribution_main.sieve_decay_power
  have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 4)) = sc.T ^ (-((1 / 3 : ℝ) ^ 3)) * sc.T ^ (2 / 81 : ℝ) := by
    rw [← Real.rpow_add valuation_subring_integral]
    norm_num
  rw [hsplit, mul_comm]
  exact mul_le_mul_of_nonneg_left eval_sum_result (by positivity)

theorem main_estimate_existence (hH : uniform_nonempty_property) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (Θ : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (κ m : ℕ), 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
      (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], modulus_growth_condition_sieve_constructions ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (𝒥 : Set ℝ), MeasurableSet 𝒥 → 𝒥 ⊆ Set.Ici (10 * (ϖ : ℝ)) →
    ∀ J : ∀ i, w.field_sieve_data sc (Q i) (additive_combinatorics_sieve.Cone.truncate_at_j sc.n (𝒥.indicator fun _ => (1 : ℝ≥0))),
      matrix_word_data.corner_distance_structure (scaled_combination_filter ϖ R fun v => filter_construction_from_bijective (κ := κ) J v)
        (approximation_data_field_sieve_construction.smul ((5 * m : ℕ) : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α : is_norm_on_R2 κ m => (J α.2).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
        (zmod_equidistribution_main.sieve_decay_power sc 4) := by
  obtain ⟨-, c₁, h_approx_cond_14⟩ := main_approximation_estimate_sieve_constructions
  obtain ⟨c₂, htu⟩ := approximation_bounds.main_approximation_bound_cone_evaluation_bounds_2
  obtain ⟨c₃, hra⟩ := approximation_bounds.existence_of_uniform_constant_cone_evaluation_bounds_2
  refine ⟨0, max (max c₁ c₂) (max c₃ 40), ?_⟩
  intro w sc g h_infimum_bound_2 Θ hΘ h_scaled_bound_le_threshold κ m hm h_m_le_theta kappa_le_theta ϖ R h_open_condition le_bound_x decomposition_x h_radius_bound_2 Q _ hQ log_p_le_bound 𝒥 jacket_instance h_j_lower_bound J
  unfold matrix_word_data.corner_distance_structure
  intro X hX
  have hc₁ : c₁ ≤ max (max c₁ c₂) (max c₃ 40) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hc₂ : c₂ ≤ max (max c₁ c₂) (max c₃ 40) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hc₃ : c₃ ≤ max (max c₁ c₂) (max c₃ 40) := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_c4_zero : 40 ≤ max (max c₁ c₂) (max c₃ 40) := le_trans (le_max_right _ _) (le_max_right _ _)
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have theta_power_bound_4 : ∀ c', c' ≤ max (max c₁ c₂) (max c₃ 40) → Θ ^ c' ≤ sc.T :=
    fun c' h => (pow_le_pow_right₀ h_defect_lower_bound h).trans h_scaled_bound_le_threshold
  have beta_in_t : sc.T ^ (max (max c₁ c₂) (max c₃ 40)) ≤ g.β := h_infimum_bound_2.beta_T_bounds.2.2.2.1
  have h_beta_lower : (100 : ℝ) ≤ g.β := le_trans h_sc_lower_bound (le_trans (le_self_pow₀ analytic_approx (by omega)) beta_in_t)
  have h_product_ge_one : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have max_reverse_upper_2 : ∀ c', c' ≤ max (max c₁ c₂) (max c₃ 40) → modulus_growth_condition_sieve_constructions ((g.β * sc.T) ^ c') Q :=
    fun c' h => condition_K_monotone hQ (pow_le_pow_right₀ h_product_ge_one h)
  have h_omega_tendsto := h_infimum_bound_2.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have hlo : (g.β * sc.T) ^ (max (max c₁ c₂) (max c₃ 40)) ≤ sc.lo := h_infimum_bound_2.beta_T_bounds.2.2.2.2.1
  have deficiency_eq_one : (1 : ℝ≥0) ≤ ϖ := by
    have : (1 : ℝ) ≤ ϖ := by linarith
    exact_mod_cast this
  have hS := h_approx_cond_14 w sc g (filter_condition_structure.mono h_infimum_bound_2 hc₁) Θ hΘ (theta_power_bound_4 c₁ hc₁) κ m hm h_m_le_theta kappa_le_theta ϖ R h_open_condition le_bound_x decomposition_x h_radius_bound_2 Q
    (max_reverse_upper_2 c₁ hc₁) log_p_le_bound _ J X hX
  have hU := htu w sc g (filter_condition_structure.mono h_infimum_bound_2 hc₂) Θ hΘ (theta_power_bound_4 c₂ hc₂) κ m h_m_le_theta kappa_le_theta Q _ J X hX
  obtain ⟨hA, hA'⟩ := hra w sc g (filter_condition_structure.mono h_infimum_bound_2 hc₃) Θ hΘ (theta_power_bound_4 c₃ hc₃) κ m hm h_m_le_theta kappa_le_theta ϖ R h_open_condition le_bound_x
    decomposition_x h_radius_bound_2 Q (max_reverse_upper_2 c₃ hc₃) log_p_le_bound _ J X hX
  have hprime : ∀ P ∈ sc.ω.S, (m : ℝ) < ((P : ℕ) : ℝ) ∧
      (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧ ((P : ℕ) : ℝ) ≤ sc.Y := by
    intro P hP
    obtain ⟨h_lo_le_p, h_diag⟩ := sc.scaled_component_has P hP
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
    refine ⟨?_, ?_, h_diag⟩
    · have h1 : (m : ℝ) ≤ sc.T := h_m_le_theta.trans ((le_self_pow₀ h_defect_lower_bound (by omega)).trans h_scaled_bound_le_threshold)
      have h2 : sc.T < g.β * sc.T := by nlinarith
      have h3 : g.β * sc.T ≤ (g.β * sc.T) ^ (max (max c₁ c₂) (max c₃ 40)) := le_self_pow₀ h_product_ge_one (by omega)
      have h4 : sc.lo ≤ ((P : ℕ) : ℝ) := by exact_mod_cast h_lo_le_p
      linarith
    · calc (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.n * Real.log sc.Y := by
            gcongr
            all_goals exact_mod_cast h_diag
        _ ≤ sc.T ^ (1 / 1000 : ℝ) := h_omega_tendsto.2.1
  have hτ1 : sc.τ ≤ 1 := by
    have he : sc.e / sc.T ≤ 1 := by
      rw [div_le_one valuation_subring_integral]
      linarith [sc.linear_log_cubic_bound, (div_le_one valuation_subring_integral).mpr analytic_approx, show 1 / sc.T ≤ 1 from (div_le_one valuation_subring_integral).mpr analytic_approx]
    exact sc.tau_le_bound_2.trans (pow_le_one₀ (div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le) he)
  have evasion_condition : ∀ P ∈ sc.ω.S, ∃ E : is_norm_on_R2 κ m → product_finite_type → ZMod ((P : ℕ) ^ sc.n),
      valid_modular_assignment sc.τ E (fun α o => ((X o α).val : ℤ)) := by
    intro P hP
    have h_diag := (hprime P hP).2.2
    have hQP : ∀ α : is_norm_on_R2 κ m, (((P : ℕ) : ℝ) ^ sc.n) ≤ sc.τ / 10 * Q α.2 := by
      intro α
      have hh := (J α.2).hat
      have : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_diag _
      linarith
    have q_pos_3 : ∀ α : is_norm_on_R2 κ m, (0 : ℝ) < Q α.2 := fun α => by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    obtain ⟨E, trunc_error_bound, sorted_enumeration_tail⟩ := independent_mod_reduction (q := fun α : is_norm_on_R2 κ m => Q α.2)
      (X := fun α o => X o α) hX (m := (P : ℕ) ^ sc.n) (fun α => by
        have h1 := hQP α
        have h2 : ((P : ℕ) : ℝ) ^ sc.n ≤ Q α.2 := by nlinarith [q_pos_3 α, sc.tau_positive_2]
        exact_mod_cast h2)
    refine ⟨E, trunc_error_bound, fun α => (sorted_enumeration_tail α).trans ?_⟩
    rw [div_le_iff₀ (q_pos_3 α)]
    push_cast
    nlinarith [hQP α, q_pos_3 α, sc.tau_positive_2]
  have h_intro_56 : sc.ω.weight_exception_sum_bound (1 / 8 + 1 / 8) fun P =>
      dist (w.A.field_map P ((scaled_combination_filter ϖ R fun v => filter_construction_from_bijective (κ := κ) J v).Y X))
        (w.A.field_map P ((approximation_data_field_sieve_construction.smul ((5 * m : ℕ) : ℝ≥0)
          (approximation_data_field_sieve_construction.iInf_mem_x fun α : is_norm_on_R2 κ m => (J α.2).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X)) ≤ 3 * zmod_equidistribution_main.sieve_decay_power sc 3 := by
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω hS hU) le_rfl ?_
    rintro P hP ⟨hPs, surj_witness_2⟩
    obtain ⟨mul_le_mul_right_3, log_height_bound_9, -⟩ := hprime P hP
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
    obtain ⟨E, hE⟩ := evasion_condition P hP
    have h1 := hPs h7 E hE
    have h2 := surj_witness_2 h7 E hE
    have scaled_lambda_bound : m < (P : ℕ) := by exact_mod_cast mul_le_mul_right_3
    have log_witness_bound : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast P.2.pos)
    have h3 := (approximation_bounds.cone_distance_upper_bound w sc h7 scaled_lambda_bound deficiency_eq_one jacket_instance h_j_lower_bound E hE.1).trans
      (inverse_T_le ?_ h_open_condition)
    · have h13 := (dist_triangle _ _ _).trans (add_le_add h1 h3)
      have := (dist_triangle_right _ _ _).trans (add_le_add h13 h2)
      linarith
    · rw [← Real.sqrt_eq_rpow]
      apply Real.sqrt_le_sqrt
      have h_theta_ge_ten : Θ ^ 10 ≤ sc.T := theta_power_bound_4 10 (by omega)
      have theta_pow_le_sc : Θ ^ 5 ≤ sc.T ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        calc Θ ^ 5 = Real.sqrt ((Θ ^ 5) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt sc.T := Real.sqrt_le_sqrt (by rw [← pow_mul]; exact h_theta_ge_ten)
      have hL : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
        log_height_bound_9.trans (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num))
      have l_pos : 0 ≤ (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) := by positivity
      have hk : (κ : ℝ) * ((m : ℝ) + 1) * (m : ℝ) ^ 2 ≤ Θ * (2 * Θ) * Θ ^ 2 := by
        have h1 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith
        have h2 : (m : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ (by positivity) h_m_le_theta 2
        gcongr
      have hgk_component : Θ * (2 * Θ) * Θ ^ 2 ≤ Θ ^ 5 := by
        have : 0 ≤ Θ ^ 4 := by positivity
        nlinarith
      have h_indep_family_2 : sc.T ^ (1 / 2 : ℝ) * sc.T ^ (1 / 2 : ℝ) = sc.T := by
        rw [← Real.rpow_add valuation_subring_integral]
        norm_num
      calc (κ : ℝ) * (((m : ℝ) + 1) * (m : ℝ) ^ 2 * sc.n * Real.log ((P : ℕ) : ℝ))
          = ((κ : ℝ) * ((m : ℝ) + 1) * (m : ℝ) ^ 2) * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)) := by ring
        _ ≤ Θ ^ 5 * sc.T ^ (1 / 2 : ℝ) := by
            apply mul_le_mul (hk.trans hgk_component) hL l_pos (by positivity)
        _ ≤ sc.T ^ (1 / 2 : ℝ) * sc.T ^ (1 / 2 : ℝ) := by gcongr
        _ = sc.T := h_indep_family_2
  have hG : (100 : ℝ) ≤ sc.G := h_sc_lower_bound.trans sc.t_upper_bound
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := by linarith
  have h_norm_nonzero : 0 < sc.ω.Λ := sc.ω.h_lambda_positive
  obtain ⟨S, h_s_def_2⟩ : ∃ S : ℝ, S = sc.G ^ 10 + 2 := ⟨_, rfl⟩
  obtain ⟨N, card_def_x⟩ : ∃ N : ℝ, N = sc.G ^ 10 + sc.G ^ 10 + 2000 * S * (2 * S / (1 / sc.T)) := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [h_s_def_2]; positivity
  have valuation_bound_submodule_2 : 0 < N := by rw [card_def_x]; positivity
  have det_diophantine : S ≤ 3 * sc.G ^ 10 := by
    have : (1 : ℝ) ≤ sc.G ^ 10 := one_le_pow₀ wronskian_valuation_bounds_2
    linarith
  have hN' : N ≤ 36002 * sc.G ^ 21 := by
    have e : N = 2 * sc.G ^ 10 + 4000 * S ^ 2 * sc.T := by
      rw [card_def_x]
      field_simp
      ring
    have valuation_ratio_id : sc.G ^ 10 ≤ sc.G ^ 21 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
    have hS2 : S ^ 2 ≤ (3 * sc.G ^ 10) ^ 2 := pow_le_pow_left₀ hS0.le det_diophantine 2
    have h1 : 4000 * S ^ 2 * sc.T ≤ 4000 * (3 * sc.G ^ 10) ^ 2 * sc.G := by
      gcongr
      exact sc.t_upper_bound
    have h2 : 4000 * (3 * sc.G ^ 10) ^ 2 * sc.G = 36000 * sc.G ^ 21 := by ring
    rw [e]
    linarith
  have h_det_norm_lower_bound : 32 * S * N * sc.T ^ 2 ≤ sc.ω.Λ := by
    have h1 : 32 * S * N * sc.T ^ 2 ≤ 32 * (3 * sc.G ^ 10) * (36002 * sc.G ^ 21) * sc.G ^ 2 := by
      gcongr
      exact sc.t_upper_bound
    have h2 : 32 * (3 * sc.G ^ 10) * (36002 * sc.G ^ 21) * sc.G ^ 2 = 3456192 * sc.G ^ 33 := by ring
    have h3 : (3456192 : ℝ) * sc.G ^ 33 ≤ sc.G ^ 40 := by
      have h7 : (3456192 : ℝ) ≤ sc.G ^ 7 :=
        calc (3456192 : ℝ) ≤ 100 ^ 7 := by norm_num
          _ ≤ sc.G ^ 7 := pow_le_pow_left₀ (by norm_num) hG 7
      calc (3456192 : ℝ) * sc.G ^ 33 ≤ sc.G ^ 7 * sc.G ^ 33 := by gcongr
        _ = sc.G ^ 40 := by ring
    have h4 : sc.G ^ 40 ≤ sc.G ^ (max (max c₁ c₂) (max c₃ 40)) := pow_le_pow_right₀ wronskian_valuation_bounds_2 h_c4_zero
    have h5 := h_infimum_bound_2.scale_bound
    linarith
  have hK0 : 0 < 4 * N / sc.ω.Λ := by positivity
  have h_delta_le_s : sc.G ^ 10 + 2 * (1 / sc.T) ≤ S := by
    have : 1 / sc.T ≤ 1 := (div_le_one valuation_subring_integral).mpr analytic_approx
    rw [h_s_def_2]
    linarith
  have hε : 1 / 8 + 1 / 8 + (sc.G ^ 10 + sc.G ^ 10 + 2000 * S * (2 * S / (1 / sc.T))) /
      (4 * N / sc.ω.Λ * sc.ω.Λ) < 1 := by
    rw [← card_def_x]
    have e : N / (4 * N / sc.ω.Λ * sc.ω.Λ) = 1 / 4 := by
      field_simp
    rw [e]
    norm_num
  have hfin := additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.dist_bound_via_covering w hA hA' (δ := 1 / sc.T) (S := S) (K := 4 * N / sc.ω.Λ)
    (by positivity) h_delta_le_s h_delta_le_s hK0 sc.ω h_intro_56 hε
  have hsq : Real.sqrt (8 * S * (4 * N / sc.ω.Λ)) ≤ 1 / sc.T := by
    have h1 : 8 * S * (4 * N / sc.ω.Λ) ≤ (1 / sc.T) ^ 2 := by
      calc 8 * S * (4 * N / sc.ω.Λ) = 32 * S * N / sc.ω.Λ := by ring
        _ ≤ 32 * S * N / (32 * S * N * sc.T ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h_det_norm_lower_bound
        _ = (1 / sc.T) ^ 2 := by
            field_simp
    calc Real.sqrt (8 * S * (4 * N / sc.ω.Λ)) ≤ Real.sqrt ((1 / sc.T) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 1 / sc.T := Real.sqrt_sq (by positivity)
  have q_lam_sq_nonneg : (10 : ℝ) ^ 41 ≤ sc.T := (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans h_omega_tendsto.1
  have h_tail_sum_bound_4 : (409 : ℝ) / sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := by
    refine inverse_T_le ?_ le_rfl
    rw [← Real.sqrt_eq_rpow]
    calc (409 : ℝ) = Real.sqrt (409 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt sc.T := Real.sqrt_le_sqrt (by
          have : (409 : ℝ) ^ 2 ≤ 10 ^ 41 := by norm_num
          linarith)
  have eval_sum_result := growth_sieve_constructions q_lam_sq_nonneg
  have h_kronecker : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := by unfold zmod_equidistribution_main.sieve_decay_power; positivity
  have h_arith_identity : 2 * (100 / sc.T + 100 / sc.T + 4 * (1 / sc.T)) + 1 / sc.T = 409 / sc.T := by
    field_simp
    ring
  linarith

end spectral_character_approximation.Filter
