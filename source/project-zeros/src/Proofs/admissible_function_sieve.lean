module

public import Proofs.energy_estimate_sieve
public import Proofs.predicate_height_bounds
public import Proofs.admissible_parameters
public import Proofs.free_lattice_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

theorem filter_condition_structure.mono {c c' : ℕ} {Θ : ℝ} {sc : sieve_parameter_context} {h η : ℝ} {M : ℕ} (hc : c ≤ c') (hE : filter_condition_structure c' Θ sc h η M) :
    filter_condition_structure c Θ sc h η M := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  have eval_sum_result : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have t_plus_s1_ne : (10 : ℝ) ≤ sc.T := eval_sum_result.trans hT
  have analytic_approx : 1 ≤ sc.T := le_trans (by norm_num) t_plus_s1_ne
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by norm_num) t_plus_s1_ne
  have implies_chain_step : Real.exp 1 ≤ sc.T := (Real.exp_one_lt_d9.trans (by norm_num)).le.trans t_plus_s1_ne
  have hΘ : 1 ≤ Θ := by
    have h1 : Real.log (Real.exp 1) ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 1) implies_chain_step
    rw [Real.log_exp] at h1
    exact h1.trans hE.base_log_T_leq_log_hT
  have hh : 1 ≤ h := (one_le_pow₀ analytic_approx).trans hE.t_upper_bound
  have h_mem_t : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh analytic_approx
  have hG : 1 ≤ sc.G := (one_le_pow₀ h_mem_t).trans hE.threshold_bound_5
  have hinv : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ (pow_pos valuation_subring_integral c) (pow_le_pow_right₀ analytic_approx hc)
  refine ⟨hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle, ?_, hE.h_inv_le_tau, ?_, ?_, hE.lo_is_nat_floor, ?_, hE.Y_sandwich_bound, ?_, ?_, ?_, hE.size_le_t_pow, hE.h_eta_pos_4, ?_, hE.base_log_T_leq_log_hT,
    hE.log_y_bound_3, hE.h_log_bound_137, hE.eta_lower_bound_2, ?_⟩
  · exact hE.linear_log_cubic_bound.trans hinv
  · exact (pow_le_pow_right₀ h_mem_t hc).trans hE.lower_endpoint_bound
  · exact (pow_le_pow_right₀ h_mem_t hc).trans hE.scale_bound
  · intro P hP
    obtain ⟨h1, h2⟩ := hE.thin P hP
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (by linarith only [hinv]) (Nat.cast_nonneg _))⟩
  · exact (pow_le_pow_right₀ h_mem_t hc).trans hE.threshold_bound_5
  · exact (pow_le_pow_right₀ hΘ hc).trans hE.theta_power_bound_5
  · exact (pow_le_pow_right₀ analytic_approx hc).trans hE.t_upper_bound
  · exact hE.eta_bound_7.trans (Real.rpow_le_rpow_of_exponent_le hΘ (neg_le_neg (Nat.cast_le.2 hc)))
  · exact (pow_le_pow_right₀ hG hc).trans hE.g_power_le_omega

theorem approximation_data_admissible_function_sieve.eq_subst_admissible_function_sieve {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {P P' : σ → grid_function_type} {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ} (hP : P = P')
    (s : approximation_data_admissible_function_sieve w sc h η P q D R o ε) : ∃ s' : approximation_data_admissible_function_sieve w sc h η P' q D R o ε, s'.y = s.y := by
  subst hP
  exact ⟨s, rfl⟩

theorem zeta_root_condition.mono {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U U' zc : ℝ} (hU : U ≤ U')
    (hS : zeta_root_condition w sc h η m k₀ k₁ lo U' zc) : zeta_root_condition w sc h η m k₀ k₁ lo U zc := by
  intro P hP
  obtain ⟨h1, h2⟩ := hS P hP
  exact ⟨fun Q _ hlo hU' => h1 Q hlo (hU'.trans hU), fun q _ hz hU' => h2 q hz (hU'.trans hU)⟩

theorem mono_in_U_admissible_function_sieve_3 {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ]
    {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {y : approximation_data_field_sieve_construction w (Box q)} {lo U U' δ : ℝ}
    (hU : U' ≤ U) (h : zmod_equidistribution_main.lwe_rounding_error_bound sc p y lo U δ) : zmod_equidistribution_main.lwe_rounding_error_bound sc p y lo U' δ := by
  intro Q _ hQ nonvanishing_log_representation J
  exact h Q hQ (fun α => ⟨(nonvanishing_log_representation α).1, (nonvanishing_log_representation α).2.trans hU⟩) J

theorem dyadic_divisor_approximation {N : ℕ} {Y : ℝ} (hN : ∃ j : ℕ, N = 2 ^ j) (hY : 1 ≤ Y) (h_card_bijection : Y ≤ N) :
    ∃ d : ℕ, d ∣ N ∧ (∃ i : ℕ, d = 2 ^ i) ∧ Y * d ≤ N ∧ (N : ℝ) ≤ 2 * Y * d := by
  obtain ⟨j, rfl⟩ := hN
  classical
  have h_height_dioph : Y ≤ (2 : ℝ) ^ j := by exact_mod_cast h_card_bijection
  have hex : ∃ k : ℕ, Y ≤ (2 : ℝ) ^ k := ⟨j, h_height_dioph⟩
  set k := Nat.find hex with hk
  have reindexed_eq : Y ≤ (2 : ℝ) ^ k := Nat.find_spec hex
  have hkj : k ≤ j := Nat.find_min' hex h_height_dioph
  have transfer_prop_a : (2 : ℝ) ^ k ≤ 2 * Y := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, pow_zero]
      linarith
    · obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hlt : ¬ Y ≤ (2 : ℝ) ^ k' := Nat.find_min hex (by omega)
      push_neg at hlt
      rw [hk', pow_succ]
      linarith
  have hsplit : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ k * ((2 ^ (j - k) : ℕ) : ℝ) := by
    push_cast
    rw [← pow_add, Nat.add_sub_cancel' hkj]
  refine ⟨2 ^ (j - k), pow_dvd_pow 2 (Nat.sub_le j k), ⟨j - k, rfl⟩, ?_, ?_⟩
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right reindexed_eq (by positivity)
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right transfer_prop_a (by positivity)

theorem preserves_admissible_function_sieve {σ : Type} {P : σ → grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0) (hP : ∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (α : σ) :
    (subtract_threshold_admissible_function_sieve θ P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP α
  refine ⟨fun k a b hab => tsub_le_tsub_right (h1 k hab) θ, fun j k => tsub_le_self.trans (h2 j k),
    fun j k hj => by simp [subtract_threshold_admissible_function_sieve, h3 j k hj], fun j k kernel_nonzero_2 => h4 j k ?_⟩
  intro h0
  apply kernel_nonzero_2
  simp [subtract_threshold_admissible_function_sieve, h0]

theorem approximation_data_admissible_function_sieve.mono {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → grid_function_type}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε D' R' o' ε' : ℝ} (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o')
    (hε : ε ≤ ε') (s : approximation_data_admissible_function_sieve w sc h η P q D R o ε) : ∃ s' : approximation_data_admissible_function_sieve w sc h η P q D' R' o' ε', s'.y = s.y := by
  exact ⟨⟨s.ζ, s.good, s.y, predicate_monotone_upper_predicate_height_bounds s.rat hR hD ho, fun X hX =>
    (s.Z_satisfies_relation X hX).trans (mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg _))⟩, rfl⟩

theorem mono_in_U_delta {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ]
    {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {y : approximation_data_field_sieve_construction w (Box q)} {lo U U' δ δ' : ℝ}
    (hU : U' ≤ U) (hδ : δ ≤ δ') (h : zmod_equidistribution_main.lwe_rounding_error_bound sc p y lo U δ) : zmod_equidistribution_main.lwe_rounding_error_bound sc p y lo U' δ' := by
  intro Q _ hQ nonvanishing_log_representation J
  exact spectral_character_approximation.matrix_word_data.le_monotone_in_delta (h Q hQ (fun α => ⟨(nonvanishing_log_representation α).1, (nonvanishing_log_representation α).2.trans hU⟩) J)
    (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))

theorem mono_in_c_admissible_function_sieve_3 {σ Pl h_pl_type : Type} [Fintype σ] [Fintype Pl] {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ}
    {e : root_continuity_and_factorization Pl h_pl_type σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {a k c c' : ℕ} {Θ lam ε ϖ : ℝ} {t : ℝ≥0} (hc : c ≤ c')
    (hΘ : 1 ≤ Θ) (is_homogeneous : 0 ≤ lam) (hε : 0 ≤ ε) (hϖ : 0 ≤ ϖ) (hh : 0 ≤ h) :
    energy_estimate_expression sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t ≤ energy_estimate_expression sc h η m k₀ k₁ e f A a k c' Θ lam ε ϖ t := by
  unfold energy_estimate_expression
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have ho : 0 ≤ o₁ sc := by
    unfold o₁ zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_nonneg valuation_subring_integral.le _
  have h_extra_43 : 0 ≤ η ^ (1 / 4 : ℝ) := by
    rcases le_or_gt 0 η with h0 | h0
    · exact Real.rpow_nonneg h0 _
    · rw [Real.rpow_def_of_neg h0]
      refine mul_nonneg (Real.exp_pos _).le (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).le <;> linarith [Real.pi_pos]
  have hs1 := Real.sqrt_nonneg ϖ
  have pfaffian_as_determinant_of_submatrix := Real.sqrt_nonneg (o₁ sc)
  have h_unit_valuation := Real.sqrt_nonneg (k * lam * h * ϖ)
  have ht : (0 : ℝ) ≤ t := t.2
  have hr : 0 ≤ sc.T ^ (-(1 / 300 : ℝ)) := Real.rpow_nonneg valuation_subring_integral.le _
  have hm1 := mul_nonneg is_homogeneous (show 0 ≤ ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc) by linarith)
  have exponential_inverse_for_level_two := mul_nonneg (add_nonneg is_homogeneous hh) hr
  have hB : 0 ≤ lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t + Real.sqrt (k * lam * h * ϖ) +
      (lam + h) * sc.T ^ (-(1 / 300 : ℝ)) := by linarith
  have h_third_3 : Θ ^ c ≤ Θ ^ c' := pow_le_pow_right₀ hΘ hc
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_third_3 (Nat.cast_nonneg (Fintype.card σ))) hB
  linarith

theorem o_one_lower_bound_admissible_function_sieve {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) {radius_val : ℝ} (h : radius_val ≤ (sc.T)⁻¹) : 300 * radius_val ≤ o₁ sc := by
  have analytic_approx : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have eval_sum_result : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have t_plus_s1_ne : (10 : ℝ) ≤ sc.T := eval_sum_result.trans analytic_approx
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by norm_num) t_plus_s1_ne
  have h_one_le_sc_t : 1 ≤ sc.T := le_trans (by norm_num) t_plus_s1_ne
  have h_sc_t_lower_bound : (90000 : ℝ) ≤ sc.T :=
    (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 5 ≤ 5000))).trans analytic_approx
  have hsq : (300 : ℝ) ≤ Real.sqrt sc.T := by nlinarith only [Real.sq_sqrt valuation_subring_integral.le, Real.sqrt_nonneg sc.T, h_sc_t_lower_bound]
  have h1 : (300 : ℝ) ≤ sc.T ^ ((242 : ℝ) / 243) := by
    rw [Real.sqrt_eq_rpow] at hsq
    exact hsq.trans (Real.rpow_le_rpow_of_exponent_le h_one_le_sc_t (by norm_num))
  have h2 : o₁ sc = sc.T ^ ((242 : ℝ) / 243) * sc.T⁻¹ := by
    unfold o₁ zmod_equidistribution_main.sieve_decay_power
    rw [← Real.rpow_neg_one, ← Real.rpow_add valuation_subring_integral]
    norm_num
  calc 300 * radius_val ≤ 300 * sc.T⁻¹ := by linarith only [h]
    _ ≤ sc.T ^ ((242 : ℝ) / 243) * sc.T⁻¹  := mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 valuation_subring_integral.le)
    _ = o₁ sc := h2.symm
end spectral_character_approximation.canonical_submodule_pair
