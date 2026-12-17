module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.frequency_window_major_arc
public import Proofs.spectral_frame_parameters
public import Proofs.geometric_grid_partition
public import Proofs.zmod_sieve_equidistribution

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.iterative_zeta_approximation_assembly

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.sieve_construction_estimates

open Classical

structure main_hypothesis_bundle_iterative_zeta_approximation_assembly (ce c : ℕ) (Θ B x : ℝ) (sc : sieve_parameter_context) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] (M N e : ℕ)
    (P : τ → grid_function_type) (E : τ → ℕ) (U : ℝ) : Prop where
  transcendental_adjoin_dedekind_finite : sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h
  n_eq : sc.n = n
  step : threshold_conditions c Θ sc h η M
  nonempty : Nonempty τ
  card_le : (Fintype.card τ : ℝ) ≤ 2 * Θ
  n_at_least_eight : Θ ^ 25 ≤ N
  lattice_norm_exp_bound : (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ)
  m_leq_D_n : (m : ℝ) ≤ n
  encoding_cond : ∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m 0 (log_threshold_exponent η)
  E_le_of_singletons_le : ∀ α, E α ≤ e
  zeta_bound_3 : ∀ α, sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ E α
  h_log_bound_150 : e * Real.log 2 ≤ Θ
  eta_upper_bound_3 : η ≤ (e * Real.log 2) ^ (-3 : ℝ)
  log_bound_9 : c * Real.log (h * sc.T) ≤ n
  U_at_least_100 : sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U

namespace main_hypothesis_bundle

theorem Y_lower_bound_main_hypothesis_bundle (sc : sieve_parameter_context) : (7 : ℝ) ≤ sc.Y ∧ 1 ≤ Real.log sc.Y := by
  have hY : (7 : ℝ) ≤ sc.Y := by
    obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty := by
      by_contra kernel_nonzero_2
      rw [Finset.not_nonempty_iff_eq_empty] at kernel_nonzero_2
      have h1 := sc.ω.gaussian_sum_one_dim_bound
      rw [kernel_nonzero_2, Finset.sum_empty] at h1
      norm_num at h1
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast sc.ω.prime_lower_bound_2 P₀ hP₀
    exact h7.trans (sc.scaled_component_has P₀ hP₀).2
  refine ⟨hY, ?_⟩
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem power_of_two_approximation {X : ℝ} (hX : 1 ≤ X) : ∃ k : ℕ, X ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ 2 * X := by
  have hex : ∃ k : ℕ, X ≤ (2 : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt X (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases hk : Nat.find hex with _ | j
  · rw [pow_zero]
    linarith
  · have hlt : (2 : ℝ) ^ j < X := not_le.mp (Nat.find_min hex (by omega))
    rw [pow_succ]
    linarith

theorem sieve_construction_bound {h η Θ : ℝ} (hh : 0 < h) (hη : 0 < η) (eta_bound : η ≤ 1 / 50) (hΘ : 100 ≤ Θ) (inv_log_sq_bound : η⁻¹ ≤ Θ) :
    (geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 (log_threshold_exponent η)).β = h ∧
      ((geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 (log_threshold_exponent η)).K : ℝ) ≤ Θ ∧
      Real.exp ((geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 (log_threshold_exponent η)).K * (geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 (log_threshold_exponent η)).η)
        ≤ 2 := by
  set g := geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 (log_threshold_exponent η) with hg
  have hβ : g.β = h := by
    show h * Real.exp (((0 : ℤ) : ℝ) * η) = h
    simp
  have h_log_bound_68 : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have h_log_nonneg_3 : Real.log 1.8 ≤ 0.8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.8)
    linarith
  have h_log_threshold_nonneg : (0 : ℤ) ≤ log_threshold_exponent η - 0 := by
    rw [sub_zero]
    exact Int.ceil_nonneg (div_nonneg h_log_bound_68.le hη.le)
  have main_result_component : ((g.K : ℕ) : ℤ) = log_threshold_exponent η := by
    show (((log_threshold_exponent η - 0).toNat : ℕ) : ℤ) = _
    rw [Int.toNat_of_nonneg h_log_threshold_nonneg, sub_zero]
  have k_div_r_nonneg : (g.K : ℝ) = ((log_threshold_exponent η : ℤ) : ℝ) := by
    have h2 : ((g.K : ℕ) : ℝ) = (((g.K : ℕ) : ℤ) : ℝ) := by norm_cast
    rw [h2, main_result_component]
  have hK1 : (g.K : ℝ) ≤ Real.log 1.8 / η + 1 := by
    rw [k_div_r_nonneg]
    exact (Int.ceil_lt_add_one _).le
  have k_eta_bound_2 : (g.K : ℝ) * η ≤ Real.log 1.8 + η := by
    have := mul_le_mul_of_nonneg_right hK1 hη.le
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
    exact this
  have h_k_leq_theta : (g.K : ℝ) ≤ Θ := by
    have h1 : Real.log 1.8 / η = Real.log 1.8 * η⁻¹ := div_eq_mul_inv _ _
    have h2 := mul_le_mul h_log_nonneg_3 inv_log_sq_bound (inv_nonneg.2 hη.le) (by norm_num)
    linarith
  have h_exp_bound_10 : Real.exp (1 / 50) ≤ 10 / 9 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := 1 / 50) (by rw [abs_of_pos (by norm_num)]; norm_num)
    linarith [(abs_le.1 h1).2]
  refine ⟨hβ, h_k_leq_theta, ?_⟩
  show Real.exp ((g.K : ℝ) * η) ≤ 2
  have h1 : Real.exp ((g.K : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.2 k_eta_bound_2
  rw [Real.exp_add, Real.exp_log (by norm_num)] at h1
  have h2 : Real.exp η ≤ Real.exp (1 / 50) := Real.exp_le_exp.2 eta_bound
  linarith

theorem main_hypothesis_implies_conclusion_main_hypothesis_bundle {ce c : ℕ} {Θ B x : ℝ} {sc : sieve_parameter_context} {h η : ℝ} {n m : ℕ} {τ : Type} [Fintype τ] {M N e : ℕ}
    {P : τ → grid_function_type} {E : τ → ℕ} {U : ℝ} (hce : 20 ≤ ce) (hc : 2500 ≤ c)
    (H : main_hypothesis_bundle_iterative_zeta_approximation_assembly ce c Θ B x sc h η n m τ M N e P E U) : zmod_equidistribution_main.sieve_condition sc := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have hΘ : (100 : ℝ) ≤ Θ := H.step.ge
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have house_pow_le_pow_house : Θ ^ c ≤ sc.T := H.step.pow_le
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := by rw [← pow_mul]
    rw [h1]
    have h2 : ((10 : ℝ) ^ 2) ^ 2500 ≤ Θ ^ 2500 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 2500
    exact h2.trans ((pow_le_pow_right₀ h_defect_lower_bound hc).trans house_pow_le_pow_house)
  · have h1 : Θ ^ (1000 : ℕ) ≤ sc.T := (pow_le_pow_right₀ h_defect_lower_bound (by omega)).trans house_pow_le_pow_house
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact H.step.param_b_n_k_product.trans h2
  · rw [H.transcendental_adjoin_dedekind_finite.minimal_poly_degree_equals_height, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx hce)

theorem mid {c₀ ce c : ℕ} {Θ B x : ℝ} {sc : sieve_parameter_context} {h η : ℝ} {n m : ℕ} {τ : Type} [Fintype τ] {M N e : ℕ}
    {P : τ → grid_function_type} {E : τ → ℕ} {U : ℝ} (hh : 0 < h) (hη : 0 < η) (eta_bound : η ≤ 1 / 50) (hce : c₀ ≤ ce)
    (hc : 2 * c₀ + 3000 ≤ c) (H : main_hypothesis_bundle_iterative_zeta_approximation_assembly ce c Θ B x sc h η n m τ M N e P E U) :
    spectral_character_approximation.approx_condition_D c₀ sc (geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 (log_threshold_exponent η)) (2 * Θ) (e * Real.log 2) := by
  have hcc : c₀ ≤ c := by omega
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have hΘ : (100 : ℝ) ≤ Θ := H.step.ge
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_scaled_bound_le_threshold : Θ ≤ sc.T := le_trans (le_self_pow₀ h_defect_lower_bound (by omega)) H.step.pow_le
  have norm_le_one_2 : (1 : ℝ) ≤ h := (one_le_pow₀ analytic_approx).trans H.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have h_mem_t : (1 : ℝ) ≤ h * sc.T := by nlinarith
  obtain ⟨hβ, h_k_leq_theta, h_log_bound_96⟩ := sieve_construction_bound hh hη eta_bound hΘ H.step.eta
  set g := geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 (log_threshold_exponent η) with hg
  have h_inv_weight_continuous : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c₀)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx hcc)
  have sieve_card_bound : main_hypothesis_bundle_main_sieve_estimate c₀ sc g := by
    show (_ ∧ _) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨⟨?_, ?_⟩, h_k_leq_theta.trans h_scaled_bound_le_threshold, h_log_bound_96.trans (by linarith [sc.sc_T_lower_bound]), ?_, ?_, ?_, H.transcendental_adjoin_dedekind_finite.lo_is_nat_floor,
      fun Q hQ => ⟨(H.transcendental_adjoin_dedekind_finite.thin Q hQ).1, (H.transcendental_adjoin_dedekind_finite.thin Q hQ).2.trans ?_⟩, H.transcendental_adjoin_dedekind_finite.Y_sandwich_bound⟩
    · rw [H.transcendental_adjoin_dedekind_finite.minimal_poly_degree_equals_height]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx hce)
    · rw [hβ]
      exact H.transcendental_adjoin_dedekind_finite.h_inv_le_tau
    · rw [hβ]
      exact (pow_le_pow_right₀ analytic_approx hcc).trans H.transcendental_adjoin_dedekind_finite.t_pow_le_h
    · rw [hβ]
      exact (pow_le_pow_right₀ h_mem_t hcc).trans H.transcendental_adjoin_dedekind_finite.lower_endpoint_bound
    · rw [hβ]
      exact (pow_le_pow_right₀ h_mem_t hcc).trans H.transcendental_adjoin_dedekind_finite.scale_bound
    · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  obtain ⟨h_pow_lt_one, h_log_y_eq⟩ := Y_lower_bound_main_hypothesis_bundle sc
  have log_height_nonneg : 0 < sc.Y := by linarith
  have h_log_abs_norm : 1 ≤ Real.log (h * sc.T) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    have : (100 : ℝ) ≤ h * sc.T := by nlinarith [sc.sc_T_lower_bound]
    linarith
  obtain ⟨α₀⟩ := H.nonempty
  have hz : 3 * sc.n * Real.log sc.Y + c * Real.log (h * sc.T) ≤ e * Real.log 2 := by
    have h1 := H.zeta_bound_3 α₀
    have h2 : (2 : ℝ) ^ E α₀ ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) (H.E_le_of_singletons_le α₀)
    have h3 := Real.log_le_log (mul_pos (pow_pos log_height_nonneg _) (pow_pos (by linarith) _)) (h1.trans h2)
    rw [Real.log_mul (pow_pos log_height_nonneg _).ne' (pow_pos (by linarith) _).ne', Real.log_pow, Real.log_pow,
      Real.log_pow] at h3
    push_cast at h3
    linarith
  have h_support_ge_100_2 : (100 : ℝ) ≤ c * Real.log (h * sc.T) := by
    have : (3000 : ℝ) ≤ c := by exact_mod_cast (show 3000 ≤ c by omega)
    nlinarith
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have h_sep : (sc.n : ℝ) ≤ sc.n * Real.log sc.Y := by nlinarith
  have theta_sum_bound : 2 * Θ ≤ Θ ^ 2 := by nlinarith
  refine ⟨sieve_card_bound, by nlinarith, H.h_log_bound_150.trans (by linarith), ?_, by nlinarith, by nlinarith, by linarith, h_log_bound_96,
    ?_, ?_⟩
  · calc (2 * Θ) ^ c₀ ≤ (Θ ^ 2) ^ c₀ := pow_le_pow_left₀ (by linarith) theta_sum_bound c₀
      _ = Θ ^ (2 * c₀) := by rw [← pow_mul]
      _ ≤ Θ ^ c := pow_le_pow_right₀ h_defect_lower_bound (by omega)
      _ ≤ sc.T := H.step.pow_le
  · show η ≤ ((e * Real.log 2) ^ 3)⁻¹
    have h1 := H.eta_upper_bound_3
    have norm_nonneg_z : (0 : ℝ) ≤ e * Real.log 2 := by nlinarith
    rwa [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg norm_nonneg_z, Real.rpow_natCast] at h1
  · rw [hβ]
    exact (pow_le_pow_right₀ h_mem_t hcc).trans H.transcendental_adjoin_dedekind_finite.threshold_bound_5

theorem param_matrix {c₀ ce c : ℕ} {Θ B x : ℝ} {sc : sieve_parameter_context} {h η : ℝ} {n m : ℕ} {τ : Type} [Fintype τ] {M N e : ℕ}
    {P : τ → grid_function_type} {E : τ → ℕ} {U : ℝ} (hh : 0 < h) (hη : 0 < η) (eta_bound : η ≤ 1 / 50)
    (hc : 2 * c₀ + 3000 ≤ c) (H : main_hypothesis_bundle_iterative_zeta_approximation_assembly ce c Θ B x sc h η n m τ M N e P E U) :
    ∃ Ω : τ → ℕ, spectral_character_approximation.Frame c₀ sc (geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 (log_threshold_exponent η)) (2 * Θ) (e * Real.log 2) N
      (fun α => (P α).iterative_join h η) (fun α => 2 ^ E α) Ω := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have hΘ : (100 : ℝ) ≤ Θ := H.step.ge
  have norm_le_one_2 : (1 : ℝ) ≤ h := (one_le_pow₀ analytic_approx).trans H.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have h_mem_t : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have h_witness_24 : sc.T ≤ h * sc.T := by nlinarith
  obtain ⟨h_pow_lt_one, -⟩ := Y_lower_bound_main_hypothesis_bundle sc
  have h_r_bound_le_qy : (1 : ℝ) ≤ sc.Y := by linarith
  have hβ : (geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 (log_threshold_exponent η)).β = h := (sieve_construction_bound hh hη eta_bound hΘ H.step.eta).1
  have hq : ∀ α, sc.Y ^ sc.n * (h * sc.T) ^ c₀ ≤ (2 : ℝ) ^ E α := by
    intro α
    have h1 : sc.Y ^ sc.n ≤ sc.Y ^ (3 * sc.n) := pow_le_pow_right₀ h_r_bound_le_qy (by omega)
    have h2 : (h * sc.T) ^ c₀ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_mem_t (by omega)
    exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans (H.zeta_bound_3 α)
  have h_ce_upper : ∀ α, (h * sc.T) ^ c ≤ (2 : ℝ) ^ E α := fun α =>
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h_r_bound_le_qy)).trans (H.zeta_bound_3 α)
  have htwo : 2 * sc.T ^ c₀ ≤ (h * sc.T) ^ c := by
    have h0 : (0 : ℝ) ≤ sc.T ^ c₀ := by positivity
    calc 2 * sc.T ^ c₀ ≤ sc.T * sc.T ^ c₀ := by nlinarith [sc.sc_T_lower_bound]
      _ = sc.T ^ (c₀ + 1) := by ring
      _ ≤ (h * sc.T) ^ (c₀ + 1) := pow_le_pow_left₀ (by linarith) h_witness_24 _
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_mem_t (by omega)
  obtain ⟨k, from_membership, transfer_prop_a⟩ := power_of_two_approximation (one_le_pow₀ analytic_approx : (1 : ℝ) ≤ sc.T ^ c₀)
  have ly_eq_e_yz : ∀ α, k ≤ E α := fun α =>
    (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp ((transfer_prop_a.trans htwo).trans (h_ce_upper α))
  have hsplit : ∀ α, ((2 ^ E α : ℕ) : ℝ) = (2 : ℝ) ^ k * ((2 ^ (E α - k) : ℕ) : ℝ) := by
    intro α
    push_cast
    rw [← pow_add, Nat.add_sub_cancel' (ly_eq_e_yz α)]
  refine ⟨fun α => 2 ^ (E α - k), H.card_le, ?_, ?_,
    fun α => (geometric_grid_existence.partition_grid_properties (P α) (H.encoding_cond α) hh hη eta_bound).2.2.1,
    fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · have pow_k_eq_16 : (2 : ℝ) ^ 20 ≤ Θ ^ 5 :=
      calc (2 : ℝ) ^ 20 = 16 ^ 5 := by norm_num
        _ ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
    calc (2 * Θ) ^ 20 = 2 ^ 20 * Θ ^ 20 := mul_pow _ _ _
      _ ≤ Θ ^ 5 * Θ ^ 20 := mul_le_mul_of_nonneg_right pow_k_eq_16 (by positivity)
      _ = Θ ^ 25 := by ring
      _ ≤ N := H.n_at_least_eight
  · exact H.lattice_norm_exp_bound.trans (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num))
  · rw [hβ]
    push_cast
    exact hq α
  · push_cast
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast H.E_le_of_singletons_le α) (Real.log_nonneg (by norm_num))
  · exact pow_dvd_pow 2 (Nat.sub_le _ _)
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right from_membership (by positivity)
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right transfer_prop_a (by positivity)

theorem property_holds_main_hypothesis_bundle {ce c : ℕ} {Θ B x : ℝ} {sc : sieve_parameter_context} {h η : ℝ} {n m : ℕ} {τ : Type} [Fintype τ] {M N e : ℕ}
    {P : τ → grid_function_type} {E : τ → ℕ} {U : ℝ} (hce : 20 ≤ ce) (hc : 2500 ≤ c)
    (H : main_hypothesis_bundle_iterative_zeta_approximation_assembly ce c Θ B x sc h η n m τ M N e P E U) : parameter_constraints_predicate_height_bounds ((h * sc.T) ^ 2) sc.T (1 / sc.T) := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have norm_le_one_2 : (1 : ℝ) ≤ h := (one_le_pow₀ analytic_approx).trans H.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have h_mem_t : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have h_witness_24 : sc.T ≤ h * sc.T := by nlinarith
  have height_product_bound : sc.T ^ 4 ≤ h := (pow_le_pow_right₀ analytic_approx (by omega)).trans H.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have h_t_sq_ge_9 : (10 : ℝ) ^ 9 ≤ sc.T :=
    (pow_le_pow_right₀ (by norm_num) (by norm_num : 9 ≤ 5000)).trans (main_hypothesis_implies_conclusion_main_hypothesis_bundle hce hc H).1
  refine ⟨?_, h_t_sq_ge_9, ?_, ?_, le_rfl, (div_le_one (by linarith)).2 analytic_approx, ⟨sc.ω, ?_⟩⟩
  · have : (100 : ℝ) ≤ h * sc.T := by linarith [sc.sc_T_lower_bound]
    nlinarith
  · nlinarith
  · calc sc.T ^ 8 ≤ sc.T ^ 10 := pow_le_pow_right₀ analytic_approx (by norm_num)
      _ = (sc.T ^ 4 * sc.T) ^ 2 := by ring
      _ ≤ (h * sc.T) ^ 2 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right height_product_bound (by linarith)) 2
  · rw [← pow_mul]
    exact (pow_le_pow_right₀ h_mem_t (by omega)).trans H.transcendental_adjoin_dedekind_finite.scale_bound

end main_hypothesis_bundle

theorem main_assembly_theorem_iterative_zeta_approximation_assembly : ∀ c₀ : ℕ, ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] (M N e : ℕ) (P : τ → grid_function_type)
      (E : τ → ℕ) (U : ℝ) (hh : 0 < h) (hη : 0 < η) (eta_bound : η ≤ 1 / 50),
    main_hypothesis_bundle_iterative_zeta_approximation_assembly ce c Θ B x sc h η n m τ M N e P E U →
    zmod_equidistribution_main.sieve_condition sc ∧ spectral_character_approximation.approx_condition_D c₀ sc (geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 (log_threshold_exponent η)) (2 * Θ) (e * Real.log 2) ∧
      (∃ Ω : τ → ℕ, spectral_character_approximation.Frame c₀ sc (geometric_grid_existence.geometric_grid_config hh hη eta_bound 0 (log_threshold_exponent η)) (2 * Θ) (e * Real.log 2) N
        (fun α => (P α).iterative_join h η) (fun α => 2 ^ E α) Ω) ∧
      parameter_constraints_predicate_height_bounds ((h * sc.T) ^ 2) sc.T (1 / sc.T) := by
  intro c₀
  refine ⟨c₀ + 20, fun ce hce => ⟨2 * c₀ + 3000, fun c hc => ?_⟩⟩
  intro Θ B x _ sc h η n m τ _ M N e P E U hh hη eta_bound H
  exact ⟨main_hypothesis_bundle.main_hypothesis_implies_conclusion_main_hypothesis_bundle (by omega) (by omega) H, main_hypothesis_bundle.mid hh hη eta_bound (by omega) hc H,
    main_hypothesis_bundle.param_matrix hh hη eta_bound hc H, main_hypothesis_bundle.property_holds_main_hypothesis_bundle (by omega) (by omega) H⟩

end spectral_character_approximation.sieve_construction_estimates.iterative_zeta_approximation_assembly
