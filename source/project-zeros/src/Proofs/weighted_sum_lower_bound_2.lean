module
public import Proofs.spectral_frame_parameters
public import Proofs.gauss_sum_multi_estimate
public import Proofs.triple_map_approximation
public import Proofs.error_log_bound
public import Proofs.sieve_function_weighted_sum
public import Proofs.bilinear_form_lipschitz_bounds
public import Proofs.distance_correction_invariance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem CoefficientData.eta_weighted_lower_bound {g : Parameters} (s : CoefficientData g) (n : ℕ) :
    (1 - g.η) * sum_of_integrals n s.iterative_join ≤ s.weighted_sum_exp := by
  classical
  have hβ := g.beta_pos_x
  have hη := g.h_eta_pos_4
  have eta_le_one := g.eta_bound_7
  have hm : ∀ i : ℕ, MeasurableSet (g.pairing_map i) := fun i => measurableSet_Ioc
  have hle : ∀ i : ℕ, g.β * Real.exp (i * g.η) ≤ g.β * Real.exp ((i + 1) * g.η) := by
    intro i
    have : (i : ℝ) * g.η ≤ (i + 1) * g.η := by nlinarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) hβ.le
  have hsub : ∀ i : ℕ, g.pairing_map i ⊆ Set.Ioi 0 := by
    intro i μ hμ
    exact lt_trans (by positivity) hμ.1
  have hI : ∀ i : ℕ, Integrable ((g.pairing_map i).indicator (fun _ => (1 : ℝ)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro i
    have h : IntegrableOn (fun _ => (1 : ℝ)) (g.pairing_map i) volume := by
      unfold Parameters.pairing_map
      exact (continuous_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact (h.integrable_indicator (hm i)).integrableOn
  have house_one_le_one_house_function_and_theta_polynomials : ∀ i : ℕ, ∫ μ in Set.Ioi (0 : ℝ), (g.pairing_map i).indicator (fun _ => (1 : ℝ)) μ =
      g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η) := by
    intro i
    rw [integral_indicator (hm i), Measure.restrict_restrict (hm i), Set.inter_eq_left.mpr (hsub i),
      setIntegral_const]
    simp only [Measure.real, Parameters.pairing_map, Real.volume_Ioc, smul_eq_mul, mul_one]
    rw [ENNReal.toReal_ofReal (sub_nonneg.2 (hle i))]
  have existence_special_eigenvector : ∀ (m : ℕ) (μ : ℝ), (s.iterative_join m μ : ℝ) = ∑ i ∈ Finset.range g.K,
      (if m < s.f i then (s.φ i : ℝ) else 0) * (g.pairing_map i).indicator (fun _ => (1 : ℝ)) μ := by
    intro m μ
    simp only [CoefficientData.iterative_join, NNReal.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hμ : μ ∈ g.pairing_map i <;> split_ifs <;> simp [hμ, Set.indicator_apply]
  have hm1 : ∀ m : ℕ, ∫ μ in Set.Ioi (0 : ℝ), (s.iterative_join m μ : ℝ) = ∑ i ∈ Finset.range g.K,
      (if m < s.f i then (s.φ i : ℝ) else 0) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η)) := by
    intro m
    simp_rw [existence_special_eigenvector m]
    rw [integral_finset_sum _ (fun i _ => (hI i).const_mul _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, house_one_le_one_house_function_and_theta_polynomials i]
  have hD : sum_of_integrals n s.iterative_join = ∑ i ∈ Finset.range g.K,
      (∑ m ∈ Finset.range n, if m < s.f i then (s.φ i : ℝ) else 0) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η)) := by
    unfold sum_of_integrals
    simp_rw [hm1]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
  rw [hD, Finset.mul_sum]
  unfold CoefficientData.weighted_sum_exp
  refine Finset.sum_le_sum fun i _ => ?_
  have fiber_count_indexed : (∑ m ∈ Finset.range n, if m < s.f i then (s.φ i : ℝ) else 0) ≤ (s.f i : ℝ) * s.φ i := by
    have hc : ((Finset.range n).filter (fun m => m < s.f i)).card ≤ s.f i := by
      calc _ ≤ (Finset.range (s.f i)).card := Finset.card_le_card (fun m hm => by
              simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; exact hm.2)
        _ = s.f i := Finset.card_range _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (NNReal.coe_nonneg _)
  have he := Real.exp_pos ((i : ℝ) * g.η)
  have h1 : Real.exp ((i + 1) * g.η) = Real.exp (i * g.η) * Real.exp g.η := by
    rw [← Real.exp_add]; ring_nf
  have h2 : (1 - g.η) * Real.exp g.η ≤ 1 := by
    have h3 := Real.add_one_le_exp (-g.η)
    have h4 : Real.exp (-g.η) * Real.exp g.η = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos g.η]
  have v_le_bound_expr : (1 - g.η) * (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η)) ≤
      g.η * (g.β * Real.exp (i * g.η)) := by
    rw [h1]
    have h5 := mul_le_mul_of_nonneg_left h2 (le_of_lt (mul_pos hβ he))
    nlinarith [h5]
  have v_eta_prime : 0 ≤ 1 - g.η := by linarith
  have hlen0 := sub_nonneg.2 (hle i)
  have hfφ : 0 ≤ (s.f i : ℝ) * s.φ i := by positivity
  calc (1 - g.η) * ((∑ m ∈ Finset.range n, if m < s.f i then (s.φ i : ℝ) else 0) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η)))
      ≤ (1 - g.η) * (((s.f i : ℝ) * s.φ i) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η))) := by gcongr
    _ = ((s.f i : ℝ) * s.φ i) * ((1 - g.η) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η))) := by ring
    _ ≤ ((s.f i : ℝ) * s.φ i) * (g.η * (g.β * Real.exp (i * g.η))) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem frame_sum_lower_bound (hH : uniform_nonempty_property) : ∃ c₂ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : main_construction_data_additive_combinatorics_sieve), isometry_on_units w.A →
    ∀ (sc : sieve_parameter_context) (g : Parameters) (S z : ℝ), approx_condition_D c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (approx_condition_A : σ → CoefficientData g) (q Ω : σ → ℕ) [∀ α, NeZero (q α)],
      Frame c' sc g S z N (fun α => (approx_condition_A α).iterative_join) q Ω → (∀ α i, (approx_condition_A α).φ i = 1) →
      (∀ α i, (approx_condition_A α).f i ≤ sc.n) →
    ∀ (J : ∀ α, w.field_sieve_data sc (q α) (approx_condition_A α).iterative_join) (A : Finset σ) (Ps : Finset Nat.Primes),
      (∀ P ∈ Ps, 3 * Real.exp (g.K * g.η) ≤ (P : ℝ) ∧ (P : ℝ) ≤ sc.T) →
    ∀ X : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1), uniform_random_variable (fun ω k => X k ω) →
      -(2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β * S ^ c₂) -
          (∑ P ∈ Ps, Real.log P) * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 4 ≤
        ∑ P ∈ Ps, Real.log P * (w.apply_pl_b_to_v P (w.build_mf_from_j_x N J X) (w.build_mf_scaled_t N (scaling_factor_spectral_character_approximation sc g) Ω P A X) -
          N * ∑ α ∈ A, (approx_condition_A α).weighted_sum_exp) := by
  classical
  obtain ⟨c₂', mod_Mprime_lift, hC⟩ := multi_dimensional_estimate hH 7
  obtain ⟨cS, h_intro_59⟩ := sieve_error_bounds.triple_map_approximation.main_approximation_theorem_triple_map_approximation hH
  refine ⟨2 * c₂' + 13, mod_Mprime_lift + cS + 30, ?_⟩
  intro c' hc' w hI sc g S z hM σ _ _ N approx_condition_A q Ω _ hF hφ hf J A Ps hPs X hX
  have h_height_bound_6 : (100 : ℝ) ≤ S := le_trans hM.h_z_lower_bound hM.kappa_z_bound
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have beta_ne_zero : 0 < g.β := g.beta_pos_x
  have hST : S ^ 30 ≤ sc.T := le_trans (pow_le_pow_right₀ hS1 (by omega)) hM.s_bound_t
  have h_bound_122 : sc.T ^ (mod_Mprime_lift + cS + 30) ≤ g.β := hM.beta_T_bounds.2.2.2.1
  have pow_thirty_le_beta : sc.T ^ 30 ≤ g.β := le_trans (pow_le_pow_right₀ analytic_approx (by omega)) h_bound_122
  have sc_le_g_beta : sc.T ≤ g.β := le_trans (le_self_pow₀ analytic_approx (by norm_num)) pow_thirty_le_beta
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := le_trans analytic_approx sc_le_g_beta
  have h_product_ge_one : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have h_s_le_t : S ≤ sc.T := le_trans (le_self_pow₀ hS1 (by norm_num)) hST
  have hS2 : S ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) hST
  have n_at_least_20 : S ^ 20 ≤ (N : ℝ) := hF.n_at_least_eight
  have h_one_le_n_2 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS1) n_at_least_20
  have hN1 : 1 ≤ N := by exact_mod_cast h_one_le_n_2
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · have transition_matrix_existence : Fintype.card σ = 0 := Fintype.card_eq_zero
    have hA : A = ∅ := Finset.eq_empty_of_isEmpty A
    have h_build_mf_eq : w.build_mf_from_j_x N J X = 0 := by
      unfold main_construction_data_additive_combinatorics_sieve.build_mf_from_j_x main_construction_data_additive_combinatorics_sieve.multi_sieve_apply
      rw [Finset.univ_eq_empty, finite_sum_empty_eq_zero]
    rw [transition_matrix_existence, hA, h_build_mf_eq]
    simp [main_construction_data_additive_combinatorics_sieve.apply_pl_b_to_v, additive_combinatorics_sieve.prime_pl_coeff_zero]
  have from_membership : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨α₀⟩
  have h_local_property : (Fintype.card σ : ℝ) ≤ S := hF.card_le
  have norm_nonneg_z : (0 : ℝ) ≤ z := by linarith [hM.h_z_lower_bound]
  have h_witness_3 : z ≤ S := hM.kappa_z_bound
  have hypothesis_z : z ≤ sc.T := le_trans h_witness_3 h_s_le_t
  have h_length_bound_2 : (Fintype.card σ : ℝ) ≤ sc.T := le_trans h_local_property h_s_le_t
  have fourier_parity : 1 ≤ Real.exp (g.K * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.h_eta_pos_4.le)
  have implies_euclidean_plane : Real.exp (g.K * g.η) ≤ 2 := hM.exp_neg_keta_le_three_pow
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.n_at_least_one
  have hnz : (sc.n : ℝ) ≤ z := hM.n_le_two_en
  have height_of_finite_family_nonneg : 0 ≤ scaling_factor_spectral_character_approximation sc g :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) beta_ne_zero.le) (Real.exp_pos _).le
  have h_good_limit_3 : g.β ≤ scaling_factor_spectral_character_approximation sc g := by
    unfold scaling_factor_spectral_character_approximation
    have : 1 ≤ (sc.n : ℝ) * Real.exp (g.K * g.η) := one_le_mul_of_one_le_of_one_le hn1 fourier_parity
    nlinarith
  have height_of_pair_u_one : scaling_factor_spectral_character_approximation sc g ≤ 2 * z * g.β := by
    unfold scaling_factor_spectral_character_approximation
    have h1 : (sc.n : ℝ) * Real.exp (g.K * g.η) ≤ z * 2 := mul_le_mul hnz implies_euclidean_plane (Real.exp_pos _).le norm_nonneg_z
    nlinarith
  have h_scaling_bound_2 : scaling_factor_spectral_character_approximation sc g ≤ g.β * sc.T := by
    have h_iter_le : 2 * z ≤ sc.T := by nlinarith
    nlinarith
  have power_le_rfl : g.β / sc.T ≤ scaling_factor_spectral_character_approximation sc g := le_trans (div_le_self beta_ne_zero.le analytic_approx) h_good_limit_3
  have hRS : main_hypothesis_bundle_main_sieve_estimate cS sc g := main_hypothesis_bundle_main_sieve_estimate.mono (by omega) hM.beta_T_bounds
  have h_one_le_mul : approx_condition_D mod_Mprime_lift sc g S z := ⟨main_hypothesis_bundle_main_sieve_estimate.mono (by omega) hM.beta_T_bounds, hM.h_z_lower_bound, hM.kappa_z_bound,
      le_trans (pow_le_pow_right₀ hS1 (by omega)) hM.s_bound_t, hM.n_le_two_en, hM.log_bound_34, hM.lower_monotone_in_level, hM.exp_neg_keta_le_three_pow, hM.eta_bound_7,
      le_trans (pow_le_pow_right₀ h_product_ge_one (by omega)) hM.threshold_bound_5⟩
  obtain ⟨hU, -⟩ := (indep_pi_iff (E := fun k ω => X k ω)).mp hX
  have h_r_bound_le_qy : (1 : ℝ) ≤ sc.Y := by
    obtain ⟨P₀, h_prime_weight_2, -⟩ := prime_weight_structure.weight_exception_sum_bound.exists sc.ω ((J α₀).names (X (α₀, ⟨0, hN1⟩)) (hU _)) sc.epsilon_lt_one
    have h7 : (7 : ℝ) ≤ P₀ := by exact_mod_cast sc.ω.prime_lower_bound_2 P₀ h_prime_weight_2
    linarith [(sc.scaled_component_has P₀ h_prime_weight_2).2]
  have h_strict_witness : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ h_r_bound_le_qy
  have hqm : ∀ c₀ : ℕ, c₀ ≤ c' → ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ q α := fun c₀ hc α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_product_ge_one hc) (by linarith)) (hF.prime_power_norm_lower_bound α)
  have witt_map_in_graded_ideal : ∀ α, 1 ≤ Ω α := fun α =>
    Nat.pos_of_dvd_of_pos (hF.h_dvd_q α) (Nat.pos_of_ne_zero (NeZero.ne (q α)))
  have hypothesis_var : ∀ α, sc.T ^ cS ≤ Ω α := by
    intro α
    have h1 : sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ 2 * sc.T ^ c' * Ω α := le_trans (hF.prime_power_norm_lower_bound α) (hF.omega_bound_5 α)
    have h_main_claim : 0 < sc.T ^ c' := pow_pos (by linarith) _
    have h_first_2 : 0 ≤ g.β ^ c' * sc.T ^ c' := mul_nonneg (pow_nonneg beta_ne_zero.le _) h_main_claim.le
    rw [mul_pow] at h1
    have h2 : g.β ^ c' * sc.T ^ c' ≤ (2 * Ω α) * sc.T ^ c' := by nlinarith
    have h3 : g.β ^ c' ≤ 2 * Ω α := le_of_mul_le_mul_right h2 h_main_claim
    have h4 : g.β ≤ g.β ^ c' := le_self_pow₀ one_le_exp_beta (by omega)
    have e1 : sc.T ^ (cS + 1) ≤ sc.T ^ (mod_Mprime_lift + cS + 30) := pow_le_pow_right₀ analytic_approx (by omega)
    have e2 : 2 * sc.T ^ cS ≤ sc.T ^ (cS + 1) := by
      rw [pow_succ]; nlinarith [pow_pos (by linarith : (0 : ℝ) < sc.T) cS]
    linarith
  have h_aeval_zero_3 : ∀ α, (Ω α : ℝ) * sc.T ^ cS ≤ q α := fun α => le_trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ analytic_approx (by omega)) (Nat.cast_nonneg _)) (hF.frame_bound_2 α)
  have he : 100 * sc.e * sc.T ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ (mod_Mprime_lift + cS + 30))⁻¹ := hM.beta_T_bounds.1.1
    have h_continuous_3 : 0 < sc.T ^ (mod_Mprime_lift + cS + 30) := pow_pos (by linarith) _
    have h2 : 100 * sc.T ≤ sc.T ^ (mod_Mprime_lift + cS + 30) := by
      have : sc.T ^ 2 ≤ sc.T ^ (mod_Mprime_lift + cS + 30) := pow_le_pow_right₀ analytic_approx (by omega)
      have lam_ge_hundred : 100 * sc.T ≤ sc.T ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right h_sc_lower_bound (by linarith)
      linarith
    have h3 : sc.e * sc.T ^ (mod_Mprime_lift + cS + 30) ≤ 1 := by
      calc _ ≤ (sc.T ^ (mod_Mprime_lift + cS + 30))⁻¹ * sc.T ^ (mod_Mprime_lift + cS + 30) := mul_le_mul_of_nonneg_right h1 h_continuous_3.le
        _ = 1 := inv_mul_cancel₀ h_continuous_3.ne'
    calc 100 * sc.e * sc.T = sc.e * (100 * sc.T) := by ring
      _ ≤ sc.e * sc.T ^ (mod_Mprime_lift + cS + 30) := mul_le_mul_of_nonneg_left h2 sc.chain_edge_lengths_positive.le
      _ ≤ 1 := h3
  have k_eta_bound_2 : (g.K : ℝ) * g.η ≤ 1 := by linarith [Real.add_one_le_exp ((g.K : ℝ) * g.η)]
  have h_nonneg_product_38 : 0 ≤ (g.K : ℝ) * g.η := mul_nonneg (Nat.cast_nonneg _) g.h_eta_pos_4.le
  have n_cast_ne_zero : (sc.n : ℝ) * (g.K * g.η) ≤ z := by nlinarith
  have n_le_iterate_g : (N : ℝ) ^ 10 ≤ sc.T := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg N) hF.lattice_norm_exp_bound 10
    rwa [← Real.rpow_natCast (sc.T ^ (1 / 10 : ℝ)) 10, ← Real.rpow_mul (by linarith),
      show (1 / 10 : ℝ) * ((10 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h
  have hs : ∀ (α : σ) (_ : Nat.Primes), (if α ∈ A then scaling_factor_spectral_character_approximation sc g else 0) = 0 ∨
      (g.β / sc.T ≤ (if α ∈ A then scaling_factor_spectral_character_approximation sc g else 0) ∧
        (if α ∈ A then scaling_factor_spectral_character_approximation sc g else 0) ≤ g.β * sc.T) := by
    intro α _
    by_cases h : α ∈ A
    · right; rw [if_pos h]; exact ⟨power_le_rfl, h_scaling_bound_2⟩
    · left; rw [if_neg h]
  have b_mem_m : ∀ (α : σ) (_ : Nat.Primes), (if α ∈ A then scaling_factor_spectral_character_approximation sc g else 0) ≤ scaling_factor_spectral_character_approximation sc g := by
    intro α _; split_ifs <;> linarith
  have h_delta_nonneg_3 : 0 < ((N : ℝ) ^ 2 * S ^ 10)⁻¹ := inv_pos.2 (mul_pos (pow_pos (by linarith) 2) (pow_pos (by linarith) 10))
  have hδ1 : ((N : ℝ) ^ 2 * S ^ 10)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_one_le_n_2) (one_le_pow₀ hS1))
  let ν : matroid_structure_entropy_decomposition_determinant_3.geometric_data w.A :=
    { supp := Ps
      n := fun ℓ => (w.A.pl ℓ).base_point (w.build_mf_scaled_t N (scaling_factor_spectral_character_approximation sc g) Ω ℓ A X)
      lub_value := fun ℓ => ((w.A.pl ℓ).g_lipschitz_and_bilinear_bound (w.build_mf_scaled_t N (scaling_factor_spectral_character_approximation sc g) Ω ℓ A X) 0).2.1 }
  have h_pos_pow : ∀ P ∈ Ps, ν.n P = (w.A.pl P).base_point (span_of_finset_pairwise Finset.univ fun k : σ × Fin N =>
      (if k.1 ∈ A then scaling_factor_spectral_character_approximation sc g else 0).toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant
        (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) := fun P _ => by
    show (w.A.pl P).base_point (w.build_mf_scaled_t N (scaling_factor_spectral_character_approximation sc g) Ω P A X) = _
    rw [sieve_error_bounds.sieve_weighted_sum_bounds.weighted_sum_decomposition_sieve_weighted_sum_bounds_3 w N (scaling_factor_spectral_character_approximation sc g) Ω P A X hX]
  obtain ⟨y, hyR, h_directed, h_approx_growth⟩ := h_intro_59 w hI sc g hRS σ h_length_bound_2 approx_condition_A hf (fun _ => g.β * Real.exp (g.K * g.η))
    (fun α => sieve_error_bounds.sieve_weighted_sum_bounds.congr_ae_exp (approx_condition_A α)) q z (hqm cS (by omega)) hF.log_q_le_t hypothesis_z J (S ^ c₂')
    (g.β * S ^ c₂') (S ^ 7)⁻¹ √((Fintype.card σ : ℝ) * (z + 1)) (one_le_pow₀ hS1)
    (fun X' hX' => hC w sc g S z h_one_le_mul σ h_local_property (fun α => (approx_condition_A α).iterative_join) hF.tiles q (hqm mod_Mprime_lift (by omega)) hF.log_q_le_t J X' hX')
    (fun X' hX' => sieve_error_bounds.sieve_weighted_sum_bounds.character_sum_bound w J hF.tiles n_cast_ne_zero he X' hX')
    Ω witt_map_in_graded_ideal hypothesis_var h_aeval_zero_3 Ps (fun P hP => (hPs P hP).2) (fun α _ => if α ∈ A then scaling_factor_spectral_character_approximation sc g else 0)
    (fun _ => scaling_factor_spectral_character_approximation sc g) hs b_mem_m (fun _ => height_of_finite_family_nonneg) (fun _ => h_scaling_bound_2) N hN1 ((N : ℝ) ^ 2 * S ^ 10)⁻¹ h_delta_nonneg_3 hδ1 X hX ν rfl h_pos_pow
  have h_sieve_vanishes : (w.build_mf_from_j_x N J X).step_mean = 0 :=
    w.sum_vanishes Finset.univ _ fun k _ => (J k.1).mean _ (hU k)
  have step_mean_zero_18 : ∀ P : Nat.Primes, (w.build_mf_scaled_t N (scaling_factor_spectral_character_approximation sc g) Ω P A X).step_mean = 0 := by
    intro P
    unfold main_construction_data_additive_combinatorics_sieve.build_mf_scaled_t
    exact w.sum_vanishes _ _ fun k _ =>
      (sieve_error_bounds.sieve_weighted_sum_bounds.scaled_vector_properties w Ω P X hX (fun _ => (scaling_factor_spectral_character_approximation sc g).toNNReal) k).1
  have hb : ∀ P ∈ Ps, (w.A.pl P).b y (ν.n P) - (√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (scaling_factor_spectral_character_approximation sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z)) ≤
      w.apply_pl_b_to_v P (w.build_mf_from_j_x N J X) (w.build_mf_scaled_t N (scaling_factor_spectral_character_approximation sc g) Ω P A X) := by
    intro P _
    have hl := b_lipschitz_in_y_additive_combinatorics_sieve (w.A.pl P) hyR.mean h_sieve_vanishes (ν.lub_value P)
    have hd : dist (ν.n P) filtration_data_field_galois_approximation.o = norm_from_origin (w.build_mf_scaled_t N (scaling_factor_spectral_character_approximation sc g) Ω P A X) := by
      show dist ((w.A.pl P).base_point (w.build_mf_scaled_t N (scaling_factor_spectral_character_approximation sc g) Ω P A X)) filtration_data_field_galois_approximation.o = _
      rw [(w.A.pl P).dist_projection_to_origin_eq_norm, zero_component_implies_identity_additive_combinatorics_sieve (step_mean_zero_18 P)]
    have hn := sieve_error_bounds.sieve_weighted_sum_bounds.constructed_object_vanishes_with_bound w N height_of_finite_family_nonneg Ω P A X hX norm_nonneg_z hF.log_q_le_t
    have H_product_rule : dist y (w.build_mf_from_j_x N J X) * dist (ν.n P) filtration_data_field_galois_approximation.o ≤ (√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (scaling_factor_spectral_character_approximation sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z)) := by
      rw [hd]; exact mul_le_mul h_directed hn (norm_nonneg_normed_cone_structure_3 _) (le_trans dist_nonneg h_directed)
    have h2 := (abs_le.mp hl).2
    show _ ≤ (w.A.pl P).b (w.build_mf_from_j_x N J X) (ν.n P)
    linarith
  have h_d_eq_eval : 0 ≤ w.d.D y := w.d.nonneg_D_when_N_zero hyR.fin
  have degree_weighted_log_eq : w.d.corrected_integral_def ν y = w.d.D y - ∑ P ∈ Ps, Real.log P * (w.A.pl P).b y (ν.n P) := rfl
  have hγ : ∀ P ∈ Ps, ∑ α, ((approx_condition_A α).defect_term (g.β * Real.exp (g.K * g.η)) (if α ∈ A then scaling_factor_spectral_character_approximation sc g else 0) P -
      g.β / (2 * sc.T)) = (∑ α ∈ A, (approx_condition_A α).weighted_sum_exp) - (Fintype.card σ : ℝ) * (g.β / (2 * sc.T)) := by
    intro P hP
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    have h1 : ∀ α, (approx_condition_A α).defect_term (g.β * Real.exp (g.K * g.η)) (if α ∈ A then scaling_factor_spectral_character_approximation sc g else 0) P =
        if α ∈ A then (approx_condition_A α).weighted_sum_exp else 0 := by
      intro α
      split_ifs
      · exact sieve_error_bounds.sieve_weighted_sum_bounds.sieve_function_stabilizes_at_large_P sc (approx_condition_A α) (hf α) (hPs P hP).1
      · exact sieve_error_bounds.sieve_weighted_sum_bounds.sieve_function_zero_at_zero (approx_condition_A α) _ _
    rw [Finset.sum_congr rfl fun α _ => h1 α, Finset.sum_ite_mem, Finset.univ_inter]
  have h_x_nonneg : ∑ P ∈ Ps, Real.log P * ((N : ℝ) * (∑ α, ((approx_condition_A α).defect_term (g.β * Real.exp (g.K * g.η))
        (if α ∈ A then scaling_factor_spectral_character_approximation sc g else 0) P - g.β / (2 * sc.T)) - (S ^ 7)⁻¹ * (10 * scaling_factor_spectral_character_approximation sc g * √((Fintype.card σ : ℝ) * z))) -
        (√(N : ℝ) * (√((Fintype.card σ : ℝ) * (z + 1)) + (S ^ 7)⁻¹) + 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (10 * scaling_factor_spectral_character_approximation sc g * √((Fintype.card σ : ℝ) * z))) =
      (∑ P ∈ Ps, Real.log P) * ((N : ℝ) * (((∑ α ∈ A, (approx_condition_A α).weighted_sum_exp) - (Fintype.card σ : ℝ) * (g.β / (2 * sc.T))) - (S ^ 7)⁻¹ * (10 * scaling_factor_spectral_character_approximation sc g * √((Fintype.card σ : ℝ) * z))) - (√(N : ℝ) * (√((Fintype.card σ : ℝ) * (z + 1)) + (S ^ 7)⁻¹) + 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (10 * scaling_factor_spectral_character_approximation sc g * √((Fintype.card σ : ℝ) * z))) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun P hP => by rw [hγ P hP]
  rw [h_x_nonneg] at h_approx_growth
  obtain ⟨hE, prime_ideal_preserved⟩ := sieve_error_bounds.main_error_log_bound.support_element_bounds c₂' h_height_bound_6 norm_nonneg_z h_witness_3 from_membership h_local_property n_at_least_20 n_le_iterate_g hST pow_thirty_le_beta height_of_finite_family_nonneg height_of_pair_u_one
  have h_log_nonneg_59 : 0 ≤ (∑ P ∈ Ps, Real.log P) :=
    Finset.sum_nonneg fun P _ => Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have quadratic_form_bound_by_rank : ∑ P ∈ Ps, Real.log P * (w.A.pl P).b y (ν.n P) - (∑ P ∈ Ps, Real.log P) * ((√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (scaling_factor_spectral_character_approximation sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z))) ≤
      ∑ P ∈ Ps, Real.log P * w.apply_pl_b_to_v P (w.build_mf_from_j_x N J X) (w.build_mf_scaled_t N (scaling_factor_spectral_character_approximation sc g) Ω P A X) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun P hP => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hb P hP) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
  have hgoal : ∑ P ∈ Ps, Real.log P * (w.apply_pl_b_to_v P (w.build_mf_from_j_x N J X) (w.build_mf_scaled_t N (scaling_factor_spectral_character_approximation sc g) Ω P A X) -
      (N : ℝ) * (∑ α ∈ A, (approx_condition_A α).weighted_sum_exp)) = ∑ P ∈ Ps, Real.log P * w.apply_pl_b_to_v P (w.build_mf_from_j_x N J X) (w.build_mf_scaled_t N (scaling_factor_spectral_character_approximation sc g) Ω P A X) -
        (∑ P ∈ Ps, Real.log P) * ((N : ℝ) * (∑ α ∈ A, (approx_condition_A α).weighted_sum_exp)) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun P _ => by ring
  have hcast : ((Fintype.card σ * N : ℕ) : ℝ) = (Fintype.card σ : ℝ) * (N : ℝ) := by push_cast; ring
  rw [hgoal, hcast]
  have he_exists := mul_le_mul_of_nonneg_left hE h_log_nonneg_59
  have fiber_product_construction : (∑ P ∈ Ps, Real.log P) * ((N : ℝ) * (((∑ α ∈ A, (approx_condition_A α).weighted_sum_exp) - (Fintype.card σ : ℝ) * (g.β / (2 * sc.T))) - (S ^ 7)⁻¹ * (10 * scaling_factor_spectral_character_approximation sc g * √((Fintype.card σ : ℝ) * z))) - (√(N : ℝ) * (√((Fintype.card σ : ℝ) * (z + 1)) + (S ^ 7)⁻¹) + 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (10 * scaling_factor_spectral_character_approximation sc g * √((Fintype.card σ : ℝ) * z))) - (∑ P ∈ Ps, Real.log P) * ((√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (scaling_factor_spectral_character_approximation sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z))) - (∑ P ∈ Ps, Real.log P) * ((N : ℝ) * (∑ α ∈ A, (approx_condition_A α).weighted_sum_exp)) = -((∑ P ∈ Ps, Real.log P) * ((N : ℝ) * ((Fintype.card σ : ℝ) * (g.β / (2 * sc.T))) + (N : ℝ) * ((S ^ 7)⁻¹ * (10 * scaling_factor_spectral_character_approximation sc g * √((Fintype.card σ : ℝ) * z))) + (√(N : ℝ) * (√((Fintype.card σ : ℝ) * (z + 1)) + (S ^ 7)⁻¹) + 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (10 * scaling_factor_spectral_character_approximation sc g * √((Fintype.card σ : ℝ) * z)) + (√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (scaling_factor_spectral_character_approximation sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z)) )) := by ring
  have group_convolution_form : (∑ P ∈ Ps, Real.log P) * ((Fintype.card σ : ℝ) * (N : ℝ)) * g.β / S ^ 4 = (∑ P ∈ Ps, Real.log P) * ((Fintype.card σ : ℝ) * (N : ℝ) * g.β / S ^ 4) := by ring
  linarith

end spectral_character_approximation
