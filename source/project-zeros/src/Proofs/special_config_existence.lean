module

public import Proofs.probability_polynomial_bound
public import Proofs.siegel_lemma_conditions
public import Proofs.galois_sieve_bound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.large_parameter_existence

open additive_combinatorics_sieve

theorem existence_of_special_configuration_large_parameter_existence : ∃ vec_to_int : ℕ, ∀ box_theta_transform c : ℕ, (box_theta_transform + 1) * vec_to_int ≤ c → 20 * (box_theta_transform + 2) ≤ c →
    ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {B x : ℝ} {sc sc' : sieve_parameter_context} {h : ℝ}, mirror_pair_structure c B x sc h →
    sc'.ω = sc.ω → sc'.n = sc.n → sc'.T = sc.T → sc'.e = (sc.T ^ (box_theta_transform + 1))⁻¹ → sc'.τ = sc.τ →
    sc'.G = sc.G → sc'.lo = sc.lo → sc'.Y = sc.Y →
    ∀ {β₀ η : ℝ} {n N M : ℕ} (f : Fin N → ℤ → ℕ), 0 < β₀ → β₀ ≤ 1 / 100 → 0 < η → η ≤ 1 / 50 →
    ((ceil_beta_over_eta β₀ η : ℤ) : ℝ) ≤ sc.T → (∀ t, bounded_frequency_condition_spectral_character_approximation β₀ η n (f t)) → n ≤ sc.n →
    ∀ (q : ℕ) [NeZero q], sc.Y ^ sc.n * (h * sc.T ^ (box_theta_transform + 1)) ^ vec_to_int ≤ q → (q : ℝ) ≤ Real.exp sc.T →
    Nonempty (∀ α : Fin N × Fin n × Fin M,
      w.field_sieve_data sc' q (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved fun k => f α.1 k - α.2.1) h η)) := by
  obtain ⟨vec_to_int, left_kernel_of_one_minus_eps⟩ := spectral_character_approximation.main_existence_with_polynomial_bound
  refine ⟨vec_to_int, ?_⟩
  intro box_theta_transform c hc1 _ w B x sc sc' h hs hω hn hT he hτ hG hlo hY β₀ η n N M f beta_ne_zero _ h_cc_nonzero eta_le_one hK hW hnn
    q _ integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_continuous_3 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ analytic_approx
  have norm_le_one_2 : (1 : ℝ) ≤ h := h_continuous_3.trans hs.t_pow_le_h
  have h_extra_6 : vec_to_int ≤ c := le_trans (Nat.le_mul_of_pos_left vec_to_int (Nat.succ_pos box_theta_transform)) hc1
  have hTT' : sc.T ≤ sc.T ^ (box_theta_transform + 1) := le_self_pow₀ analytic_approx (Nat.succ_ne_zero box_theta_transform)
  have h_power_le_bound : (sc.T ^ (box_theta_transform + 1)) ^ vec_to_int ≤ sc.T ^ c := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ analytic_approx hc1
  have pow_pos_bound : 0 < (sc.T ^ (box_theta_transform + 1)) ^ vec_to_int := pow_pos (pow_pos valuation_subring_integral _) _
  have beta_in_t : (h * sc.T ^ (box_theta_transform + 1)) ^ vec_to_int ≤ (h * sc.T) ^ c := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ norm_le_one_2 h_extra_6) h_power_le_bound pow_pos_bound.le (pow_nonneg (by linarith) _)
  have hinv : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ (box_theta_transform + 1)) ^ vec_to_int)⁻¹ := inv_anti₀ pow_pos_bound h_power_le_bound
  have h_norm_pow_pos : 0 ≤ ceil_beta_over_eta β₀ η := by
    unfold ceil_beta_over_eta
    exact Int.ceil_nonneg (div_pos beta_ne_zero h_cc_nonzero).le
  have h_intersection_eq : (((ceil_beta_over_eta β₀ η).toNat : ℕ) : ℝ) = ((ceil_beta_over_eta β₀ η : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h_norm_pow_pos]
  have k_eta_bound_2 : (((ceil_beta_over_eta β₀ η).toNat : ℕ) : ℝ) * η ≤ 1 := by
    rw [h_intersection_eq]
    have h1 : ((ceil_beta_over_eta β₀ η : ℤ) : ℝ) < β₀ / η + 1 := by
      unfold ceil_beta_over_eta
      exact Int.ceil_lt_add_one _
    have h2 : (β₀ / η + 1) * η = β₀ + η := by
      rw [add_mul, div_mul_cancel₀ _ h_cc_nonzero.ne', one_mul]
    have h3 := mul_lt_mul_of_pos_right h1 h_cc_nonzero
    linarith
  let g : Parameters := ⟨h, η, (ceil_beta_over_eta β₀ η).toNat, by linarith, h_cc_nonzero, eta_le_one⟩
  have h_extra_27 : integral_section_main vec_to_int sc' g (sc.T ^ (box_theta_transform + 1)) := by
    unfold integral_section_main
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (((ceil_beta_over_eta β₀ η).toNat : ℕ) : ℝ) ≤ _
      rw [h_intersection_eq]
      exact hK.trans hTT'
    · show Real.exp ((((ceil_beta_over_eta β₀ η).toNat : ℕ) : ℝ) * η) ≤ _
      calc Real.exp _ ≤ Real.exp 1 := Real.exp_le_exp.2 k_eta_bound_2
        _ ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
        _ ≤ sc.T := by linarith [sc.sc_T_lower_bound]
        _ ≤ _ := hTT'
    · exact h_power_le_bound.trans hs.t_pow_le_h
    · rw [hlo]
      exact beta_in_t.trans hs.lower_endpoint_bound
    · rw [hω]
      exact beta_in_t.trans hs.scale_bound
    · rw [hlo]
      exact hs.lo_is_nat_floor
    · rw [hω, hlo]
      intro P hP
      obtain ⟨h1, h2⟩ := hs.thin P hP
      refine ⟨h1, h2.trans ?_⟩
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    · rw [hY, hlo]
      exact hs.Y_sandwich_bound
  have hτ' : sc'.τ ≤ ((sc.T ^ (box_theta_transform + 1)) ^ vec_to_int)⁻¹ := by
    rw [hτ]
    have he0 := sc.chain_edge_lengths_positive
    have moller_character_formula : 0 ≤ sc.e / sc.T := div_nonneg he0.le valuation_subring_integral.le
    have moller_column_decomposition : sc.e / sc.T ≤ sc.e := div_le_self he0.le analytic_approx
    have hi1 : (sc.T ^ c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h_continuous_3
    have he1 := hs.linear_log_cubic_bound
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_le_bound_2
      _ ≤ sc.e / sc.T := pow_le_of_le_one moller_character_formula (by linarith) (by norm_num)
      _ ≤ _ := by linarith
  have intro_hypothesis : ∀ α : Fin N × Fin n × Fin M,
      (grid_function_type.exists_J_prime_halved fun k => f α.1 k - α.2.1).valid_encoding_structure_conditional_midpoint_protocol sc'.n 0 (ceil_beta_over_eta β₀ η) := by
    intro α
    obtain ⟨hle, hsupp⟩ := hW α.1
    refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k kernel_nonzero_2 => ?_⟩
    · simp only [grid_function_type.exists_J_prime_halved]
      split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
    · simp only [grid_function_type.exists_J_prime_halved]
      split_ifs <;> first | exact le_rfl | exact zero_le_one
    · simp only [grid_function_type.exists_J_prime_halved]
      have := hle k
      rw [hn] at hj
      exact if_neg (by omega)
    · have hj : j < f α.1 k - α.2.1 := by
        by_contra hc
        exact kernel_nonzero_2 (by simp only [grid_function_type.exists_J_prime_halved]; exact if_neg hc)
      have hf : f α.1 k ≠ 0 := by omega
      obtain ⟨h0, h1⟩ := hsupp k hf
      refine ⟨h0, ?_⟩
      have h2 : ((k : ℝ) + 1) ≤ β₀ / η := (le_div_iff₀ h_cc_nonzero).2 h1
      have h3 : (((k + 1 : ℤ)) : ℝ) ≤ ((ceil_beta_over_eta β₀ η : ℤ) : ℝ) := by
        push_cast
        unfold ceil_beta_over_eta
        exact h2.trans (Int.le_ceil _)
      have h4 : k + 1 ≤ ceil_beta_over_eta β₀ η := by exact_mod_cast h3
      omega
  have hk : ceil_beta_over_eta β₀ η ≤ (g.K : ℤ) := Int.self_le_toNat _
  have h_deriv_ne_zero : sc'.Y ^ sc'.n * (g.β * sc.T ^ (box_theta_transform + 1)) ^ vec_to_int ≤ q := by
    rw [hY, hn]
    exact integral_valued_implies_bounded_denominator
  have h_valuation_le : (q : ℝ) ≤ Real.exp sc'.T := by
    rw [hT]
    exact norm_inv_two_rat_le_one
  exact left_kernel_of_one_minus_eps w sc' g (sc.T ^ (box_theta_transform + 1)) (by rw [hT]; exact hTT') (by rw [he]) h_extra_27
    (by rw [hG]; exact beta_in_t.trans hs.threshold_bound_5) hτ' (by rw [hτ]; exact hs.h_inv_le_tau)
    (fun α : Fin N × Fin n × Fin M => grid_function_type.exists_J_prime_halved fun k => f α.1 k - α.2.1) (ceil_beta_over_eta β₀ η) intro_hypothesis hk
    q h_deriv_ne_zero h_valuation_le

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.large_parameter_existence
