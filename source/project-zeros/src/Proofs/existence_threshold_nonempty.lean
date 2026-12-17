module
public import Proofs.lattice_encoding_bounds
public import Proofs.smooth_majorant_sieve
public import Proofs.sieve_gauss_sum_distance

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.large_sieve_decoupling.existence_threshold_nonempty

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main spectral_character_approximation.sieve_construction_estimates spectral_character_approximation.Filter spectral_character_approximation.Base

theorem main_existence_theorem_existence_threshold_nonempty (hH : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ cS c₀ : ℕ, ∀ C c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η ε Θ : ℝ) (m κ kl uniform_zero_bound N R : ℕ),
    lattice_parameter_constraints ce C c B x sc h η ε Θ m κ kl uniform_zero_bound N R →
    ∀ P : grid_function_type, P.valid_encoding_structure_conditional_midpoint_protocol m (-(kl : ℤ)) uniform_zero_bound →
      (∀ (Q : ℕ) [NeZero Q], ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ Real.log Q →
        Real.log Q ≤ sc.T / 4 → Nonempty (w.field_sieve_data sc Q (P.iterative_join h η))) ∧
      ∀ (q : ℕ) [NeZero q], (16 / ε) ^ m * sc.T ^ cS ≤ q → Real.log q ≤ sc.T / 4 →
        ∃ ζ : structure_with_cell_distance_bound w sc q (P.iterative_join h η), approximation_structure_zmod_equidistribution_main ζ := by
  obtain ⟨param_zero, hce⟩ := spectral_character_approximation.canonical_submodule_pair.theorem_sieve_with_prime_q0 hH
  refine ⟨param_zero, fun ce h_discriminant_eq_2 => ?_⟩
  obtain ⟨cS, imag_lower_bound⟩ := hce ce h_discriminant_eq_2
  refine ⟨cS, max cS 3, fun C c hc B x w sc h η ε Θ m κ kl uniform_zero_bound N R hS P hP => ?_⟩
  have cs_le_c : cS ≤ c := le_trans (le_max_left _ _) hc
  have hc3 : 3 ≤ c := le_trans (le_max_right _ _) hc
  have hη := hS.hη
  have eta_bound := hS.eta_bound
  have hε := hS.ε_pos
  have hε' := hS.epsilon_upper_bound_one_over_hundred
  have hΘ := hS.hundred_le_Theta
  have h_param_16 := hS.h_inv_eps_le_theta
  have h_inv_eta_le_theta := hS.eta_inv_bound
  have h_scaled_bound_le_threshold : Θ ^ 3 ≤ sc.T := le_trans (pow_le_pow_right₀ (by linarith) hc3) hS.theta_c_le_t
  have theta_cubed_bound : Θ ^ 3 = Θ * Θ * Θ := by ring
  have theta_le_theta_sq : 100 * Θ ≤ Θ * Θ := by nlinarith
  have hundred_times_sq_le_cube : 100 * (Θ * Θ) ≤ Θ * Θ * Θ := by nlinarith
  have h_sc_lower_bound : 100 ≤ sc.T := by nlinarith
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_epsilon_eq_inv : (10 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    linarith [show (10 : ℝ)⁻¹ = 1 / 10 by norm_num]
  have h_log_nonneg_22 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by linarith)
  have h_log_inv_bound : Real.log ε⁻¹ ≤ Θ := by
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr hε)
    linarith
  have h_log_two_nonneg : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have log_two_nonneg_2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have he1 : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have h_w_eta_bound : Real.exp η ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have h_exp_bound_13 : Real.exp (2 * η) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have exp_two_eta_lt : Real.exp (2 * η) < 2.7182818286 := by
    have := Real.exp_one_lt_d9
    linarith
  have h_coeff_integrality : (uniform_zero_bound : ℝ) * η < Real.log 2 + η := by
    have h1 : (uniform_zero_bound : ℝ) < Real.log 2 / η + 1 := by
      rw [hS.lattice_param_eq]
      exact Nat.ceil_lt_add_one (div_nonneg log_two_nonneg_2 hη.le)
    have := mul_lt_mul_of_pos_right h1 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have exists_compatible_beta : (kl : ℝ) * η < Real.log ε⁻¹ + η := by
    have h1 : (kl : ℝ) < Real.log ε⁻¹ / η + 1 := by
      rw [hS.perm_commutes_with_indexing]
      exact Nat.ceil_lt_add_one (div_nonneg h_log_nonneg_22 hη.le)
    have := mul_lt_mul_of_pos_right h1 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h_theta_bound : (uniform_zero_bound : ℝ) ≤ Θ + 1 := by
    have h1 : (uniform_zero_bound : ℝ) < Real.log 2 / η + 1 := by
      rw [hS.lattice_param_eq]
      exact Nat.ceil_lt_add_one (div_nonneg log_two_nonneg_2 hη.le)
    have h2 : Real.log 2 / η ≤ 1 * Θ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul h_log_two_nonneg.le h_inv_eta_le_theta (inv_nonneg.mpr hη.le) (by norm_num)
    linarith
  have h_kl_bound : (kl : ℝ) ≤ Θ * Θ + 1 := by
    have h1 : (kl : ℝ) < Real.log ε⁻¹ / η + 1 := by
      rw [hS.perm_commutes_with_indexing]
      exact Nat.ceil_lt_add_one (div_nonneg h_log_nonneg_22 hη.le)
    have h2 : Real.log ε⁻¹ / η ≤ Θ * Θ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul h_log_inv_bound h_inv_eta_le_theta (inv_nonneg.mpr hη.le) (by linarith)
    linarith
  have quadratic_form_real_part_nonnegativity : ⌊8 / ε⌋₊ ≠ 0 := (Nat.floor_pos.mpr (by rw [le_div_iff₀ hε]; linarith)).ne'
  obtain ⟨q₀, h_q0, h_prime_lt_two_mul, h_exists_8⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊8 / ε⌋₊ quadratic_form_real_part_nonnegativity
  have h_eps_inv_bound : 8 * ε⁻¹ ≤ (q₀ : ℝ) := by
    have h1 := Nat.lt_floor_add_one (8 / ε)
    have h2 : ((⌊8 / ε⌋₊ : ℕ) : ℝ) + 1 ≤ q₀ := by exact_mod_cast h_prime_lt_two_mul
    have h3 : (8 : ℝ) / ε = 8 * ε⁻¹ := div_eq_mul_inv _ _
    linarith
  have h_q0_le : (q₀ : ℝ) ≤ 16 / ε := by
    have h1 : (q₀ : ℝ) ≤ 2 * ((⌊8 / ε⌋₊ : ℕ) : ℝ) := by exact_mod_cast h_exists_8
    have h2 := Nat.floor_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hε.le)
    have h3 : (16 : ℝ) / ε = 2 * (8 / ε) := by ring
    linarith
  have q0_le_sc_t : (q₀ : ℝ) ≤ sc.T := by
    have h3 : (16 : ℝ) / ε = 16 * ε⁻¹ := by ring
    nlinarith
  have hSup := imag_lower_bound c cs_le_c B x w sc h η m (-(kl : ℤ)) (uniform_zero_bound : ℤ) q₀
    (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) (sc.T / 4) hS.transcendental_adjoin_dedekind_finite hS.main_hypothesis_implies_conclusion_main_hypothesis_bundle hη eta_bound
    (by omega) h_q0 q0_le_sc_t
    (by
      refine le_trans (Real.exp_le_exp.mpr (?_ : _ ≤ Real.log 2 + Real.log ε⁻¹ + 2 * η)) ?_
      · push_cast
        linarith
      · rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (inv_pos.mpr hε)]
        have h1 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_sc_lower_bound
        have h2 : 8 * ε⁻¹ * (99 / 100) ≤ (q₀ : ℝ) * (1 - 1 / sc.T) :=
          mul_le_mul h_eps_inv_bound (by linarith) (by norm_num) (by positivity)
        have h3 : 2 * ε⁻¹ * Real.exp (2 * η) ≤ 2 * ε⁻¹ * 2.7182818286 :=
          mul_le_mul_of_nonneg_left exp_two_eta_lt.le (by positivity)
        nlinarith)
    (by
      refine le_trans (Real.exp_le_exp.mpr (?_ : _ ≤ Real.log ε⁻¹ + η)) ?_
      · push_cast
        linarith
      · rw [Real.exp_add, Real.exp_log (inv_pos.mpr hε)]
        have h1 : ε⁻¹ * Real.exp η ≤ Θ * 3 :=
          mul_le_mul h_param_16 (by linarith) (Real.exp_pos _).le (by linarith)
        nlinarith)
    (by
      have hβ := hS.h_decay_bound_5
      simp only [make_decay_params] at hβ
      convert hβ using 3 <;> (push_cast; ring))
    (by
      refine le_trans (Real.exp_le_exp.mpr (?_ : _ ≤ Real.log 2 + η)) ?_
      · push_cast
        linarith
      · rw [Real.exp_add, Real.exp_log (by norm_num)]
        nlinarith)
    (by
      push_cast
      nlinarith)
    hS.m_leq_D_n le_rfl le_rfl
  obtain ⟨h_move_eq_2, hcell⟩ := hSup P hP
  refine ⟨fun Q h_log_height_nonneg_2 h_q_plus_one_bound card_lower_bound_5 => @h_move_eq_2 Q h_log_height_nonneg_2 h_q_plus_one_bound card_lower_bound_5, fun q zero_character_bounded_denominator integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one => @hcell q zero_character_bounded_denominator ?_ norm_inv_two_rat_le_one⟩
  have pow_k_eq_16 : (0 : ℝ) < 16 / ε := div_pos (by norm_num) hε
  have hpos : 0 < (16 / ε) ^ m * sc.T ^ cS := mul_pos (pow_pos pow_k_eq_16 m) (pow_pos valuation_subring_integral cS)
  have h1 := Real.log_le_log hpos integral_valued_implies_bounded_denominator
  rw [Real.log_mul (pow_pos pow_k_eq_16 m).ne' (pow_pos valuation_subring_integral cS).ne', Real.log_pow, Real.log_pow] at h1
  have h_q0_norm_pos : (0 : ℝ) < q₀ := by exact_mod_cast h_q0.pos
  have hlq := Real.log_le_log h_q0_norm_pos h_q0_le
  have h2 : (m : ℝ) * Real.log q₀ ≤ m * Real.log (16 / ε) := mul_le_mul_of_nonneg_left hlq (Nat.cast_nonneg _)
  linarith

end spectral_character_approximation.Base.large_sieve_decoupling.existence_threshold_nonempty
