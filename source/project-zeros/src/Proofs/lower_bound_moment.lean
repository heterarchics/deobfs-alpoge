module
public import Proofs.lattice_encoding_bounds
public import Proofs.filtered_coefficients
public import Proofs.sieve_weighted_indicator
public import Proofs.carry_truncation_partition
public import Proofs.sieve_equidistribution_estimate
public import Proofs.bijective_action_lattice_bound
public import Proofs.filter_construction_orthogonality
public import Proofs.entropy_combination_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.main_existence_and_moment_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.Filter spectral_character_approximation.pairing_pattern_structure spectral_character_approximation.sieve_construction_estimates spectral_character_approximation.cone_evaluation_bounds

theorem main_lower_bound_existence_main_existence_and_moment_bounds (hH : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∀ algebraic_height_bounds_3 : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η ε Θ : ℝ) (m κ kl uniform_zero_bound N R : ℕ) [NeZero N],
    ∀ hS : lattice_parameter_constraints ce C c B x sc h η ε Θ m κ kl uniform_zero_bound N R,
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ (a : Fin κ → ℕ → ℝ → ℝ≥0), (∀ φ, additive_combinatorics_sieve.weighted_integral_sum_additive_combinatorics_sieve sc.n (a φ) (a φ) ≤ sc.T) →
    ∀ J₀ : ∀ φ, w.field_sieve_data sc q (a φ),
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), bounded_injective_encoding algebraic_height_bounds_3 𝓔 N →
      (N : ℝ) * (algebraic_height_bounds_3 : ℝ) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 * sc.T ^ 4 ≤ 2 ^ e →
    ∀ v : option_int_type, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (make_filter_object (w := w) m v (lifted_eval 𝓔 N))) ((R : ℝ) / (base_height_threshold h : ℝ)) (zmod_equidistribution_main.sieve_decay_power sc 5) := by
  obtain ⟨galois_orbit_finiteness_2, hCf⟩ := spectral_character_approximation.Filter.filter_existence_bound.smul_bounded_existence
  refine ⟨0, fun ce _ algebraic_height_bounds_3 => ⟨galois_orbit_finiteness_2 + algebraic_height_bounds_3 + 3, fun C hC => ⟨0, fun c _ => ?_⟩⟩⟩
  intro B x w sc h η ε Θ m κ kl uniform_zero_bound N R _ hS e q _ _ _ _ _ a _ _ 𝓔 h_approx_cond_14 _ v boolean_component_weight
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have norm_le_one_2 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ analytic_approx) hS.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith [hS.hundred_le_Theta]
  have h_log_theta_nonneg : 0 ≤ Real.log Θ := Real.log_nonneg (by linarith [hS.hundred_le_Theta])
  have h_log_abs_norm : Real.log sc.T ≤ Θ := by
    have := hS.log_scale_bound
    rw [Real.log_mul (by linarith) (by linarith)] at this
    linarith [Real.log_nonneg norm_le_one_2]
  have h_elem_bound : (algebraic_height_bounds_3 : ℝ) ≤ Θ := le_trans (by exact_mod_cast (show algebraic_height_bounds_3 ≤ C by omega)) hS.c_le_theta
  have mf_height_exponent_bound : Θ + 3 * (Θ * Real.log Θ) ≤ Θ ^ 2 := by
    have hs : Real.sqrt Θ ^ 2 = Θ := Real.sq_sqrt h_cast_nonneg_4.le
    have h_nonzero_action : 10 ≤ Real.sqrt Θ := by
      have := Real.sqrt_le_sqrt (show (10 : ℝ) ^ 2 ≤ Θ by linarith [hS.hundred_le_Theta])
      rwa [Real.sqrt_sq (by norm_num)] at this
    have h_log_le_theta_3 : Real.log Θ ≤ 2 * Real.sqrt Θ := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 h_cast_nonneg_4)
      rw [Real.log_sqrt h_cast_nonneg_4.le] at h1
      linarith
    have a1 := mul_le_mul_of_nonneg_left h_log_le_theta_3 h_cast_nonneg_4.le
    have a2 := mul_le_mul_of_nonneg_left h_nonzero_action (mul_nonneg h_cast_nonneg_4.le (Real.sqrt_nonneg Θ))
    have a3 : Θ * Real.sqrt Θ * Real.sqrt Θ = Θ ^ 2 := by rw [mul_assoc, ← sq, hs]; ring
    have a_le_t_minus_invR_times_J_with_Q : Θ ≤ Θ * Real.sqrt Θ := le_mul_of_one_le_right h_cast_nonneg_4.le (by linarith)
    linarith
  have h_log_bound_74 : Real.log ((N : ℝ) * (algebraic_height_bounds_3 : ℝ) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3) ≤ Θ ^ 2 := by
    rcases eq_or_ne ((N : ℝ) * (algebraic_height_bounds_3 : ℝ) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3) 0 with h0 | h0
    · rw [h0, Real.log_zero]
      positivity
    · obtain ⟨h12, h3⟩ := mul_ne_zero_iff.1 h0
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h12
      rw [Real.log_mul h12 h3, Real.log_mul h1 h2, Real.log_pow, Real.log_pow]
      have hCs : (algebraic_height_bounds_3 : ℝ) ≠ 0 := fun hc => h2 (by rw [hc]; exact zero_pow (by have := hS.m_pos; omega))
      have term_kwgmbk : (0 : ℝ) < algebraic_height_bounds_3 := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hCs)
      have h_log_le_theta_2 : Real.log algebraic_height_bounds_3 ≤ Real.log Θ := Real.log_le_log term_kwgmbk h_elem_bound
      have h_card_le_m : Real.log ((κ : ℝ) * m) ≤ 2 * Real.log Θ := by
        rcases eq_or_lt_of_le (mul_nonneg (Nat.cast_nonneg κ) (Nat.cast_nonneg m) : (0 : ℝ) ≤ κ * m) with hz | hz
        · rw [← hz, Real.log_zero]
          linarith
        · calc Real.log ((κ : ℝ) * m) ≤ Real.log (Θ * Θ) :=
                Real.log_le_log hz (mul_le_mul hS.kappa_le_theta_2 hS.m_le_theta (Nat.cast_nonneg _) h_cast_nonneg_4.le)
            _ = 2 * Real.log Θ := by rw [Real.log_mul h_cast_nonneg_4.ne' h_cast_nonneg_4.ne']; ring
      have t1 := mul_le_mul_of_nonneg_left h_log_le_theta_2 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
      have t2 := mul_le_mul_of_nonneg_right hS.m_le_theta h_log_theta_nonneg
      have bound_on_bind_one_pow_lie_lattice_entry_bounds := mul_le_mul_of_nonneg_left h_card_le_m (Nat.cast_nonneg algebraic_height_bounds_3 : (0 : ℝ) ≤ algebraic_height_bounds_3)
      have symplectic_action_implies_matrix_en := mul_le_mul_of_nonneg_right h_elem_bound (show 0 ≤ 2 * Real.log Θ by linarith)
      linarith [hS.lattice_norm_exp_bound]
  have h_o_nonneg : 0 < zmod_equidistribution_main.sieve_decay_power sc 5 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_pos_of_pos valuation_subring_integral _
  have h_eq_image : zmod_equidistribution_main.sieve_decay_power sc 5 ≤ 1 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num)
  have hlo : Real.log (zmod_equidistribution_main.sieve_decay_power sc 5)⁻¹ ≤ Θ := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [Real.log_inv, Real.log_rpow valuation_subring_integral]
    linarith [Real.log_nonneg analytic_approx]
  have hϖ : (base_height_threshold h : ℝ) = 2 / 5 * h := by
    unfold base_height_threshold
    exact Real.coe_toNNReal _ (by linarith)
  have h_varpi_ne_zero : (0 : ℝ) < base_height_threshold h := by rw [hϖ]; linarith
  have hR : Θ ^ galois_orbit_finiteness_2 * (1 + Real.log (zmod_equidistribution_main.sieve_decay_power sc 5)⁻¹) ≤ (R : ℝ) / (base_height_threshold h : ℝ) := by
    calc Θ ^ galois_orbit_finiteness_2 * (1 + Real.log (zmod_equidistribution_main.sieve_decay_power sc 5)⁻¹) ≤ Θ ^ galois_orbit_finiteness_2 * Θ ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [hS.hundred_le_Theta]) (pow_nonneg h_cast_nonneg_4.le _)
      _ = Θ ^ (galois_orbit_finiteness_2 + 2) := by ring
      _ ≤ Θ ^ C := pow_le_pow_right₀ (by linarith [hS.hundred_le_Theta]) (by omega)
      _ ≤ (R : ℝ) / (base_height_threshold h : ℝ) := by
          rw [le_div_iff₀ h_varpi_ne_zero]
          linarith [hS.h_five_n_le_r]
  exact hCf w 𝓔 Θ _ hS.hundred_le_Theta hS.kappa_le_theta_2 hS.m_le_theta h_approx_cond_14.2.2 h_log_bound_74 (zmod_equidistribution_main.sieve_decay_power sc 5) h_o_nonneg h_eq_image _ hR v boolean_component_weight

end spectral_character_approximation.Base.main_existence_and_moment_bounds
