module
public import Proofs.lattice_encoding_bounds
public import Proofs.filtered_coefficients
public import Proofs.sieve_weighted_indicator
public import Proofs.carry_truncation_partition
public import Proofs.sieve_equidistribution_estimate
public import Proofs.bijective_action_lattice_bound
public import Proofs.filter_construction_orthogonality
public import Proofs.monotone_approximability_radius
public import Proofs.sieve_constant_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.main_existence_and_moment_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.Filter spectral_character_approximation.pairing_pattern_structure spectral_character_approximation.sieve_construction_estimates spectral_character_approximation.cone_evaluation_bounds

theorem main_complexity_bound_main_existence_and_moment_bounds (hH : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∀ algebraic_height_bounds_3 : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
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
      approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (sieve_equidistribution.indicator_map (fun _ : is_norm_on_R2 κ m => 2 ^ e) v 0 (sieve_equidistribution.scaled_zmod_module (Q := fun _ : is_norm_on_R2 κ m => q) 0 fun α => J₀ α.1)))
        (((κ * ⌈(base_height_threshold h : ℝ) * sc.G ^ 2⌉₊ : ℕ) : ℝ) / (base_height_threshold h : ℝ)) (zmod_equidistribution_main.sieve_decay_power sc 5) := by
  refine ⟨0, fun ce _ algebraic_height_bounds_3 => ⟨0, fun C _ => ⟨3000, fun c hc => ?_⟩⟩⟩
  intro B x w sc h η ε Θ m κ kl uniform_zero_bound N R _ hS e q _ he1 e2_intertwining hq hlq a ha J₀ 𝓔 h_approx_cond_14 hN v boolean_component_weight
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith [hS.hundred_le_Theta]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith [sc.sc_T_lower_bound]
  have h_scaled_bound_le_threshold : Θ ^ (3 : ℕ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have theta_pow_bound_3 : Θ ^ (3000 : ℕ) ≤ sc.T := (pow_le_pow_right₀ h_defect_lower_bound hc).trans hS.theta_c_le_t
    have hr := Real.rpow_le_rpow (by positivity) theta_pow_bound_3 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have he : (Θ ^ (3000 : ℕ)) ^ (1 / 1000 : ℝ) = Θ ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
      norm_num
    rw [he] at hr
    exact hr
  have hm : (m : ℝ) ≤ Θ := hS.m_le_theta
  have hκ : (κ : ℝ) ≤ Θ := hS.kappa_le_theta_2
  have h_mul_self_sqrt : ∀ u : ℤ, v = some u → |u| ≤ 2 := by
    intro u hu
    rcases boolean_component_weight with boolean_component_weight | boolean_component_weight | boolean_component_weight <;> rw [boolean_component_weight] at hu <;> simp at hu <;> subst hu <;> norm_num
  have h_aeval_eq_submodule : ((mk_renaming_perm v : ℝ≥0) : ℝ) ≤ 4 := by
    cases v with
    | none => simp [mk_renaming_perm]
    | some _ => simp [mk_renaming_perm]; norm_num
  have hρ : ((mk_renaming_perm v : ℝ≥0) : ℝ) + m + ((0 : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : (4 : ℝ) + Θ ≤ Θ ^ (3 : ℕ) := by
      have h1 : 2 * Θ ≤ Θ * Θ := by nlinarith [hS.hundred_le_Theta]
      have h2 : Θ * Θ ≤ Θ ^ (3 : ℕ) := by
        rw [pow_succ, pow_two]
        nlinarith [hS.hundred_le_Theta]
      linarith [hS.hundred_le_Theta]
    simp only [NNReal.coe_zero, add_zero]
    linarith
  have h_r_bound_le_qy : (1 : ℝ) ≤ sc.Y := by linarith [sc.Y_lower_bound_seven]
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := hS.hh
  have h_mem_t : 1 ≤ h * sc.T := by
    have h1 : 1 ≤ sc.T ^ c := one_le_pow₀ (by linarith [sc.sc_T_lower_bound])
    have h2 : sc.T ^ c ≤ h := hS.transcendental_adjoin_dedekind_finite.t_pow_le_h
    nlinarith [sc.sc_T_lower_bound]
  have h_log_height_2 : 10 * h ≤ sc.Y := by
    have h1 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ h_mem_t (by omega)
    have h2 : (h * sc.T) ^ c ≤ sc.lo := hS.transcendental_adjoin_dedekind_finite.lower_endpoint_bound
    have h3 : sc.lo ≤ sc.Y := sc.lo_bounded_by_Y
    nlinarith [sc.sc_T_lower_bound]
  have h_pow_le_pow_three : sc.Y ^ (3 * sc.n) ≤ (2 : ℝ) ^ e := by
    have hl : Real.log (sc.Y ^ (3 * sc.n)) ≤ Real.log ((2 : ℝ) ^ e) := by
      rw [Real.log_pow, Real.log_pow]
      push_cast
      linarith
    exact (Real.log_le_log_iff (by positivity) (by positivity)).1 hl
  have hn1 : 1 ≤ sc.n := sc.n_at_least_one
  have house_pow_le_pow_house : sc.Y ^ sc.n * (10 * h) ≤ (2 : ℝ) ^ e := by
    have le_self_pow_3 : sc.Y ≤ sc.Y ^ (2 * sc.n) := le_self_pow₀ h_r_bound_le_qy (by omega)
    calc sc.Y ^ sc.n * (10 * h) ≤ sc.Y ^ sc.n * sc.Y ^ (2 * sc.n) := by
          gcongr
          exact h_log_height_2.trans le_self_pow_3
      _ = sc.Y ^ (3 * sc.n) := by rw [← pow_add]; ring_nf
      _ ≤ (2 : ℝ) ^ e := h_pow_le_pow_three
  have hτ : sc.T * h⁻¹ ≤ sc.τ := hS.transcendental_adjoin_dedekind_finite.h_bound_le_tau
  have hQ' : ∀ α : is_norm_on_R2 κ m, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (((fun _ : is_norm_on_R2 κ m => 2 ^ e) α : ℕ) : ℝ) := by
    intro α
    push_cast
    calc 10 * sc.Y ^ sc.n * sc.T = (sc.T * h⁻¹) * (sc.Y ^ sc.n * (10 * h)) := by
          field_simp
      _ ≤ sc.τ * (2 : ℝ) ^ e := mul_le_mul hτ house_pow_le_pow_house (by positivity) sc.tau_positive_2.le
  have nonvanishing_log_representation : ∀ α : is_norm_on_R2 κ m, Real.log (((fun _ : is_norm_on_R2 κ m => q) α : ℕ) : ℝ) +
      Real.log (((fun _ : is_norm_on_R2 κ m => 2 ^ e) α : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro α
    push_cast
    rw [Real.log_pow]
    have := Real.rpow_nonneg valuation_subring_integral.le (1 / 1000 : ℝ)
    linarith
  have hnm : (Fintype.card (Fin κ × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    have : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ ^ (3 : ℕ) := by
      have h_nonneg_expression : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
      have h1 : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ * (Θ + 1) :=
        mul_le_mul hκ (by linarith) (by positivity) (by linarith)
      have h2 : Θ * (Θ + 1) ≤ Θ ^ (3 : ℕ) := by
        rw [pow_succ, pow_two]
        nlinarith [hS.hundred_le_Theta]
      linarith
    linarith
  have hE := sieve_equidistribution.secondary_sieve_bound (w := w) (Φ := Fin κ) (r := m) (Q := fun _ => q)
    (Q' := fun _ => 2 ^ e) hS.main_hypothesis_implies_conclusion_main_hypothesis_bundle v h_mul_self_sqrt 0 (mk_renaming_perm v) hρ (g := fun α => a α.1) (fun α => J₀ α.1) hQ' nonvanishing_log_representation hnm
  refine spectral_character_approximation.main_sieve_estimate.monotone_approximability_radius.bounded_coeff_monotone_increasing hE ?_
  have hϖ : (0 : ℝ) < (base_height_threshold h : ℝ) := by
    simp only [base_height_threshold, Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 2 / 5 * h)]
    positivity
  have h_kappa_ge_one : (1 : ℝ) ≤ κ := by
    have : 1 ≤ κ := by
      rw [hS.kappa_threshold]
      exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by have := hS.ε_pos; positivity)).ne'
    exact_mod_cast this
  rw [le_div_iff₀ hϖ]
  push_cast
  have hc1 : (base_height_threshold h : ℝ) * sc.G ^ 2 ≤ (⌈(base_height_threshold h : ℝ) * sc.G ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have hc0 : (0 : ℝ) ≤ (⌈(base_height_threshold h : ℝ) * sc.G ^ 2⌉₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

end spectral_character_approximation.Base.main_existence_and_moment_bounds
