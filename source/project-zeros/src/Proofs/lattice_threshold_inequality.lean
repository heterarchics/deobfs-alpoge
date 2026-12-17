module
public import Proofs.lattice_encoding_bounds
public import Proofs.step_matrix_transform
public import Proofs.power_bound_existence
public import Proofs.weighted_indicator_approximation
public import Proofs.base_existence_bound
public import Proofs.sieve_construction_estimates
public import Proofs.free_lattice_independence
public import Proofs.sieve_relation_monotone
public import Proofs.theta_log_denominator_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.Filter spectral_character_approximation.pairing_pattern_structure

theorem base_threshold_inequality (A : ℝ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (sc : sieve_parameter_context) (Θ M : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T →
    1 ≤ M → zmod_equidistribution_main.sieve_decay_power sc 6 + 2 * (Θ ^ (-(A + 1)) * Real.sqrt M) ≤ Θ ^ (-A) * Real.sqrt M := by
  refine ⟨⌈729 * (|A| + 1)⌉₊, fun c hc sc Θ M hΘ hT hM => ?_⟩
  have h_cast_nonneg_4 : 0 < Θ := by linarith
  have h_defect_lower_bound : 1 ≤ Θ := by linarith
  have hsq : 1 ≤ Real.sqrt M := Real.one_le_sqrt.mpr hM
  have hermitian_matrix_eq : 729 * (A + 1) ≤ (c : ℝ) :=
    le_trans (by linarith [le_abs_self A] : 729 * (A + 1) ≤ 729 * (|A| + 1)) (le_trans (Nat.le_ceil _) (by exact_mod_cast hc))
  have hu : 0 < Θ ^ (-A) := Real.rpow_pos_of_pos h_cast_nonneg_4 _
  have hsplit : Θ ^ (-(A + 1)) = Θ ^ (-A) / Θ := by
    rw [neg_add, Real.rpow_add h_cast_nonneg_4, Real.rpow_neg_one, div_eq_mul_inv]
  have h_sum_bound_3 : zmod_equidistribution_main.sieve_decay_power sc 6 ≤ Θ ^ (-(A + 1)) := by
    unfold zmod_equidistribution_main.sieve_decay_power
    have h_t_pos_2 : 0 < Θ ^ c := pow_pos h_cast_nonneg_4 c
    have pow_theta_le_t : ((1 / 3 : ℝ) ^ 6) = 1 / 729 := by norm_num
    calc sc.T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ (Θ ^ c) ^ (-((1 / 3 : ℝ) ^ 6)) :=
          Real.rpow_le_rpow_of_nonpos h_t_pos_2 hT (by norm_num)
      _ = Θ ^ ((c : ℝ) * (-((1 / 3 : ℝ) ^ 6))) := by rw [← Real.rpow_natCast, ← Real.rpow_mul h_cast_nonneg_4.le]
      _ ≤ Θ ^ (-(A + 1)) := Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound (by rw [pow_theta_le_t]; linarith)
  rw [hsplit] at h_sum_bound_3 ⊢
  have boolean_component_weight : Θ ^ (-A) / Θ ≤ Θ ^ (-A) / 100 := div_le_div_of_nonneg_left hu.le (by norm_num) hΘ
  have h1 : Θ ^ (-A) / Θ * Real.sqrt M ≤ Θ ^ (-A) / 100 * Real.sqrt M :=
    mul_le_mul_of_nonneg_right boolean_component_weight (by linarith)
  have h2 : Θ ^ (-A) / 100 ≤ Θ ^ (-A) / 100 * Real.sqrt M := le_mul_of_one_le_right (by positivity) hsq
  have h3 : 0 ≤ Θ ^ (-A) * Real.sqrt M := mul_nonneg hu.le (by linarith)
  have h4 : Θ ^ (-A) / 100 * Real.sqrt M = Θ ^ (-A) * Real.sqrt M / 100 := by ring
  linarith

theorem restrict_parameters_to_smaller_exponent (hH : additive_combinatorics_sieve.uniform_nonempty_property) (hT : main_complexity_bound_statement) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∀ algebraic_height_bounds_3 cs : ℕ, ∀ A : ℝ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context)
    (h η ε Θ : ℝ) (m κ kl uniform_zero_bound N R : ℕ) [NeZero N], ∀ hS : lattice_parameter_constraints ce C c B x sc h η ε Θ m κ kl uniform_zero_bound N R,
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), bounded_injective_encoding algebraic_height_bounds_3 𝓔 N →
      ∀ e : ℕ, (N : ℝ) * (algebraic_height_bounds_3 : ℝ) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 * (h * sc.T) ^ c ≤ 2 ^ e → 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
        e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      ∀ J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (2 ^ e) ((masked_matrix_lattice_encoding_matrix_bounds η m α.2).iterative_join h η),
        Le (shift_encoding_mod_q 𝓔 N (2 ^ e)) (approximation_data_field_sieve_construction.smul (m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (filter_refinement (w := w) 𝓔 N (base_height_threshold h) R)
          (Θ ^ (-A) * Real.sqrt (Fintype.card (is_norm_on_R2 κ m))) := by
  obtain ⟨param_zero, pade_approx_main⟩ := weighted_indicator_approximation.base_existence_bound hH
  obtain ⟨term_coxbla, hL2⟩ := weighted_indicator_approximation.main_approximation_bound_weighted_indicator_approximation hH hT
  refine ⟨max param_zero term_coxbla, fun ce hce algebraic_height_bounds_3 cs A => ?_⟩
  obtain ⟨C₁, hC₁⟩ := pade_approx_main ce (le_trans (le_max_left _ _) hce) algebraic_height_bounds_3
  obtain ⟨C₂, hC₂⟩ := hL2 ce (le_trans (le_max_right _ _) hce) (A + 1)
  obtain ⟨c₁, hc₁⟩ := hC₁ (max C₁ C₂) (le_max_left _ _)
  obtain ⟨c₂, hc₂⟩ := hC₂ (max C₁ C₂) (le_max_right _ _)
  obtain ⟨c₃, hc₃⟩ := theta_log_denominator_bounds.existence_bounded_denominator_theta_log_denominator_bounds hH ce (max C₁ C₂)
  obtain ⟨c₄, hc₄⟩ := base_threshold_inequality A
  refine ⟨max C₁ C₂, max (max c₁ c₂) (max (max c₃ c₄) 4), ?_⟩
  intro B x w sc h η ε Θ m κ kl uniform_zero_bound N R _ hS 𝓔 hE e house_pow_le_pow_house hlo bound_monotone_exponent J
  have hx : 0 ≤ x := (Nat.ceil_pos.mp
    (lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : 0 < 2) hS.h_dim_ge_two) hS.transcendental_adjoin_dedekind_finite.n_le_two_en)).le
  have tag_minus_scaled_lt_c : c₁ ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) := le_trans (le_max_left _ _) (le_max_left _ _)
  have h_c_bound_4 : c₂ ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) := le_trans (le_max_right _ _) (le_max_left _ _)
  have h_c3_le_max : c₃ ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_c4_ne_zero : c₄ ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_c_sq_bound : 4 ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) := le_trans (le_max_right _ _) (le_max_right _ _)
  have hη := hS.hη
  have log_bound_15 : 0 ≤ Real.log Θ := Real.log_nonneg (by linarith [hS.hundred_le_Theta])
  have hi₀ : ((⌈((max C₁ C₂ : ℕ) : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η ≤ ((max C₁ C₂ : ℕ) : ℝ) * Real.log Θ + 1 := by
    have h1 := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (Nat.cast_nonneg (max C₁ C₂)) log_bound_15) hη.le)
    have h2 := mul_lt_mul_of_pos_right h1 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at h2
    linarith [hS.eta_bound]
  obtain ⟨gram_det_result, q, hq, hq₁, hq₂, ⟨J₀⟩⟩ := hc₃ _ h_c3_le_max B x w sc h η ε Θ m κ kl uniform_zero_bound N R hS _ hi₀ e bound_monotone_exponent
  have analytic_approx : 1 ≤ sc.T := le_trans (one_le_pow₀ (by linarith [hS.hundred_le_Theta])) hS.theta_c_le_t
  have norm_le_one_2 : 1 ≤ h := le_trans (one_le_pow₀ analytic_approx) hS.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have h2_applied : (N : ℝ) * (algebraic_height_bounds_3 : ℝ) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 * sc.T ^ 4 ≤ 2 ^ e := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) house_pow_le_pow_house
    calc sc.T ^ 4 ≤ sc.T ^ (max (max c₁ c₂) (max (max c₃ c₄) 4)) := pow_le_pow_right₀ analytic_approx h_c_sq_bound
      _ ≤ (h * sc.T) ^ (max (max c₁ c₂) (max (max c₃ c₄) 4)) :=
          pow_le_pow_left₀ (by linarith) (by nlinarith) _
  have pade_approximation_main := hc₁ B x w sc h η ε Θ m κ kl uniform_zero_bound N R (hS.mono hx le_rfl tag_minus_scaled_lt_c) e q hlo bound_monotone_exponent hq₁ hq₂
    (fun _ => normalization_structure.weighted_indicator_sum_sieve_approximation_2 (make_decay_params h η hS.hh hS.hη hS.eta_bound _ uniform_zero_bound)
      fun i => if i ∈ weighted_indicator_approximation.filtered_index_finset η ⌈((max C₁ C₂ : ℕ) : ℝ) * Real.log Θ / η⌉₊ uniform_zero_bound then m else 0)
    (fun _ => gram_det_result) (fun _ => J₀) 𝓔 hE h2_applied
  have L2 := hc₂ B x w sc h η ε Θ m κ kl uniform_zero_bound N R (hS.mono hx le_rfl h_c_bound_4) _ le_rfl hi₀ e q hlo bound_monotone_exponent hq₁ hq₂
    (fun _ => J₀) J
  have hκ : 0 < κ := by
    rw [hS.kappa_threshold]
    exact Nat.ceil_pos.mpr (by have := hS.ε_pos; positivity)
  have hcard : (1 : ℝ) ≤ Fintype.card (is_norm_on_R2 κ m) := by
    have : 0 < Fintype.card (is_norm_on_R2 κ m) := Fintype.card_pos_iff.mpr ⟨(⟨0, hκ⟩, 0)⟩
    exact_mod_cast this
  exact le_monotone_in_delta (le_approximate_triangle (le_truncation pade_approximation_main (5 * m)) L2) (hc₄ _ h_c4_ne_zero sc Θ _ hS.hundred_le_Theta hS.theta_c_le_t hcard)

end spectral_character_approximation.Base
