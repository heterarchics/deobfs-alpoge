module

public import Proofs.sieve_predicate_ops
public import Proofs.predicate_height_bounds
public import Proofs.valuation_ordering_property
public import Proofs.independence_measure_action
public import Proofs.pigeonhole_mod_lift
public import Proofs.zmod_equidistribution_projection
public import Proofs.l2_tower_comparison_bound
public import Proofs.shifted_matrix_sieve_bounds
public import Proofs.sieve_comparison_estimate
public import Proofs.main_estimate_bound_2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

variable {σ : Type}

def lift_right_injection {Q : σ → ℕ} {P : σ ⊕ σ → ℕ} (B : ∀ i, ZMod (Q i)) (X : ∀ s, ZMod (P s)) : ∀ i, ZMod (Q i) :=
  fun i => B i + ((X (Sum.inr i)).val : ZMod (Q i))

def lift_sum_injection {P : σ ⊕ σ → ℕ} {Q : σ → ℕ} (a : ∀ s, ZMod (P s)) (d : ∀ i, ZMod (Q i)) : ∀ s, ZMod (P s)
  | Sum.inl i => a (Sum.inl i)
  | Sum.inr i => a (Sum.inr i) + ((d i).val : ZMod _)

theorem main_combination_theorem_main_sieve_estimate : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {K P' P : σ → grid_function_type} {q qx q₁ q₁' q₃ Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (qx α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)] [∀ α, NeZero (q₃ α)] [∀ α, NeZero (Q α)]
    {R D o ε δ δ₁ S Λ e₀ diophantine_approximation_data_diophantine_homogeneous_fraction S₁ radius_val s : ℝ} (θ : ℝ≥0) (u : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))),
    zmod_equidistribution_main.sieve_condition sc → sc.e ≤ (sc.T ^ c)⁻¹ → zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (K α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → (∀ α, (P' α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → (sc.T)⁻¹ ≤ θ → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    2 * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    lo + 30 * Real.log sc.T ≤ U → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) → (∀ α, zc ≤ Real.log (q₃ α)) →
    (∀ α, (qx α : ℝ) * sc.T ^ 10 ≤ q α) → (∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α) →
    (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ qx α) → (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) →
    (∀ α, (q₃ α : ℝ) * sc.T ^ c ≤ q₁' α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ J : ∀ α, w.field_sieve_data sc (q α) (approx_bound_fn h η K α),
      corner_distance_structure u (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ε * Real.sqrt (Fintype.card σ))) →
    (∀ α, lo ≤ Real.log (q α)) →
    shift_invariance_bounds u R D o → zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η K) u lo U δ →
    (∀ ζ : ∀ α, structure_with_cell_distance_bound w sc (q₁ α) (approx_bound_fn h η P' α), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
      Le zmod_shift_add u (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) (δ₁ * Real.sqrt (Fintype.card σ))) →
    valuation_ordering_property u S Λ e₀ → (∑ α, Real.log (q α) ≤ S) → (∑ α, Real.log (qx α) ≤ S) →
    parameter_constraints_predicate_height_bounds diophantine_approximation_data_diophantine_homogeneous_fraction S₁ radius_val → 1 ≤ s → s ≤ S₁ → Real.log ((∏ α, (q α : ℝ)) * ∏ α, (qx α : ℝ)) ≤ s ^ 2 →
    R ≤ S₁ → R + 200 * (θ + 2) * s * (1 + Real.log (s / radius_val)) + 20 ≤ S₁ → D ≤ diophantine_approximation_data_diophantine_homogeneous_fraction / 10 ^ 9 →
    ∃ st : approximation_data_admissible_function_sieve w sc h η (Sum.elim (cap_threshold θ K) P) (Sum.elim q qx) (D + 20 * S₁ ^ 6 * Real.log diophantine_approximation_data_diophantine_homogeneous_fraction)
        (R + 200 * (θ + 2) * s * (1 + Real.log (s / radius_val)) + 20) (o + (20 + 4 * θ) * radius_val) (ε + zmod_equidistribution_main.sieve_decay_level3 sc),
      st.y = zmod_equidistribution_main.lift_to_sum_zmod θ qx u ∧
      (∀ (measurability_and_transfer : σ → ℕ) [∀ i, NeZero (measurability_and_transfer i)], (∀ i, (qx i : ℝ) * sc.T ^ 10 ≤ measurability_and_transfer i) →
        (∀ i, lo ≤ Real.log (measurability_and_transfer i) ∧ Real.log (measurability_and_transfer i) ≤ U - 10 * Real.log sc.T) → ∀ J : ∀ i, w.field_sieve_data sc (measurability_and_transfer i) (approx_bound_fn h η P i),
          Le lift_right_injection (approximation_data_field_sieve_construction.iInf_mem_x fun i => (J i).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) st.y
            ((δ + zmod_equidistribution_main.sieve_decay_power sc 4) * Real.sqrt (Fintype.card (σ ⊕ σ)))) ∧
      (∀ cell_distance_bound : ∀ i, structure_with_cell_distance_bound w sc (q₃ i) (approx_bound_fn h η P i), (∀ i, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (cell_distance_bound i)) →
        Le lift_sum_injection st.y (approximation_data_field_sieve_construction.iInf_mem_x fun i => (cell_distance_bound i).toapproximation_data_field_sieve_construction)
          (2 * (δ₁ * Real.sqrt (Fintype.card σ) + e₀ + Λ * sqrt_three_tau_power_plus_tau_h ((sc.T ^ 9)⁻¹) S +
              zmod_equidistribution_main.sieve_decay_power sc 3 * (1 + 2 * Real.sqrt (Fintype.card σ))) +
            2 * zmod_equidistribution_main.sieve_decay_power sc 2 * Real.sqrt (Fintype.card σ) + e₀ +
            (Λ + 20) * sqrt_three_tau_power_plus_tau_h (Fintype.card σ * (sc.T ^ 4)⁻¹) S)) := by
  obtain ⟨c₁, h₁⟩ := sieve_convolution_identities.main_existence_theorem_main_sieve_comparison_estimate
  obtain ⟨c₂, h₂⟩ := sieve_convolution_identities.main_sieve_comparison_main_sieve_comparison_estimate
  obtain ⟨c₃, h₃⟩ := sieve_convolution_identities.large_main_estimate
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ K P' P q qx q₁ q₁' q₃ Q _ _ _ _ _ _ R D o ε δ δ₁ S Λ e₀ diophantine_approximation_data_diophantine_homogeneous_fraction S₁ radius_val s θ u
    h_gcd_dvd weight_max_bound h_weight_bound_14 max_bound h_arg_3 h_bound_arg hypothesis_arg_3 h_aux_bound_2 obtain_result_10 h_ackermann_bound a_pow_le_a_pow h_pow_le_pow_3 h_iterate_bound rpow_nonneg_4 h_st_2 h_log_bound_34 log_bound_33 h_log_inequality h_log_bound_109 h_threshold_result h_rpow_nonneg h_st_pair valuation_eq h_power_le h_zeta_root_cond choice_2_aI1_n1_le_k0_2T h_st_5 h_card_bound_15 st_pair h_st_4 h_state_2 A31_leq_bound a32 h_state_3 main_result_exists h_st h_state_4 choice_a_n1_bound h_st_3
  obtain ⟨st, hst⟩ := h₁ (max c₁ (max c₂ c₃)) (le_max_left _ _) θ u h_gcd_dvd weight_max_bound h_weight_bound_14 max_bound h_arg_3 h_bound_arg hypothesis_arg_3 h_aux_bound_2 obtain_result_10 h_ackermann_bound a_pow_le_a_pow h_pow_le_pow_3 h_iterate_bound rpow_nonneg_4 h_st_2 h_log_bound_34 log_bound_33 h_log_inequality h_log_bound_109 h_threshold_result h_rpow_nonneg h_st_pair valuation_eq h_power_le h_zeta_root_cond choice_2_aI1_n1_le_k0_2T h_st_5 h_card_bound_15 st_pair h_st_4 h_state_2 A31_leq_bound a32 h_state_3 main_result_exists h_st h_state_4 choice_a_n1_bound h_st_3
  refine ⟨st, hst, ?_, ?_⟩
  · rw [hst]
    exact h₂ (max c₁ (max c₂ c₃)) ((le_max_left _ _).trans (le_max_right _ _)) θ u h_gcd_dvd weight_max_bound h_weight_bound_14 max_bound h_arg_3 h_bound_arg hypothesis_arg_3 h_aux_bound_2 obtain_result_10 h_ackermann_bound a_pow_le_a_pow h_pow_le_pow_3 h_iterate_bound rpow_nonneg_4 h_st_2 h_log_bound_34 log_bound_33 h_log_inequality h_log_bound_109 h_threshold_result h_rpow_nonneg h_st_pair valuation_eq h_power_le h_zeta_root_cond h_st_5 h_card_bound_15 st_pair h_st_4 h_state_2 A31_leq_bound a32 h_state_3 main_result_exists h_st h_state_4 h_st_3
  · rw [hst]
    exact h₃ (max c₁ (max c₂ c₃)) ((le_max_right _ _).trans (le_max_right _ _)) θ u h_gcd_dvd weight_max_bound h_weight_bound_14 max_bound h_arg_3 h_bound_arg hypothesis_arg_3 h_aux_bound_2 obtain_result_10 h_ackermann_bound a_pow_le_a_pow h_pow_le_pow_3 h_iterate_bound rpow_nonneg_4 h_st_2 h_log_bound_34 log_bound_33 h_log_inequality h_log_bound_109 h_threshold_result h_rpow_nonneg h_st_pair valuation_eq h_power_le h_zeta_root_cond h_st_5 h_card_bound_15 st_pair h_st_4 h_state_2 A31_leq_bound a32 h_state_3 main_result_exists h_st h_state_4 h_st_3

end spectral_character_approximation.main_sieve_estimate
