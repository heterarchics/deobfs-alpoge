module
public import Proofs.sieve_approximation_existence
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.asymptotic_sieve_estimate

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

def main_complexity_bound_statement : Prop :=
  ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ C₀ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c₀ sc g →
    integral_section_main c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ → zmod_equidistribution_main.sieve_condition sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → sc.n * Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ), kl ≤ i₀ → i₀ + uniform_zero_bound ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → uniform_zero_bound = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∃ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), 𝓔.Nonempty ∧ Function.Injective (lifted_eval 𝓔 N) ∧
      (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
        matrix_word_data.corner_distance_structure (filter_construction_sieve_constructions_2 (w := w) 𝓔 N ϖ R) (matrix_word_data.perturbed_element_construction (5 * m : ℝ≥0) id (filter_refinement 𝓔 N ϖ R)) (zmod_equidistribution_main.sieve_decay_power sc 6) ∧
        matrix_word_data.valuation_ordering_property (filter_refinement (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (zmod_equidistribution_main.sieve_decay_power sc 7) ∧
        (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
          ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
          ∀ ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc N₁ (weighted_sum_indicator_sieve_approximation_main_theorems g i₀ kl uniform_zero_bound α), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
            Le (shift_modular (𝓔 := 𝓔) (N₁ := N₁)) (filter_refinement (w := w) 𝓔 N ϖ R)
              (approximation_data_field_sieve_construction.smul (5 * m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction))
              (C * m ^ 3 * √(ε * κ) + zmod_equidistribution_main.sieve_decay_power sc 7)) ∧
        ∀ (G : Type) [Fintype G] [DecidableEq G] [Nonempty G] (q : index_type_sieve_approximation_main_theorems G κ m → ℕ) [∀ α, NeZero (q α)]
          (x : option_int_type → approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) (ρ : option_int_type → ℕ) (δ' S Λ e : ℝ), (Fintype.card G : ℝ) ≤ sc.T →
          S ≤ sc.T ^ (1 / 1000 : ℝ) → Λ ≤ sc.T ^ (1 / 100 : ℝ) → (∀ v, (ρ v : ℝ) ≤ Θ) →
          (∀ α, (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ 4 ≤ q α) →
          (∀ v, matrix_word_data.valuation_ordering_property (x v) S Λ e) → ∀ (Rx : ℕ) (o : ℝ), (∀ v, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (x v)) (Rx / ϖ) o) →
          (∀ v, Le (lift_residue_map 𝓔 N) (x v)
            (approximation_data_field_sieve_construction.iInf_mem_x fun _ : G => matrix_word_data.perturbed_element_construction (ρ v : ℝ≥0) id (make_filter_object (w := w) m v (lifted_eval 𝓔 N))) (δ' * √(Fintype.card (index_type_sieve_approximation_main_theorems G κ m)))) →
          ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
            ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
          ∀ ζ : ∀ α : index_type_sieve_approximation_main_theorems G κ m, structure_with_cell_distance_bound w sc N₁ (weighted_sum_indicator_sieve_approximation_main_theorems g i₀ kl uniform_zero_bound (α.1.2, α.2)), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
            Le (zmod_shift_add (q := fun _ => N₁)) (scaled_combination_filter ϖ Rx x)
              (matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle (5 * m + triple_weighted_sum_sieve_approximation_main_theorems fun v => (ρ v : ℝ≥0))) (approximation_data_field_sieve_construction.smul (5 * m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)))
              (C₀ * (C * m ^ 3 * √ε + δ' + e + o + zmod_equidistribution_main.sieve_decay_power sc 7) * √(Fintype.card (index_type_sieve_approximation_main_theorems G κ m)))

private theorem log_Y_le_theta_from_n_log {n : ℕ} {Y Θ : ℝ} (hn : 1 ≤ n) (hΘ : 100 ≤ Θ) (h : n * Real.log Y ≤ Θ) :
    Real.log Y ≤ Θ := by
  rcases le_or_gt (Real.log Y) 0 with h0 | h0
  · linarith
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

theorem main_complexity_bound_proved (hF : main_existence_statement_sieve_constructions) (hH : additive_combinatorics_sieve.uniform_nonempty_property) : main_complexity_bound_statement := by
  obtain ⟨c₀, construction_bound⟩ := main_existence_from_hypotheses_sieve_approximation_main_theorems hF hH
  refine ⟨c₀, fun ce hce => ?_⟩
  obtain ⟨C, c, spectrum_map_comp, hc1, hc⟩ := construction_bound ce hce
  obtain ⟨C₀, hu⟩ := main_asymptotic_estimate_sieve_approximation_main_theorems c₀ ce
  refine ⟨C₀, C, c, ?_⟩
  intro w sc g hR zero_le_w_mul_d hG h_pow_le_17 he hT ε Θ m κ hε epsilon_minus_one_mem hη hκ hm hmn h_m_le_theta kappa_le_theta h_param_16 hY hΘ h_c_le_theta h_scaled_bound_le_threshold ϖ i₀ kl uniform_zero_bound exists_compatible_beta h_coeff_integrality hϖ val_lt_log
    kl_lower_bound N _ hN log_bound_26
  obtain ⟨𝓔, h_empty, hinj, log_height_upper_bound_height_bounds_and_monotonicity, cubic_diophantine_bound_for_helper_fn⟩ := hc w sc g hR zero_le_w_mul_d hG h_pow_le_17 he hT ε Θ m κ hε epsilon_minus_one_mem hη hκ hm hmn h_m_le_theta kappa_le_theta h_param_16 hY hΘ
    h_c_le_theta h_scaled_bound_le_threshold ϖ i₀ kl uniform_zero_bound exists_compatible_beta h_coeff_integrality hϖ val_lt_log kl_lower_bound N hN log_bound_26
  refine ⟨𝓔, h_empty, hinj, log_height_upper_bound_height_bounds_and_monotonicity, fun R hR1 valuation_compat => ?_⟩
  obtain ⟨hs, infimum_related_value, h_log_height⟩ := cubic_diophantine_bound_for_helper_fn R hR1 valuation_compat
  exact ⟨hs, infimum_related_value, h_log_height, hu C c spectrum_map_comp hc1 w sc g hR zero_le_w_mul_d hG h_pow_le_17 he hT ε Θ m κ hε epsilon_minus_one_mem hη hκ hm hmn h_m_le_theta kappa_le_theta h_param_16 (log_Y_le_theta_from_n_log (hm.trans hmn) hΘ hY) hΘ h_c_le_theta
    h_scaled_bound_le_threshold ϖ i₀ kl uniform_zero_bound exists_compatible_beta h_coeff_integrality hϖ val_lt_log kl_lower_bound N hN log_bound_26 𝓔 h_empty hinj log_height_upper_bound_height_bounds_and_monotonicity R hR1 valuation_compat hs infimum_related_value h_log_height⟩

end spectral_character_approximation.pairing_pattern_structure
