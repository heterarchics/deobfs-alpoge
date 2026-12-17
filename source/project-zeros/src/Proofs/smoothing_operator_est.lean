module

public import Proofs.lattice_encoding_bounds
public import Proofs.step_matrix_transform
public import Proofs.coefficient_lattice_bounds
public import Proofs.predicate_height_bounds
public import Proofs.valuation_ordering_property
public import Proofs.predicate_log_transfer
public import Proofs.sieve_truncation_bounds
public import Proofs.lwe_rounding_error_bound
public import Proofs.zmod_equidistribution_projection
public import Proofs.sieve_gauss_sum_distance
public import Proofs.parametrized_main_bound
public import Proofs.large_sieve_chebotarev
public import Proofs.matrix_decay_bounds
public import Proofs.multi_param_decoupling

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main spectral_character_approximation.sieve_construction_estimates spectral_character_approximation.Filter

def scaled_smoothing_operator {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    (W : ℕ) [NeZero W] (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) : approximation_data_field_sieve_construction w (∀ α, ZMod (q α)) :=
  approximation_data_field_sieve_construction.smul 5 (push_product_fst_snd (1 / 5) (fun _ => W) y)

theorem meet_ladder (hH : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ C c : ℕ,
    ∀ (B x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η ε Θ : ℝ) (m κ kl uniform_zero_bound N R : ℕ) [NeZero N],
    lattice_parameter_constraints ce C c B x sc h η ε Θ m κ kl uniform_zero_bound N R →
    ∀ (W : ℕ) [NeZero W], (W : ℝ) * sc.T ^ 10 ≤ N → (16 / ε) ^ m * sc.T ^ c ≤ W →
    ∀ (y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : is_norm_on_R2 κ m => N)) (R' D o U δ e₁ S Λ e : ℝ),
      1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → S ≤ sc.T ^ (1 / 1000 : ℝ) →
      sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      shift_invariance_bounds y R' D o → valuation_ordering_property y S Λ e →
      lwe_rounding_error_bound sc (fun α : is_norm_on_R2 κ m => (scaled_masked_matrix η m α.2).iterative_join h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc W ((mixed_block_matrix kl uniform_zero_bound m α.2).iterative_join h η), (∀ α, approximation_structure_zmod_equidistribution_main (ζ α)) →
        Le zmod_shift_add y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) e₁) →
      shift_invariance_bounds (scaled_smoothing_operator W y) (5 * R' + Θ ^ C) (5 * D + sc.T ^ c) (5 * o + sc.T ^ (-(49 / 50 : ℝ))) ∧
      valuation_ordering_property (scaled_smoothing_operator W y) (sc.T ^ (1 / 1000 : ℝ)) (5 * Λ + 100) (5 * e) ∧
      lwe_rounding_error_bound sc (fun α : is_norm_on_R2 κ m => (masked_matrix_lattice_encoding_matrix_bounds η m α.2).iterative_join h η) (scaled_smoothing_operator W y) (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T)
        (5 * δ + sieve_decay_power sc 9) ∧
      ∀ ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc W ((op_a m η (-(kl : ℤ)) α.2).iterative_join h η), (∀ α, approximation_structure_zmod_equidistribution_main (ζ α)) →
        Le zmod_shift_add (scaled_smoothing_operator W y) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) (5 * e₁ + 5 * e + sieve_decay_power sc 9) := by
  obtain ⟨a1, ceiling_quotient_formula⟩ := large_sieve_decoupling.main_theorem_parametrized hH
  obtain ⟨a2, degree_formula_local_embedding_approximation⟩ := large_sieve_decoupling.type_1_large_sieve_main hH
  obtain ⟨a3, unit_shift_lemma⟩ := large_sieve_decoupling.main_inductive_step_large_sieve_decoupling hH
  obtain ⟨a_le_t_minus_invR_times_J_with_Q, pair_four_eq_neg_2⟩ := large_sieve_decoupling.convolution_leq_scaled hH
  refine ⟨max (max a1 a2) (max a3 a_le_t_minus_invR_times_J_with_Q), fun ce hce => ?_⟩
  obtain ⟨C1, c1, t1⟩ := ceiling_quotient_formula ce (le_trans ((le_max_left _ _).trans (le_max_left _ _)) hce)
  obtain ⟨galois_ring_of_integers, c2, t2⟩ := degree_formula_local_embedding_approximation ce (le_trans ((le_max_right _ _).trans (le_max_left _ _)) hce)
  obtain ⟨ring_hom_commutes, matrix_divisibility_implies_subspace_preservation, bound_on_bind_one_pow_lie_lattice_entry_bounds⟩ := unit_shift_lemma ce (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hce)
  obtain ⟨nonarchimedean_absval_properties, four_element_fin_vector, symplectic_action_implies_matrix_en⟩ := pair_four_eq_neg_2 ce (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hce)
  refine ⟨max (max C1 galois_ring_of_integers) (max ring_hom_commutes nonarchimedean_absval_properties), max (max c1 c2) (max matrix_divisibility_implies_subspace_preservation four_element_fin_vector), ?_⟩
  intro B x w sc h η ε Θ m κ kl uniform_zero_bound N R _ H W _ h_size_component_2 hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃
    h_intro_var_28 hMod h_threshold_bound_9 h_measure_bound_4
  exact ⟨t1 _ _ ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_left _ _)) B x w sc h η ε Θ m κ kl uniform_zero_bound N R H W h_size_component_2 hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h_intro_var_28 hMod h_threshold_bound_9 h_measure_bound_4,
    t2 _ _ ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _)) B x w sc h η ε Θ m κ kl uniform_zero_bound N R H W h_size_component_2 hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h_intro_var_28 hMod h_threshold_bound_9 h_measure_bound_4,
    bound_on_bind_one_pow_lie_lattice_entry_bounds _ _ ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_right _ _)) B x w sc h η ε Θ m κ kl uniform_zero_bound N R H W h_size_component_2 hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h_intro_var_28 hMod h_threshold_bound_9 h_measure_bound_4,
    symplectic_action_implies_matrix_en _ _ ((le_max_right _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) B x w sc h η ε Θ m κ kl uniform_zero_bound N R H W h_size_component_2 hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h_intro_var_28 hMod h_threshold_bound_9 h_measure_bound_4⟩

end spectral_character_approximation.Base
