module

public import Proofs.combined_shifted_map_entropy
public import Proofs.galois_field_decomposition
public import Proofs.galois_avg_lower_bound
public import Proofs.approximation_error_bound_11

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.approximation_decomposition_bounds.valuation_difference_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.main_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_inequality_decay (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ infinite_place_coefficient_data k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → product_finite_type → vec_mod_q E.w.D q) (full_theorem_hypotheses_bundle : ι → product_finite_type → vec_mod_q E.w.D q'),
      E.parameter_constraints_diophantine_approximation_main_10 infinite_place_coefficient_data block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle →
    ∀ (r : ℕ) (Θ : ι → bounded_measurable_function L) (s : ℝ), (∀ b, bounded_measurable_function.is_pull_family E.g m (Θ b)) → (∀ b, E.closeness_condition m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.good_norm_condition m r q → E.good_norm_condition m r q' → (r : ℝ) ≤ E.Z ^ 3 → s ≤ E.A → E.g.β ≤ s →
    ∀ (a : bounded_measurable_function L) (k₁ : κ), E.parameter_size_constraints_complexity_degree_bounds m a q →
      inner_product_form (E.S.residual_map (E.ℛ.sieve_map_definition (Θ (block_diagonal_matrix_house_bound_infrastructure k₁)) q (X k₁))) (E.S.residual_map (span_of_finset_pairwise (Finset.univ.filter fun b => b ≠ block_diagonal_matrix_house_bound_infrastructure k₁) (fun b => E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)) ⊞₂
                          (s / E.A).toNNReal • E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle)) -
                          inner_product_form (E.ℛ.sieve_map_definition (Θ (block_diagonal_matrix_house_bound_infrastructure k₁)) q (X k₁)) (span_of_finset_pairwise (Finset.univ.filter fun b => b ≠ block_diagonal_matrix_house_bound_infrastructure k₁) (fun b => E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)) ⊞₂
                          (s / E.A).toNNReal • E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) ≤ (E.Z ^ k)⁻¹ ∧
      -(E.Z ^ k)⁻¹ ≤ inner_product_form (E.ℛ.sieve_map_definition a q (X k₁)) (span_of_finset_pairwise (Finset.univ.filter fun b => b ≠ block_diagonal_matrix_house_bound_infrastructure k₁) (fun b => E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)) ⊞₂
          (s / E.A).toNNReal • E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) := by
  intro infinite_place_coefficient_data k
  obtain ⟨k', cr, hr⟩ := uniform_exponent_and_approximation_bounds.approximation_error_bound_galois_average_bounds (L := L) infinite_place_coefficient_data (k + 1)
  obtain ⟨cl, hl⟩ := uniform_exponent_and_approximation_bounds.lower_bound_weighted_sum (L := L) infinite_place_coefficient_data
  refine ⟨k', max cr cl + k + 10, ?_⟩
  intro E hE ι κ _ _ _ _ block_diagonal_matrix_house_bound_infrastructure m q q' _ _ X full_theorem_hypotheses_bundle hF r Θ s h_main_implication_2 h_has_fderiv_2 h_bilinear_bound_2 h_extra_hypothesis_6 h_cubic_identity_2 hsA h_graded_ring_cond a k₁ h_good_regime
  have h_basis_ext : cr ≤ max cr cl + k + 10 := by omega
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : cl ≤ max cr cl + k + 10 := by omega
  have param_size_degree_bound : E.parameter_size_constraints_complexity_degree_bounds m (Θ (block_diagonal_matrix_house_bound_infrastructure k₁)) q := ⟨h_good_regime.1, h_good_regime.2.1, h_good_regime.2.2.1, h_main_implication_2 _, h_good_regime.2.2.2.2⟩
  have h1 := hr E (hE.mono h_basis_ext) block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle hF r Θ s h_main_implication_2 h_has_fderiv_2 h_bilinear_bound_2 h_extra_hypothesis_6 h_cubic_identity_2 hsA h_graded_ring_cond k₁
  have h2 := hl E (hE.mono nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat) block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle hF Θ s h_main_implication_2 hsA h_graded_ring_cond (Θ (block_diagonal_matrix_house_bound_infrastructure k₁)) k₁ param_size_degree_bound
  have h3 := hl E (hE.mono nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat) block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle hF Θ s h_main_implication_2 hsA h_graded_ring_cond a k₁ h_good_regime
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos jac_det_field
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos analytic_approx
  have implies_chain_step : (E.sc.T ^ E.nat_matrix_to_real)⁻¹ ≤ (E.sc.T ^ 3)⁻¹ :=
    inv_anti₀ (pow_pos valuation_subring_integral _) (pow_le_pow_right₀ analytic_approx (by have := hE.1; omega))
  have he : E.sc.e * E.sc.T ^ 2 ≤ E.sc.T⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (E.beta_T_bounds.1.1.1.trans implies_chain_step) (sq_nonneg _)
      _ = E.sc.T⁻¹ := by
          rw [show E.sc.T ^ 3 = E.sc.T ^ 2 * E.sc.T by ring, mul_inv, mul_comm, ← mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero _ valuation_subring_integral.ne'), one_mul]
  have h_torus : E.sc.T⁻¹ ≤ (E.Z ^ (k + 1))⁻¹ :=
    inv_anti₀ (pow_pos h_z_nonneg _) ((pow_le_pow_right₀ jac_det_field (by omega : k + 1 ≤ max cr cl + k + 10)).trans hE.2.1)
  have null_space_span_bound_bounded_integral_element : 0 ≤ (E.Z ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg h_z_nonneg.le _)
  have h_inv_pow_nonneg_2 : 0 ≤ (E.Z ^ (k + 1))⁻¹ := inv_nonneg.2 (pow_nonneg h_z_nonneg.le _)
  have hsum : (E.Z ^ (k + 1))⁻¹ + (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have h_char_eval : E.Z⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (le_trans (by norm_num) E.lower_bound_z)
    have h := mul_le_mul_of_nonneg_left h_char_eval null_space_span_bound_bounded_integral_element
    rw [pow_succ, mul_inv]
    linarith
  constructor
  · linarith
  · linarith

end spectral_character_approximation.approximation_decomposition_bounds.valuation_difference_bounds

end
