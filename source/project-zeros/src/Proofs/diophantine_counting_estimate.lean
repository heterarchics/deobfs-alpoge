module

public import Proofs.combined_shifted_map_entropy
public import Proofs.torsion_bilinear_disjoint
public import Proofs.distribution_approx_estimate
public import Proofs.norm_bound_factorization
public import Proofs.galois_field_decomposition

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.main_structure_spectral_character_approximation

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_counting_estimate_diophantine_approximation_main_10 (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ infinite_place_coefficient_data k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → product_finite_type → vec_mod_q E.w.D q) (full_theorem_hypotheses_bundle : ι → product_finite_type → vec_mod_q E.w.D q'),
      E.parameter_constraints_diophantine_approximation_main_10 infinite_place_coefficient_data block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle →
    ∀ f : κ → quotient_valid_sections L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → block_diagonal_matrix_house_bound_infrastructure k = block_diagonal_matrix_house_bound_infrastructure k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
    ∀ (r N : ℕ), (∀ b V, E.fiber_sum (fun τ j => ∑ k₁ ∈ Finset.univ.filter (fun k₁ => block_diagonal_matrix_house_bound_infrastructure k₁ = b), f k₁ τ j) V ≤ r) →
      (r : ℝ) ≤ E.Z ^ 3 → E.good_norm_condition m r q' → q' = N * E.P ^ r → N.Coprime E.P →
      inner_product_form (span_of_finset_pairwise Finset.univ (fun k₁ => E.ℛ.sieve_map_definition (E.mk_word (f k₁)) q (X k₁)) ⊞₂ E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) (E.combined_mf_with_pair block_diagonal_matrix_house_bound_infrastructure N X full_theorem_hypotheses_bundle) ≤
        E.entropy_bound_diophantine_approximation_main_10 κ q + (E.Z ^ k)⁻¹ := by
  intro infinite_place_coefficient_data k
  obtain ⟨c₁, h₁⟩ := spectral_character_approximation.distribution_approximation_estimates.gray_code_list hH infinite_place_coefficient_data (k + infinite_place_coefficient_data + 1)
  obtain ⟨c₂, h₂⟩ := spectral_character_approximation.distribution_approximation_estimates.split hH infinite_place_coefficient_data (k + 1)
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι κ _ _ _ _ block_diagonal_matrix_house_bound_infrastructure m q q' _ _ X full_theorem_hypotheses_bundle hF f hf hd r N ht hr hS hq hN
  have hM := h₁ E (hE.mono (le_max_left _ _)) block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle hF f hf hd
  have hSp := h₂ E (hE.mono (le_max_right _ _)) block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle hF f hf hd r N ht hr hS hq hN
  have hn := spectral_character_approximation.distribution_approximation_estimates.norm_bound_power_of_Z E block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle infinite_place_coefficient_data hF r N hq
  have hz : (0 : ℝ) < E.Z := by linarith [E.lower_bound_z]
  have hz3 : (3 : ℝ) ≤ E.Z := by linarith [E.lower_bound_z]
  have hlip := cross_inner_product_approx (E.combined_mf_with_pair block_diagonal_matrix_house_bound_infrastructure N X full_theorem_hypotheses_bundle)
    (span_of_finset_pairwise Finset.univ (fun k₁ => E.ℛ.sieve_map_definition (E.mk_word (f k₁)) q (X k₁)) ⊞₂ E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle)
    (E.lifted_module_construction block_diagonal_matrix_house_bound_infrastructure f q' full_theorem_hypotheses_bundle ⊞₂ E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle)
  rw [inner_symm_normed_cone_structure (E.combined_mf_with_pair block_diagonal_matrix_house_bound_infrastructure N X full_theorem_hypotheses_bundle), inner_symm_normed_cone_structure (E.combined_mf_with_pair block_diagonal_matrix_house_bound_infrastructure N X full_theorem_hypotheses_bundle)] at hlip
  have hpk : (0 : ℝ) < E.Z ^ infinite_place_coefficient_data := pow_pos hz _
  have e1 : E.Z ^ infinite_place_coefficient_data * (E.Z ^ (k + infinite_place_coefficient_data + 1))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [show k + infinite_place_coefficient_data + 1 = (k + 1) + infinite_place_coefficient_data by ring, pow_add]
    field_simp
  have e2 : 3 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have h3 : 3 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hz]; exact hz3
    rw [pow_succ, mul_inv]
    have hk : (0 : ℝ) ≤ (E.Z ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg hz.le _)
    nlinarith
  have H_product_rule : norm_from_origin (E.combined_mf_with_pair block_diagonal_matrix_house_bound_infrastructure N X full_theorem_hypotheses_bundle) *
      dist (span_of_finset_pairwise Finset.univ (fun k₁ => E.ℛ.sieve_map_definition (E.mk_word (f k₁)) q (X k₁)) ⊞₂ E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle)
        (E.lifted_module_construction block_diagonal_matrix_house_bound_infrastructure f q' full_theorem_hypotheses_bundle ⊞₂ E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) ≤ 2 * (E.Z ^ (k + 1))⁻¹ := by
    calc _ ≤ (2 * E.Z ^ infinite_place_coefficient_data) * (E.Z ^ (k + infinite_place_coefficient_data + 1))⁻¹ :=
          mul_le_mul hn hM dist_nonneg (by positivity)
      _ = 2 * (E.Z ^ (k + 1))⁻¹ := by rw [mul_assoc, e1]
  have := (abs_le.1 hlip).2
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation

end
