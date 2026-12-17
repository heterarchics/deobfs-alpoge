module
public import Proofs.diophantine_approximation_stability
public import Proofs.zmod_covering_preservation

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_distance_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem diophantine_approximation_distance_bound : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : bounded_measurable_function L) (b : ι → bounded_measurable_function L)
      (X : product_finite_type → vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : product_finite_type → vec_mod_q E.w.D (E.P ^ e))
      (H H' : product_finite_type → vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → product_finite_type → vec_mod_q E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.parameter_size_constraints_complexity_degree_bounds m s₀ (E.P ^ e) → E.parameter_size_constraints_complexity_degree_bounds m s₀ (E.P ^ e * E.Υ ^ 2) → E.parameter_size_constraints_complexity_degree_bounds m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.parameter_size_constraints_complexity_degree_bounds m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.parameter_size_constraints_complexity_degree_bounds m (b z) (E.P ^ e)) →
      E.closeness_condition m r (E.Z ^ k')⁻¹ s₀ → E.closeness_condition m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.closeness_condition m r (E.Z ^ k')⁻¹ (b z)) →
      E.good_norm_condition m r (E.P ^ e) → E.good_norm_condition m r (E.P ^ e * E.Υ ^ 4) →
      uniform_random_variable (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω)) →
      dist (E.S.residual_map (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q X Y) ⊞₂ E.ℛ.sieve_map_definition s₀ _ (E.add_mod_q (E.lift_mod_n r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.add_mod_q X Y)) ⊞₂ E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T))
          (E.S.residual_map (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q X Y) ⊞₂ E.ℛ.sieve_map_definition s₀ _ (E.lift_mod_n r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₀, h₀⟩ := cone_foldr_summability.inverse_power_dominates_error (L := L) k
  obtain ⟨c₁, h₁⟩ := cone_foldr_summability.discrepancy_bound_for_reconstructed_map (L := L)
  refine ⟨0, max (max c₀ c₁) 1, ?_⟩
  intro E hE ι _ _ m r e s₀ s₁ b X Y H H' T hι hr hasFDeriv_re_of_hasDerivAt hs rational_in_zmultiples_implies_zero h_equiv_eq hf1 main_hypothesis hfb r_nonneg hR1 hRb hS hS' hU
  have hVU := cone_foldr_summability.covering_preserved_under_combination E r e hasFDeriv_re_of_hasDerivAt X Y H H' T hU
  have hW := cone_foldr_summability.covering_preserved_under_negation E r e hasFDeriv_re_of_hasDerivAt X Y H H' T hU
  have h_derivation_rule := h₁ E (hE.mono (by omega)) e (E.lift_mod_n r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4))
    (E.add_mod_q X Y) hW
  have hc : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have h_approx_cond_14 := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.dist_bound_two_constructions E.ℛ (a := s₀) (a' := s₁) hc
    ⟨rational_in_zmultiples_implies_zero.1, rational_in_zmultiples_implies_zero.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, rational_in_zmultiples_implies_zero.2.2.2.1⟩ ⟨hf1.1, hf1.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, hf1.2.2.2.1⟩
    hs main_hypothesis.2.2.2.2 hf1.2.2.2.2 main_hypothesis.2.2.2.2 hVU hW (-1) (Or.inr rfl) h_derivation_rule
  have he := h₀ E (hE.mono (by omega))
  refine (spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.operator_nonexpansive E.S _ _).trans ?_
  refine (op_lipschitz _ _ _ _).trans ?_
  rw [dist_self, add_zero, op_commutativity (E.ℛ.sieve_map_definition s₁ _ _), op_commutativity (E.ℛ.sieve_map_definition s₁ _ _), dist_comm]
  exact h_approx_cond_14.trans he

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_distance_bounds_2

end
