module

public import Proofs.sieve_weighted_bounds
public import Proofs.section_lipschitz_estimates
public import Proofs.energy_bound_existence_thresholds
public import Proofs.support_bound_threshold
public import Proofs.diophantine_bilinear_bound

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem full_sieve_construction.existence_of_support_function_with_sum_inequality (hH : additive_combinatorics_sieve.Field.field_galois_approximation.uniform_nonempty_property L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∃ v : R.supp → Fin tendsto_to_zero_transverse_tendsto.I → main_structure_spectral_character_approximation.weight_function_type L, (∀ p b, (R.L' p).good_vector_condition_spectral_character_approximation tendsto_to_zero_transverse_tendsto.log_sq_ceiling (tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1) (v p b)) ∧
    ∀ (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'), R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle →
      ∀ p ∈ R.min_as_double_indicator_sum,
        ∑ b, (((R.L' p).A : ℝ) * automorphism_family_weight tendsto_to_zero_transverse_tendsto.log_sq_ceiling ((R.L' p).weighted_step_function (v p b)) + (R.L' p).galois_averaged_triple_sum (R.flat_coefficient_extraction p.1 p.2 b)) -
            (tendsto_to_zero_transverse_tendsto.I + 1) * tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) ≤
          (R.dense_embedding p.1).b (R.construct_height_function X) ((R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨k', conditional_weight_function, hP⟩ := main_structure_spectral_character_approximation.main_inequality_bound_diophantine_approximation_main_10_3 hH 3 2
  obtain ⟨c₁, h₁⟩ := section_distance_inequality_bounds.field_existence_bound hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := section_distance_inequality_bounds.average_gap hH k' β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := section_distance_inequality_bounds.param_matrix (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max c₁ c₂) (max c₃ conditional_weight_function), fun threshold_n hc scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ threshold_n (le_trans (by omega) hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₂, hx₂⟩ := h₂ threshold_n (le_trans (by omega) hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₃, hx₃⟩ := h₃ threshold_n (le_trans (by omega) hc) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  refine ⟨max (max x₁ x₂) (max x₃ 1), fun tendsto_to_zero_transverse_tendsto R hx => ?_⟩
  have hx1 : x₁ ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x₃ ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have h_x_le_shift : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hT := hx₂ tendsto_to_zero_transverse_tendsto R hx2
  have hT' : ∀ (p : R.supp) (b : Fin tendsto_to_zero_transverse_tendsto.I), _ := fun p b => (hT p).2 b
  choose v boolean_component_weight using hT'
  refine ⟨v, fun p b => (boolean_component_weight p b).1, fun X full_theorem_hypotheses_bundle h_encard_le p hp => ?_⟩
  haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  obtain ⟨h_extra_hypothesis_4, hS, hS', hr, hsA, hβ, h_j_bound_2, h_frac_simplify⟩ := hx₃ tendsto_to_zero_transverse_tendsto R hx3 p
  have hB := hx₁ tendsto_to_zero_transverse_tendsto R hx1 p hp (v p) (fun b => (boolean_component_weight p b).1) X full_theorem_hypotheses_bundle h_encard_le
  have intro_hypothesis : (R.L' p).valid_encoding_structure_conditional_midpoint_protocol conditional_weight_function := main_structure_spectral_character_approximation.valid_encoding_structure_conditional_midpoint_protocol.mono (le_trans (by omega) hc) (R.valid_encoding_conditional p.1 p.2)
  have hPc : ∀ k : R.irreducible_complex_representation_data,
      (R.dense_embedding p.1).b (R.ℛ.sieve_map_definition ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) tendsto_to_zero_transverse_tendsto.q (X k))
          ((R.dense_embedding p.1).base_point ((R.L' p).A • R.ℛ.sieve_map_definition ((R.L' p).weighted_step_function (v p (R.index_to_component k))) tendsto_to_zero_transverse_tendsto.q (X k))) -
          (R.L' p).g.β * ((R.L' p).Z ^ 2)⁻¹ ≤
        (R.dense_embedding p.1).b (R.ℛ.sieve_map_definition ((R.L' p).mk_word ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) tendsto_to_zero_transverse_tendsto.q (X k))
          ((R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle)) := fun k =>
    hP (R.L' p) intro_hypothesis R.index_to_component tendsto_to_zero_transverse_tendsto.log_sq_ceiling tendsto_to_zero_transverse_tendsto.q R.q' X full_theorem_hypotheses_bundle (h_extra_hypothesis_4 X full_theorem_hypotheses_bundle h_encard_le) (tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2)
      (fun b => (R.L' p).weighted_step_function (v p b)) (tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1) (fun b => (boolean_component_weight p b).1.2.2.2.1) (fun b => (boolean_component_weight p b).2.1)
      hS hS' hr (fun b => (boolean_component_weight p b).2.2.1) hsA hβ _ k ((hT p).1 k)
  have h_degree_bound_10 : ∀ b, _ := fun b => (boolean_component_weight p b).2.2.2 X full_theorem_hypotheses_bundle h_encard_le
  have e1 := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => h_degree_bound_10 b)
  have e2 := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hPc k)
  have eval_rename_sum_inr_eq_aeval_map : ∀ T : Fin tendsto_to_zero_transverse_tendsto.I → R.irreducible_complex_representation_data → ℝ,
      (∑ b, ∑ k ∈ Finset.univ.filter (fun k => R.index_to_component k = b), T b k) = ∑ k, T (R.index_to_component k) k := by
    intro T
    rw [← Finset.sum_fiberwise Finset.univ R.index_to_component (fun k => T (R.index_to_component k) k)]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun k hk => ?_))
    rw [(Finset.mem_filter.1 hk).2]
  replace e1 := le_trans e1 (le_of_eq (eval_rename_sum_inr_eq_aeval_map _))
  beta_reduce at e1
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e1 e2
  have h_x_le_pow8 : 0 ≤ tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hI : (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I := Nat.cast_nonneg _
  have hP0 : 0 ≤ tendsto_to_zero_transverse_tendsto.I * (tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ)) := mul_nonneg hI (mul_nonneg h_frac_simplify h_x_le_pow8)
  nlinarith [hB, e1, e2, h_j_bound_2, hP0, mul_nonneg h_frac_simplify h_x_le_pow8]

end spectral_character_approximation
