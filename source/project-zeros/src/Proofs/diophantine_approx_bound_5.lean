module

public import Proofs.sieve_weighted_bounds
public import Proofs.joint_error_bounds
public import Proofs.projection_orth_decomp

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.diophantine_approximation_threshold.sub_3

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem diophantine_approximation_bound_sub :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ p ∈ R.special_primes_attached, ∀ (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'), R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle →
      (R.dense_embedding p.1).lub_value ((R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)) = 0 ∧
        dist ((R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)) filtration_data_field_galois_approximation.o ≤ tendsto_to_zero_transverse_tendsto.a₀ * Real.sqrt tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 4 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := spectral_character_approximation.asymptotic_error_bounds.second_error_bound (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun threshold_n h_cubic_bound_9 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hc₀ threshold_n h_cubic_bound_9 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  refine ⟨x₀, fun tendsto_to_zero_transverse_tendsto R hx p _ X full_theorem_hypotheses_bundle h_encard_le => ⟨?_, ?_⟩⟩
  · exact ((R.dense_embedding p.1).pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle) (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)).2.1
  · calc dist ((R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)) filtration_data_field_galois_approximation.o
          = dist ((R.dense_embedding p.1).pair_equiv_fin_mul.base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)) ((R.dense_embedding p.1).pair_equiv_fin_mul.base_point 0) :=
            congrArg (dist ((R.dense_embedding p.1).pair_equiv_fin_mul.base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle))) (R.dense_embedding p.1).pair_equiv_fin_mul.zero_equals_origin.symm
      _ ≤ dist (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle) 0 :=
          ((R.dense_embedding p.1).pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound _ _).1.trans
            (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist (R.dense_embedding p.1).pair_equiv_fin_mul.sub_unit_trivial _ _)
      _ = norm_from_origin (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle) := rfl
      _ ≤ tendsto_to_zero_transverse_tendsto.a₀ * Real.sqrt tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 4 := hx₀ tendsto_to_zero_transverse_tendsto R hx X full_theorem_hypotheses_bundle h_encard_le

end spectral_character_approximation.diophantine_approximation_threshold.sub_3
