module
public import Proofs.decomposition_strategy_data

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {to_onnf_abbrev : Parameters} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

private theorem weight_scaling_preservation {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n a) (t : ℝ≥0) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

private theorem weight_scaling_preservation_abstract {to_onnf_abbrev : Parameters} {a : ℕ → ℝ → ℝ≥0} (ha : to_onnf_abbrev.consistent_weighting a) (t : ℝ≥0) :
    to_onnf_abbrev.consistent_weighting (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

theorem existence_of_special_elements_distance_entropy_approximation (H : mirror_pair_structure w sc to_onnf_abbrev q q' p g g' top lam) :
    (∃ ζ : structure_with_cell_distance_bound w sc q p, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ) ∧ (∃ ζ : structure_with_cell_distance_bound w sc q ((1 - lam) • g'), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ) ∧
      (∃ ζ : structure_with_cell_distance_bound w sc q' ((1 - lam) • g), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ) ∧ (∃ ζ : structure_with_cell_distance_bound w sc q' ((1 - lam) • g'), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ) ∧
      (∃ ζ : structure_with_cell_distance_bound w sc q ((1 - lam) • g), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ) := by
  obtain ⟨sp, sg, h_witness_32, -⟩ := H.iterative_join
  obtain ⟨constant_x_pow_p_minus_1, tg, tg', -⟩ := H.tiles
  have hp : ∀ j μ, p j μ ≤ top j μ := fun j μ =>
    le_trans (le_add_of_nonneg_right (by positivity)) (H.le_top j μ)
  have hg' : ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact le_trans (le_add_of_nonneg_left (by positivity)) (H.le_top j μ)
  have hg : ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ => by
    refine le_trans ?_ (hg' j μ)
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (H.g_le_b j μ) (by positivity)
  have multiplicative_submultiplicative := H.theorem_sieve_with_prime_q0 p sp constant_x_pow_p_minus_1 hp
  have h_finset_subset := H.theorem_sieve_with_prime_q0 _ (weight_scaling_preservation h_witness_32 (1 - lam)) (weight_scaling_preservation_abstract tg' (1 - lam)) hg'
  have type_e := H.theorem_sieve_with_prime_q0 _ (weight_scaling_preservation sg (1 - lam)) (weight_scaling_preservation_abstract tg (1 - lam)) hg
  exact ⟨multiplicative_submultiplicative.2.1, h_finset_subset.2.1, type_e.2.2, h_finset_subset.2.2, type_e.2.1⟩

end spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation
