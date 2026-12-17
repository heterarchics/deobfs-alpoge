module

public import Proofs.sieve_zeta_extension
public import Proofs.zeta_function_bound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.iterative_zeta_approximation_assembly

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

open Classical

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem tower_approximation_symmetry {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) {q : ℕ} [NeZero q] {p : ℕ → ℝ → ℝ≥0}
    (hq : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∃ (Q : ℕ) (_ : NeZero Q), (q : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      Nonempty (w.field_sieve_data sc Q p))
    (ζ : structure_with_cell_distance_bound w sc q p) (J : w.field_sieve_data sc q p) :
    corner_distance_structure ζ.toapproximation_data_field_sieve_construction J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction (2 / sc.T) ∧ corner_distance_structure J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction ζ.toapproximation_data_field_sieve_construction (2 / sc.T) := by
  obtain ⟨Q, _, hQq, pair_second_component, ⟨h_decomp_12⟩⟩ := hQ
  obtain ⟨h_zeta_3, neg_vector_bound, -⟩ := zmod_equidistribution_main.exists_zeta_with_given_properties hT hq J
  have h1 := zmod_equidistribution_main.zeta_function_bound_zmod_equidistribution_main hQq pair_second_component h_decomp_12 ζ h_zeta_3
  rw [neg_vector_bound] at h1
  refine ⟨h1, fun X hX => ?_⟩
  rw [dist_comm]
  exact h1 X hX

end spectral_character_approximation.sieve_construction_estimates.iterative_zeta_approximation_assembly
