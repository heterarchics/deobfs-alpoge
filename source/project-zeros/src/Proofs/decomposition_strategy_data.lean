module
public import Proofs.residue_sieve_approximation
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {to_onnf_abbrev : Parameters} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

structure mirror_pair_structure (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (to_onnf_abbrev : Parameters) (q q' : ℕ) [NeZero q] [NeZero q']
    (p g g' top : ℕ → ℝ → ℝ≥0) (lam : ℝ≥0) : Prop where
  node_weight_log_bound : lam ≤ 1
  main_hypothesis_implies_conclusion_main_hypothesis_bundle : zmod_equidistribution_main.sieve_condition sc
  beta_T_bounds : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)
  iterative_join : additive_combinatorics_sieve.decreasing_truncated_sequence_prop sc.n p ∧ additive_combinatorics_sieve.decreasing_truncated_sequence_prop sc.n g ∧ additive_combinatorics_sieve.decreasing_truncated_sequence_prop sc.n g' ∧ additive_combinatorics_sieve.decreasing_truncated_sequence_prop sc.n top
  tiles : to_onnf_abbrev.consistent_weighting p ∧ to_onnf_abbrev.consistent_weighting g ∧ to_onnf_abbrev.consistent_weighting g' ∧ to_onnf_abbrev.consistent_weighting top
  ad_level_zero_maps_to_level_k : ∀ j μ, g j μ = 0 ∨ g j μ = 1
  g_binary_valued : ∀ j μ, g' j μ = 0 ∨ g' j μ = 1
  top_binary : ∀ j μ, top j μ = 0 ∨ top j μ = 1
  g_le_b : ∀ j μ, g j μ ≤ g' j μ
  meet_bound_under_inclusion : ∀ j μ, p j μ ≤ lam
  intersection_equals_adjoint_range : ∀ j μ, g' j μ ≠ 0 → p j μ = lam
  le_top : ∀ j μ, p j μ + (1 - lam) * g' j μ ≤ top j μ
  theorem_sieve_with_prime_q0 : ∀ (a : ℕ → ℝ → ℝ≥0), additive_combinatorics_sieve.decreasing_truncated_sequence_prop sc.n a → to_onnf_abbrev.consistent_weighting a → (∀ j μ, a j μ ≤ top j μ) →
      (∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.field_sieve_data sc Q a)) ∧
      (∃ ζ : structure_with_cell_distance_bound w sc q a, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ) ∧ (∃ ζ : structure_with_cell_distance_bound w sc q' a, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ)
  qq : (q' : ℝ) * sc.T ^ 10 ≤ q
  nonzero_label : Real.log q ≤ sc.T ^ (1 / 2000 : ℝ)

end spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation
