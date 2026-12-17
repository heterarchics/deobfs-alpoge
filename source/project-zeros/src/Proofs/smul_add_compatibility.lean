module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.complexity_bound_proof

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.asymptotic_existence_and_bound_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.Filter spectral_character_approximation.pairing_pattern_structure

open Classical

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem smul_add_compatibility {Γ : Type} [Fintype Γ] (c a b a' b' : ℝ≥0) (ha : c * a = a') (hb : c * b = b')
    (z : approximation_data_field_sieve_construction w Γ) :
    corner_distance_structure (approximation_data_field_sieve_construction.smul c (matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle a) (approximation_data_field_sieve_construction.smul b z))) (matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle a') (approximation_data_field_sieve_construction.smul b' z)) 0 := by
  intro X _
  subst ha hb
  simp only [approximation_data_field_sieve_construction.smul, matrix_word_data.add, approximation_data_field_sieve_construction.cycle_add, approximation_data_field_sieve_construction.scaled_cycle]
  rw [normed_smul_metric_space.smul_dist_add, smul_smul, smul_smul, dist_self]

end spectral_character_approximation.sieve_construction_estimates.asymptotic_existence_and_bound_estimates
