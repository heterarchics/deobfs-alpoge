module

public import Proofs.zmod_tuple_bijections
public import Proofs.sieve_lift_constructions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.sieve_filter_construction

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

def filter_union_over_range (g : Parameters) (i₀ kl uniform_zero_bound : ℕ) : Set ℝ := ⋃ i ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound), g.pairing_map i

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

def sieve_construction {sc : sieve_parameter_context} {g : Parameters} {i₀ kl uniform_zero_bound κ m : ℕ} {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)]
    (six_condition_conjunction_structure : ∀ i, w.field_sieve_data sc (Q' i) (Cone.truncate_at_j m ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator 1))) (ϖ : ℝ≥0) (R' : ℕ) :
    approximation_data_field_sieve_construction w (ultrametric_germ_davenport (κ := κ) Q') :=
  matrix_word_data.scale_tower (5 * m) (scaled_combination_filter ϖ R' (filter_construction_from_bijective (κ := κ) six_condition_conjunction_structure))

end spectral_character_approximation.Filter.sieve_filter_construction
