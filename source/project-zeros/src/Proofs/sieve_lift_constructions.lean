module

public import Proofs.filter_construction_orthogonality
public import Proofs.zmod_sieve_equidistribution

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

abbrev is_norm_on_R2 (κ m : ℕ) : Type := Fin κ × Fin (m + 1)

abbrev lifted_state {κ m : ℕ} (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (N : ℕ) : Type := ↥𝓔 × (is_norm_on_R2 κ m → ZMod N)

def lifted_eval {κ m : ℕ} (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (N : ℕ) : lifted_state 𝓔 N → is_norm_on_R2 κ m → ℤ :=
  fun x α => (N : ℤ) * x.1.1 α + ((x.2 α).val : ℤ)

def filter_construction_sieve_constructions_2 {κ m : ℕ} (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) : approximation_data_field_sieve_construction w (lifted_state 𝓔 N) :=
  scaled_combination_filter ϖ R fun v => make_filter_object m v (lifted_eval 𝓔 N)

def filter_refinement {κ m : ℕ} (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) : approximation_data_field_sieve_construction w (lifted_state 𝓔 N) :=
  matrix_word_data.scale_tower (5 * m) (filter_construction_sieve_constructions_2 (w := w) 𝓔 N ϖ R)

def weighted_sum_sieve_constructions (g : Parameters) {κ m : ℕ} (i₀ kl uniform_zero_bound : ℕ) (α : is_norm_on_R2 κ m) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound),
    if (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m) then (g.pairing_map i).indicator 1 μ else 0

def shift_modular {κ m : ℕ} {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)} {N N₁ : ℕ} (x : lifted_state 𝓔 N) (D : is_norm_on_R2 κ m → ZMod N₁) :
    lifted_state 𝓔 N :=
  (x.1, zmod_shift_add x.2 D)

end spectral_character_approximation.Filter
