module

public import Proofs.sieve_predicate_ops

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.sieve_parity_and_spectral_tools

open spectral_character_approximation.canonical_submodule_pair

variable {σ : Type}

def sum_elim_scaled_pair_sieve_parity_and_spectral_tools (P : σ → grid_function_type) : σ ⊕ σ → grid_function_type :=
  Sum.elim (scale_predicate 2 (cap_threshold (1 / 2) P)) (scale_predicate 2 (subtract_threshold_admissible_function_sieve (1 / 2) P))

def min_scaled_offset_function (h₀ : ℕ) (P : σ → grid_function_type) : σ × Fin (2 ^ h₀) → grid_function_type := fun x j k =>
  min 1 ((2 : ℝ≥0) ^ h₀ * P x.1 j k - (x.2 : ℕ))

def binary_threshold_indicator (h₀ : ℕ) (P : σ → grid_function_type) : σ × Fin (2 ^ h₀) → grid_function_type := fun x j k =>
  if ((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * P x.1 j k then 1 else 0

end spectral_character_approximation.main_sieve_estimate.sieve_parity_and_spectral_tools
