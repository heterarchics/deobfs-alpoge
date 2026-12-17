module

public import Proofs.bounded_index_compression

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.grid_index_bounds

open additive_combinatorics_sieve spectral_character_approximation.subexponential_matrix spectral_character_approximation.main_sieve_estimate.bounded_index_compression

def beta_threshold (β₀ : ℝ) : ℝ := min (β₀ / 3) (1 / 500)

def grid_size (β : ℝ) (r h₀ : ℕ) : ℕ := (ceiling_step_count β r + 1) * 2 ^ h₀

def grid_index_equiv (β : ℝ) (r h₀ : ℕ) : Fin (grid_size β r h₀) ≃ Fin (ceiling_step_count β r + 1) × Fin (2 ^ h₀) :=
  finProdFinEquiv.symm

def indexed_integer_sequence_from_grid (η β : ℝ) (r h₀ : ℕ) (t : Fin (grid_size β r h₀)) : ℤ → ℕ :=
  count_valid_indices η β r h₀ (grid_index_equiv β r h₀ t)

def log_ceiling_parameter (η β : ℝ) : ℤ := ⌈Real.log (7 / 5 * (1 - β)) / η⌉

end spectral_character_approximation.main_sieve_estimate.grid_index_bounds
