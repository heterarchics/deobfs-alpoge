module
public import Proofs.step_count_height_bounds
public import Proofs.frequency_window_major_arc

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.bounded_index_compression

open additive_combinatorics_sieve spectral_character_approximation.subexponential_matrix

open Classical

def count_valid_indices (η β : ℝ) (r h₀ : ℕ) (x : Fin (ceiling_step_count β r + 1) × Fin (2 ^ h₀)) (k : ℤ) : ℕ :=
  ((Finset.range r).filter fun ν =>
    ((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * exponential_nilpotent 1 η β r (x.1 : ℕ) ν k).card

def bounded_index_subtype (β : ℝ) (r h₀ : ℕ) : Type :=
  {x : Fin (ceiling_step_count β r + 1) × Fin (2 ^ h₀) //
    ((x.1 : ℕ) : ℝ) ≤ β * ceiling_step_count β r / 20 ∧ ((x.2 : ℕ) : ℝ) + 1 ≤ β * 2 ^ h₀ / 70}

instance (β : ℝ) (r h₀ : ℕ) : Fintype (bounded_index_subtype β r h₀) := by
  unfold bounded_index_subtype; infer_instance

instance (β : ℝ) (r h₀ : ℕ) : DecidableEq (bounded_index_subtype β r h₀) := by
  unfold bounded_index_subtype; infer_instance

abbrev product_with_bounded_index (Φ : Type) (β : ℝ) (r h₀ : ℕ) : Type := Φ × bounded_index_subtype β r h₀

def count_from_product_element (η β : ℝ) (r h₀ : ℕ) {Φ : Type} (α : product_with_bounded_index Φ β r h₀) : ℤ → ℕ :=
  count_valid_indices η β r h₀ α.2.1

def ceil_log_scale (K : ℝ) (n : ℕ) : ℕ := ⌈K * Real.logb 2 n⌉₊

def reverse_index_pairing {Φ : Type} {β : ℝ} {r h₀ : ℕ} (φ : Φ) (i : Fin (r + 1)) (x : bounded_index_subtype β r h₀) :
    product_with_bounded_index Φ β r h₀ × Fin (r + 1) :=
  ((φ, x), ⟨r - i, by omega⟩)

end spectral_character_approximation.main_sieve_estimate.bounded_index_compression
