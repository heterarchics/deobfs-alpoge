module

public import Proofs.sieve_hypothesis_bundle
public import Proofs.free_lattice_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.box_index_sqrt_scaling

open additive_combinatorics_sieve entropy_decomposition_determinant spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem box_index_bound {β : ℝ} {r : ℕ} (l : Fin (ceiling_step_count β r + 1)) : normalized_level_factor β r l ≤ 1 := by
  unfold normalized_level_factor
  have hle : ceiling_step_count β r - (l : ℕ) + r ≤ total_step_count β r := by unfold total_step_count; omega
  rcases Nat.eq_zero_or_pos (total_step_count β r) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (by exact_mod_cast hpos)]
    exact_mod_cast hle

theorem le_sqrt_scaling {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q q : ℕ} [NeZero Q] [NeZero q]
    {ξ : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : Φ × Fin (r + 1) => Q)} {y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : Φ × Fin (r + 1) => q)}
    {δ : ℝ} (hδ : 0 ≤ δ) (h : Le zmod_shift_add ξ y δ) :
    Le zmod_shift_add (lift_scaled_box (β := β) ξ) (lift_scaled_box (β := β) y) (δ * Real.sqrt (ceiling_step_count β r + 1)) := by
  have hl : ∀ l : Fin (ceiling_step_count β r + 1), Le zmod_shift_add (ξ.smul (normalized_level_factor β r l)) (y.smul (normalized_level_factor β r l)) δ := by
    intro l
    refine matrix_word_data.le_monotone_in_delta (matrix_word_data.smul_le_mono h _) ?_
    have h1 : ((normalized_level_factor β r l : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast box_index_bound l
    have h0 : (0 : ℝ) ≤ normalized_level_factor β r l := (normalized_level_factor β r l).2
    nlinarith
  have hc := matrix_word_data.le_equiv_reindex (matrix_word_data.le_map_index (matrix_word_data.le_pi_root_sum_square hl) (matrix_word_data.equiv_is_valid (box_index_equiv (Φ := Φ) (β := β) (r := r) q)))
    (box_index_equiv (Φ := Φ) (β := β) (r := r) Q)
  refine matrix_word_data.le_monotone_in_delta hc (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul' _ (sq_nonneg δ),
    Real.sqrt_sq hδ, mul_comm]
  push_cast
  ring_nf


end spectral_character_approximation.main_sieve_estimate.box_index_sqrt_scaling
