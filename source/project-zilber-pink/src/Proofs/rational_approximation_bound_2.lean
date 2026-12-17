module
public import Proofs.rational_approximation_nearby
public import Proofs.step_function_matrix_poly
public import Proofs.joint_measure_shifts
public import Proofs.rat_approximation_projection

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem IsRat.isRat_smul {w : main_construction_data_additive_combinatorics_sieve L} {y : w.W.M.F} {R B : ℝ} (hy : w.IsRat y R B) (ξ : ℝ≥0) :
    w.IsRat (ξ • y) (ξ * R) (ξ * B) := by
  exact hy.smul ξ

theorem rat_nat_ceil_bound {w : main_construction_data_additive_combinatorics_sieve L} {z : w.W.M.F} {R' : ℝ} (h : step_function_periodic_bounded z 1 R') : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z ⌈R'⌉₊ := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have := h.1 a
    simpa using this
  · apply top_unique
    rw [← h.2.1]
    exact z.anti (by have := Nat.le_ceil R'; linarith)
  · apply h.2.2
    have := Nat.le_ceil R'
    push_cast
    linarith

theorem approximate_rational_scalar_multiple (w : main_construction_data_additive_combinatorics_sieve L) {y : w.W.M.F} {R B : ℝ} (hy : w.IsRat y R B) {l : ℝ} (hl : 1 ≤ l) :
    ∃ (z : w.W.M.F) (N : ℕ), w.finite_step_range_condition z ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z N ∧ (N : ℝ) ≤ l * R + 3 ∧ |z.step_mean| ≤ 2 ∧
      w.conductor_sum z ≤ l * B ∧ dist z (l.toNNReal • y) ≤ 2 := by
  have h_last_bound_4 : (0 : ℝ) ≤ l := by linarith
  have r_nonneg : 0 ≤ R := by
    by_contra hneg
    push_neg at hneg
    have h1 := hy.range.1
    have h2 := hy.range.2 (-R) (by linarith)
    rw [h1] at h2
    have h3 := congrArg (finite_strict_complete_distance.theta_log_map (M := w.W.M)) h2
    rw [finite_strict_complete_distance.rank_bot_zero, finite_strict_complete_distance.rank_top_formula, w.W.mass] at h3
    simp at h3
  have hy' := IsRat.isRat_smul hy l.toNNReal
  rw [Real.coe_toNNReal _ h_last_bound_4] at hy'
  obtain ⟨z, hf, hm, hD, hd, h_sieve_weight_2, -⟩ := rational_approximation_nearby w hy' one_pos (le_refl (l * R + 2 * 1))
  refine ⟨z, ⌈l * R + 2 * 1⌉₊, hf, rat_nat_ceil_bound hm, ?_, by linarith, hD, by linarith⟩
  have hR : 0 ≤ l * R := mul_nonneg h_last_bound_4 r_nonneg
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ l * R + 2 * 1)
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
