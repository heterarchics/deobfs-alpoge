module
public import Proofs.approximation_within_radius
public import Proofs.step_function_matrix_poly
public import Proofs.joint_measure_shifts
public import Proofs.rat_approximation_projection

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A}

theorem IsRat.isRat_smul {y : A.M.F} {R B : ℝ} (hy : IsRat d y R B) (ξ : ℝ≥0) :
    IsRat d (ξ • y) (ξ * R) (ξ * B) := by
  refine ⟨hy.fin.smul ξ, by rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, hy.mean, mul_zero], hy.range.smul ξ, ?_⟩
  have h := d.D_smul_eq ξ 0 y
  rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at h
  rw [h]
  exact mul_le_mul_of_nonneg_left hy.ht ξ.2

theorem rat_nat_ceil_bound {z : A.M.F} {R' : ℝ} (h : step_function_periodic_bounded z 1 R') : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z ⌈R'⌉₊ := by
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

theorem approximate_rational_scalar_multiple (hA : d.good_curve_structure 2000) {y : A.M.F} {R B : ℝ} (hy : IsRat d y R B) {l : ℝ}
    (hl : 1 ≤ l) :
    ∃ (z : A.M.F) (N : ℕ), A.finite_step_range_condition z ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z N ∧ (N : ℝ) ≤ l * R + 3 ∧ |z.step_mean| ≤ 2 ∧
      d.D z ≤ l * B ∧ dist z (l.toNNReal • y) ≤ 2 := by
  have h_last_bound_4 : (0 : ℝ) ≤ l := by linarith
  have hy' := additive_combinatorics_sieve.IsRat.isRat_smul hy l.toNNReal
  rw [Real.coe_toNNReal _ h_last_bound_4] at hy'
  obtain ⟨z, hf, hm, hD, hd, h_sieve_weight_2, -⟩ := rational_approximation_nearby hA hy' one_pos (le_refl (l * R + 2 * 1))
  refine ⟨z, ⌈l * R + 2 * 1⌉₊, hf, rat_nat_ceil_bound hm, ?_, by linarith, hD, by linarith⟩
  have hR : 0 ≤ l * R := mul_nonneg h_last_bound_4 (entropy_decomposition_determinant.probabilistic_independence_bounds.matrix_reduction_relation.IsRat.is_rat_radius_nonneg_projection_norm_quasirandom_bounds_3 hy)
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ l * R + 2 * 1)
  linarith

end additive_combinatorics_sieve
