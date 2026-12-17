module
public import Proofs.jordan_block_expansion

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
namespace projective_line_submodule_rank
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem double_sum_reindex_projective_line_submodule_rank (a : ℕ → ℝ) (q : ℕ) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), a j = ∑ j ∈ Finset.range q, (q - j : ℝ) * a j := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : ∀ j : ℕ, (((q + 1 : ℕ) : ℝ) - j) * a j = (q - j) * a j + a j := fun j => by push_cast; ring
    simp_rw [Finset.sum_range_succ (fun d => ∑ j ∈ Finset.range (d + 1), a j), ih, e, Finset.sum_add_distrib,
      Finset.sum_range_succ (fun j => ((q : ℝ) - j) * a j), sub_self, zero_mul, add_zero]

theorem sum_range_eq_choose_two (s : ℕ) : ∑ j ∈ Finset.range s, (j : ℝ) = s * (s - 1) / 2 := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem step_top_for_large_a {x : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ :=
  top_le_iff.1 (h.2.1 ▸ x.anti ha)

theorem sum_step_difference {x : M.F} {c : ℕ} (h : is_step_function_matrix_step_filtration_foundations x c) :
    ∑ j ∈ Finset.range (2 * c), (M.top_val - is_pow_of_succ (x.step (c - j))) = linear_function_of_x x c := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← h.eq_integral_step]
  delta linear_function_of_x; push_cast; ring

theorem weighted_sum_step_difference {x : M.F} {c : ℕ} (h : is_step_function_matrix_step_filtration_foundations x c) :
    ∑ j ∈ Finset.range (2 * c), (j : ℝ) * (M.top_val - is_pow_of_succ (x.step (c - j))) = quadratic_expression_probabilistic_independence_bounds x c := by
  have h2 := h.sq_norm_eq_integral_sq
  have h4 : ∑ i ∈ Finset.range (2 * c), (2 * (c - i : ℝ) - 1) * is_pow_of_succ (x.step (c - i)) =
      (2 * c - 1) * ∑ i ∈ Finset.range (2 * c), is_pow_of_succ (x.step (c - i)) -
        2 * ∑ i ∈ Finset.range (2 * c), (i : ℝ) * is_pow_of_succ (x.step (c - i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h4] at h2
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_range_eq_choose_two]
  delta quadratic_expression_probabilistic_independence_bounds; push_cast at *
  linear_combination (-1 / 2 : ℝ) * h2 + ((2 * c - 1) / 2 : ℝ) * h.eq_integral_step

theorem double_sum_step_identity {x : M.F} {c : ℕ} (h : is_step_function_matrix_step_filtration_foundations x c) {q : ℕ} (hq : 2 * c ≤ q) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), (M.top_val - is_pow_of_succ (x.step (c - j))) =
      q * linear_function_of_x x c - quadratic_expression_probabilistic_independence_bounds x c := by
  have hz : ∀ j ∈ Finset.Ico (2 * c) q, ((q : ℝ) - j) * (M.top_val - is_pow_of_succ (x.step (c - j))) = 0 := by
    intro j hj
    have : (2 * c : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.1 hj).1
    rw [step_top_for_large_a h (by linarith)]
    simp only [finite_strict_complete_distance.top_val, sub_self, mul_zero]
  rw [double_sum_reindex_projective_line_submodule_rank, ← Finset.sum_range_add_sum_Ico _ hq, Finset.sum_eq_zero hz, add_zero]
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_step_difference h, weighted_sum_step_difference h]

end projective_line_submodule_rank
end entropy_decomposition_determinant.probabilistic_independence_bounds
