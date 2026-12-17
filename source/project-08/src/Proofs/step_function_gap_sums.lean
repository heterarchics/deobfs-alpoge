module

public import Proofs.jordan_block_gauss_sum

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
namespace projective_line_submodule_rank
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem double_sum_reindexing_projective_line_submodule_rank_2 (a : ℕ → ℝ) (q : ℕ) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), a j = ∑ j ∈ Finset.range q, (q - j : ℝ) * a j := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc,
      ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring

theorem sum_of_first_n_naturals (s : ℕ) : ∑ j ∈ Finset.range s, (j : ℝ) = s * (s - 1) / 2 := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem step_at_large_value_is_top {x : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ :=
  top_unique (h.2.1 ▸ x.anti ha)

theorem sum_of_step_gaps {x : M.F} {c : ℕ} (h : is_step_function_matrix_step_filtration_foundations x c) :
    ∑ j ∈ Finset.range (2 * c), (M.top_val - log_cubed_bound (x.step (c - j))) = linear_function_of_x x c := by
  rw [Finset.sum_sub_distrib, ← h.F_image_has_zero_mean, linear_function_of_x]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

theorem weighted_sum_of_step_gaps {x : M.F} {c : ℕ} (h : is_step_function_matrix_step_filtration_foundations x c) :
    ∑ j ∈ Finset.range (2 * c), (j : ℝ) * (M.top_val - log_cubed_bound (x.step (c - j))) = quadratic_expression_probabilistic_independence_bounds x c := by
  have e : ∑ j ∈ Finset.range (2 * c), (2 * (c - j : ℝ) - 1) * log_cubed_bound (x.step (c - j)) =
      (2 * c - 1) * (x.step_mean + c * M.top_val) - 2 * ∑ j ∈ Finset.range (2 * c), (j : ℝ) * log_cubed_bound (x.step (c - j)) := by
    rw [h.F_image_has_zero_mean, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [quadratic_expression_probabilistic_independence_bounds, h.rep_norm_squared, e, sum_of_first_n_naturals]
  push_cast
  ring

theorem double_sum_step_gaps_formula {x : M.F} {c : ℕ} (h : is_step_function_matrix_step_filtration_foundations x c) {q : ℕ} (hq : 2 * c ≤ q) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), (M.top_val - log_cubed_bound (x.step (c - j))) =
      q * linear_function_of_x x c - quadratic_expression_probabilistic_independence_bounds x c := by
  rw [double_sum_reindexing_projective_line_submodule_rank_2, ← sum_of_step_gaps h, ← weighted_sum_of_step_gaps h, Finset.mul_sum, ← Finset.sum_sub_distrib]
  symm
  refine (Finset.sum_congr rfl fun j _ => (sub_mul _ _ _).symm).trans
    (Finset.sum_subset (Finset.range_mono hq) fun j _ hj => ?_)
  have : (2 * c : ℝ) ≤ j := by exact_mod_cast not_lt.1 (mt Finset.mem_range.2 hj)
  rw [step_at_large_value_is_top h (by linarith), finite_strict_complete_distance.top_val, sub_self, mul_zero]

end projective_line_submodule_rank
end entropy_decomposition_determinant.probabilistic_independence_bounds
