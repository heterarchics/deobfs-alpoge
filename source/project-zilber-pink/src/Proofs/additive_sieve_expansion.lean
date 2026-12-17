module
public import Proofs.truncation_defect_lipschitz
public import Proofs.ceiling_ratio_bounds
public import Proofs.capped_ratio_index
public import Proofs.decay_rate_existence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem zmod_equidistribution_main.expansion_additive_combinatorics_sieve_4 (j : ℕ) {de e : ℝ} (hde : 0 < de) (he : 0 ≤ e) (quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one trans_basis_subset h_extended_model h_convex_comb_2 lL : ℝ) (i : ℕ) (μ : ℝ) :
    zmod_equidistribution_main.composite_approximation_weight j de e quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one trans_basis_subset h_extended_model h_convex_comb_2 lL i μ =
      max (min (4 * max (iterate_step_gap_bounds.fold_list (zmod_equidistribution_main.power_param quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one μ) e ((4 * j + 2) ^ 3) i - iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j) 0) 1 +
          min (20 / de * iterate_step_gap_bounds.fold_list (zmod_equidistribution_main.power_param trans_basis_subset h_extended_model μ) e ((4 * j + 2) ^ 3) i) 1 +
          min (20 / de * iterate_step_gap_bounds.fold_list (zmod_equidistribution_main.power_param h_convex_comb_2 lL μ) e ((4 * j + 2) ^ 3) i) 1 - 2) 0 := by
  unfold zmod_equidistribution_main.composite_approximation_weight
  set x := iterate_step_gap_bounds.fold_list (zmod_equidistribution_main.power_param quadruple_a_plus_eight_b_plus_five scaled_square_minus_linear_minus_one μ) e ((4 * j + 2) ^ 3) i - iterate_step_gap_bounds.fold_list 1 0 ((4 * j + 2) ^ 3) j with h_x_def
  set B := min (20 / de * iterate_step_gap_bounds.fold_list (zmod_equidistribution_main.power_param trans_basis_subset h_extended_model μ) e ((4 * j + 2) ^ 3) i) 1 with b_def
  set C := min (20 / de * iterate_step_gap_bounds.fold_list (zmod_equidistribution_main.power_param h_convex_comb_2 lL μ) e ((4 * j + 2) ^ 3) i) 1 with h_c_def_3
  have hB : B ≤ 1 := min_le_right _ _
  have hC : C ≤ 1 := min_le_right _ _
  rcases le_or_gt 0 x with hx | hx
  · rw [max_eq_left hx]
  · have h1 : min (4 * x) 1 ≤ 4 * x := min_le_left _ _
    have h2 : min (4 * max x 0) 1 ≤ 0 := by
      rw [max_eq_right hx.le]
      simp
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]

end additive_combinatorics_sieve
