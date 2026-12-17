module

public import Proofs.jordan_block_gauss_sum
import Proofs.weight_determinant_bound

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem integral_data.height_bound_one_point (P : integral_data p M) (j : OnePoint (ZMod p)) : is_step_function_matrix_step_filtration_foundations (P.H j) ((p + 1) * P.c.R) :=
  step_filtration_projection.height_bound_one_point P j
theorem integral_data.height_bound_probabilistic_independence_bounds (P : integral_data p M) : is_step_function_matrix_step_filtration_foundations P.V_sum ((p ^ 2 + 3 * p + 1) * P.c.R) :=
  ((step_filtration_projection.stepped_point_is_nonzero P).box (P.c.pair_snd_has_int_bound.smul p)).mono (le_of_eq (by ring))
theorem integral_data.height_recurrence_bound (P : integral_data p M) (n : ℕ) : finite_strict_complete_distance.log_cubed_bound (P.E (n + 1)) ≤ finite_strict_complete_distance.log_cubed_bound (P.E n) +
    ∑ i ∈ Finset.range (n + 2), finite_strict_complete_distance.log_cubed_bound (P.V_sum.step ((p ^ 2 + p + 1) * P.c.R - i)) :=
  (step_filtration_projection.eval_P_E_n_bound P (n + 1)).trans (add_le_add (step_filtration_projection.eval_le_degree_n_plus_one P) le_rfl)
theorem integral_data.zmod_truncate (P : integral_data p M) : ∀ᶠ n : ℕ in atTop, finite_strict_complete_distance.log_cubed_bound (P.E n) ≤
    ((n + 2).choose 2 : ℕ) * M.top_val - (n + 1) * linear_function_of_x P.V_sum ((p ^ 2 + p + 1) * P.c.R) +
      quadratic_expression_probabilistic_independence_bounds P.V_sum ((p ^ 2 + p + 1) * P.c.R) := by
  have sum : ∀ n, finite_strict_complete_distance.log_cubed_bound (P.E n) ≤ ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1),
      finite_strict_complete_distance.log_cubed_bound (P.V_sum.step ((p ^ 2 + p + 1) * P.c.R - i)) := fun n => by
    induction n with
    | zero => simpa [step_filtration_projection.weight_base_case, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation] using step_filtration_projection.eval_P_E_n_bound P 0
    | succ n ih => exact ((P.height_recurrence_bound n).trans (add_le_add ih le_rfl)).trans_eq (Finset.sum_range_succ _ _).symm
  filter_upwards [eventually_ge_atTop (2 * ((p ^ 2 + 3 * p + 1) * P.c.R))] with n hn
  exact (sum n).trans (matrix_step_filtration_foundations.step_filtration_projection.double_sum_bound_by_binomial P.height_bound_probabilistic_independence_bounds (s := 2 * p * P.c.R) (by push_cast; ring) hn)
end entropy_decomposition_determinant.probabilistic_independence_bounds
