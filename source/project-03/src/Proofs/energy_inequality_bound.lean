module

public import Proofs.jordan_block_gauss_sum
import Proofs.projective_line_matrices_2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem integral_data.quadratic_integral_bound (P : integral_data p M) : ∀ᶠ n : ℕ in atTop,
    ((n + 2).choose 2 : ℕ) * M.top_val - (n + 1) * (linear_function_of_x P.c.z P.c.R + ∑ j, ∑ a, linear_function_of_x (P.z j a) P.c.R) -
      p * (quadratic_expression_probabilistic_independence_bounds P.c.z P.c.R + ∑ j, ∑ a, quadratic_expression_probabilistic_independence_bounds (P.z j a) P.c.R) +
      (∑ j, quadratic_expression_probabilistic_independence_bounds (P.eval_fiber_at_infinity j) ((p + 1) * P.c.R) + ∑ a, ∑ b, quadratic_expression_probabilistic_independence_bounds (P.eval_linear_fiber_at_infinity a b) ((p + 1) * P.c.R)) ≤
    finite_strict_complete_distance.log_cubed_bound (P.E n) := by
  let z : projective_line_submodule_rank.main_theorems_and_valuation_conditions p → M.F := fun l => l.elim P.c.z fun x => P.z x.1 x.2
  have hz : ∀ l, is_step_function_matrix_step_filtration_foundations (z l) P.c.R := fun l => by
    cases l with
    | none => exact P.c.int
    | some x => exact P.int x.1 x.2
  have star : ∀ j, (lift_along_embedding p fun t => z (projective_line_submodule_rank.param_to_point (.inl j) t)) = lift_fiber_function P.c.z P.z j := fun j =>
    congrArg (lift_along_embedding p) (funext fun t => by induction t using OnePoint.rec <;> rfl)
  have off : ∀ a b, (lift_along_embedding p fun t => z (projective_line_submodule_rank.param_to_point (.inr (a, b)) t)) = lift_linear_fiber_function P.z a b := fun a b =>
    congrArg (lift_along_embedding p) (funext fun t => by induction t using OnePoint.rec <;> rfl)
  filter_upwards [projective_line_submodule_rank.quadratic_integral_bound hz] with n hn
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type, iInf_option, iInf_prod, star, off] at hn
  exact hn
end entropy_decomposition_determinant.probabilistic_independence_bounds
