module
public import Proofs.jordan_block_expansion
import Proofs.projective_line_zmod

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem integral_data.restrict_parameters_to_smaller_exponent (P : integral_data p M) : ∀ᶠ n : ℕ in atTop,
    ((n + 2).choose 2 : ℕ) * M.top_val - (n + 1) * (linear_function_of_x P.c.z P.c.R + ∑ j, ∑ a, linear_function_of_x (P.z j a) P.c.R) -
      p * (quadratic_expression_probabilistic_independence_bounds P.c.z P.c.R + ∑ j, ∑ a, quadratic_expression_probabilistic_independence_bounds (P.z j a) P.c.R) +
      (∑ j, quadratic_expression_probabilistic_independence_bounds (P.eval_fiber_at_infinity j) ((p + 1) * P.c.R) + ∑ a, ∑ b, quadratic_expression_probabilistic_independence_bounds (P.eval_linear_fiber_at_infinity a b) ((p + 1) * P.c.R)) ≤
    finite_strict_complete_distance.is_pow_of_succ (P.E n) := by
  let z : projective_line_submodule_rank.main_theorems_and_valuation_conditions p → M.F := fun l => l.elim P.c.z fun x => P.z x.1 x.2
  have hz : ∀ l, is_step_function_matrix_step_filtration_foundations (z l) P.c.R := fun l => by
    cases l <;> first | exact P.c.int | exact P.int _ _
  filter_upwards [projective_line_submodule_rank.restrict_parameters_to_smaller_exponent hz] with n hn
  refine (le_of_eq_of_le ?_ hn).trans_eq (congrArg _ ((iInf_option _).trans (congrArg _ iInf_prod)))
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine congrArg (_ + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
    (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_))
  all_goals refine congrArg₂ quadratic_expression_probabilistic_independence_bounds (congrArg (evaluate_at_onepoint _ · _ _) (congrArg (lift_along_embedding p) ?_)) rfl
  all_goals exact funext fun t => by cases t <;> rfl
end entropy_decomposition_determinant.probabilistic_independence_bounds
