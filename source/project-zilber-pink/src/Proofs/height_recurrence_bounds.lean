module

public import Proofs.jordan_block_expansion
import Proofs.simplex_filtration_rank

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {p : ℕ}
  [Fact p.Prime] [Algebra (ZMod p) K]

theorem integral_data.pointwise_bound_at_one_point (P : integral_data p M) (j : OnePoint (ZMod p)) :
    is_step_function_matrix_step_filtration_foundations (P.H j) ((p + 1) * P.c.R) :=
  step_filtration_projection.pointwise_bound_at_one_point P j
theorem integral_data.global_bound_on (P : integral_data p M) : is_step_function_matrix_step_filtration_foundations P.mf_from_embedding_finsupp ((p ^ 2 + 3 * p + 1) * P.c.R) := by
  rw [show (p ^ 2 + 3 * p + 1) * P.c.R = (p + 1) * ((p + 1) * P.c.R) + p * P.c.R by ring]
  exact (step_filtration_projection.bound_at_infinity P).box (P.c.pair_snd_has_int_bound.smul p)
theorem integral_data.height_recurrence_bound (P : integral_data p M) (n : ℕ) : finite_strict_complete_distance.theta_log_map (P.E (n + 1)) ≤ finite_strict_complete_distance.theta_log_map (P.E n) +
    ∑ i ∈ Finset.range (n + 2), finite_strict_complete_distance.theta_log_map (P.mf_from_embedding_finsupp.step ((p ^ 2 + p + 1) * P.c.R - i)) :=
  (step_filtration_projection.energy_bound_decomposition_projective_line_weight_bounds P (n + 1)).trans (add_le_add (step_filtration_projection.rank_bound_succ_filtration P) le_rfl)
theorem integral_data.approximation_bound_with_error (P : integral_data p M) : ∀ᶠ n : ℕ in atTop, finite_strict_complete_distance.theta_log_map (P.E n) ≤
    ((n + 2).choose 2 : ℕ) * M.lift_sum_formula - (n + 1) * linear_function_of_x P.mf_from_embedding_finsupp ((p ^ 2 + p + 1) * P.c.R) +
      product_sum_exchange P.mf_from_embedding_finsupp ((p ^ 2 + p + 1) * P.c.R) := by
  refine eventually_atTop.2 ⟨_, fun n hn => le_trans ?_
    (matrix_step_filtration_foundations.step_filtration_projection.double_sum_step_rank_upper_bound P.global_bound_on (s := 2 * p * P.c.R) ?_ hn)⟩
  · clear hn
    induction n with
    | zero => simpa [step_filtration_projection.zero_one_is_bot, finite_strict_complete_distance.rank_bot_zero] using step_filtration_projection.energy_bound_decomposition_projective_line_weight_bounds P 0
    | succ n ih =>
      rw [Finset.sum_range_succ _ (n + 1)]
      exact (P.height_recurrence_bound n).trans (add_le_add ih le_rfl)
  · push_cast
    ring
end entropy_decomposition_determinant.probabilistic_independence_bounds
