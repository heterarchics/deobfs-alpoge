module
public import Proofs.periodic_auxiliary_bounds

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.period_pair_main_theorem

theorem cauchy_derivative_bound_period_pair_main_theorem_2 : cauchy_derivative_bound_period_pair_main_theorem_3 := by
  intro f R B k hR hf hB
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : DiffContOnCl ℂ f (Metric.ball 0 R) :=
    (hf.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
    fun z hz => hB z (Metric.sphere_subset_closedBall hz)

end valuation_height_bounds_4.main_result_and_hypothesis_chain.period_pair_main_theorem
