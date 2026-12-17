import Proofs.weighted_approximation_bounds_3
import Proofs.analytic_exponent_bounds
set_option autoImplicit false

open Metric Filter Topology bounded_height_framework_2.main_multivariable_approximation

namespace ideal_saturation_main_theorems

theorem implication_chain_ideal_saturation_main_theorems_4 : full_assumptions_bundle_extended → multivariate_ideal_membership → second_order_local_max_bound → measure_comparison_inequality := fun z _ T p => by
  refine ⟨_, fun v w₀ r K B Δ poly_f hK delta_ne_zero ratio_le_sum_cross => circle_average_analytic_exponent.index_type_constructor poly_f hK delta_ne_zero ratio_le_sum_cross fun G germ_at_zero hG u hu => ?_⟩
  have c : ∀ y ∈ ball w₀ r, ContinuousAt (fun y => Real.log (G y)) y := fun y hy => (hG y hy).1.log (germ_at_zero y).ne'
  have wt : usc_locally_bounded_below (ball w₀ r) fun y => Real.log (G y) :=
    ⟨ContinuousOn.upperSemicontinuousOn fun y hy => (c y hy).continuousWithinAt, fun y hy =>
      ⟨Real.log (G y) - 1, (c y hy).eventually (le_mem_nhds (sub_one_lt _))⟩⟩
  refine ((z.equiv_solution_concepts p _ _ isOpen_ball wt).1 fun y hy ψ hψ max_valuation v => ?_).2 w₀ u
    fun ζ hζ => circle_average_analytic_exponent.smul_ball_containment w₀ (mem_closedBall_zero_iff.1 hζ) hu
  refine T p _ ψ y v 0 (hψ.contDiffAt.of_le (WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))) max_valuation ?_
  simp only [Real.exp_log (germ_at_zero _)]
  exact (hG y hy).2 v

end ideal_saturation_main_theorems
