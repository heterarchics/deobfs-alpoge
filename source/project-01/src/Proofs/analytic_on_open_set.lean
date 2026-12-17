import Proofs.viscosity_solution_equiv
import Proofs.multivariate_cauchy_formula
import Proofs.torus_parametrization
import Proofs.mean_value_inequality
import Proofs.complex_analysis_estimates

open MeasureTheory Metric Set Filter Topology

namespace bounded_height_framework_2.main_multivariable_approximation

open smooth_approximation_tools_2.cauchy_integral_torus in
private theorem differentiable_on_implies_analytic_on_nhd_main_multivariable_approximation {n : ℕ} {Ω : Set (complex_vector_main_multivariable_approximation n)} (sym_implies : IsOpen Ω)
    {f : complex_vector_main_multivariable_approximation n → ℂ} (hf : DifferentiableOn ℂ f Ω) : AnalyticOnNhd ℂ f Ω := by
  intro y hy
  obtain ⟨R, hR, ball_mem⟩ := nhds_basis_closedBall.mem_iff.1 (sym_implies.mem_nhds hy)
  have hd := hf.mono ball_mem
  exact torus_parameterization_infrastructure.torus_integral_implies_analytic hR hd.continuousOn
    (fun z hz => multivariate_cauchy_integral.multivariate_cauchy_integral_formula hR hd hz) y (mem_ball_self hR)

open smooth_approximation_tools_2.cauchy_integral_torus in
theorem complex_analytic_domain_main_result : cauchy_integral_torus := by
  intro n Ω sym_implies
  refine ⟨fun h hh => ⟨differentiable_on_implies_analytic_on_nhd_main_multivariable_approximation sym_implies hh, fun y s hs hsub =>
    mean_value_inequalities.mean_value_inequality_fin_ball hs (hh.mono hsub)⟩,
    fun h hb => vitali_convergence.locally_uniform_holomorphic_subsequence sym_implies h hb⟩

end bounded_height_framework_2.main_multivariable_approximation
