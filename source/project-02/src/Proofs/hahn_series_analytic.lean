import Proofs.subalgebra_extension_existence
import Proofs.hahn_series_convergence
import Proofs.laurent_series_deriv
import Proofs.analytic_nonvanishing_ball
import Proofs.integral_valuation_ring_membership

noncomputable section

open scoped LaurentSeries
open Metric Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.differential_operator_structure

open bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.laurent_series_analysis hahn_series_convergence
open smooth_approximation_tools_2.valuation_hahn_evaluation.analytic_evaluation_properties smooth_approximation_tools_2.valuation_hahn_evaluation.valuation_ring_integral_elements

private def hahn_series_eval_hom_conditional (s : ℂ) : convergent_hahn_series_subalgebra →ₐ[ℂ] ℂ :=
  if h : s ≠ 0 ∧ ‖s‖ < 1 then eval_sum_hom_to_A s h.1 h.2 else eval_sum_hom_to_A (1 / 2) (by norm_num) (by norm_num)

private lemma hahn_series_eval_matches_linear_map {s : ℂ} (hs : s ∈ ball (0 : ℂ) 1 \ {0}) (y : convergent_hahn_series_subalgebra) :
    hahn_series_eval_hom_conditional s y = ring_hom_from_pq y.1 s := by
  have h : s ≠ 0 ∧ ‖s‖ < 1 := ⟨hs.2, mem_ball_zero_iff.mp hs.1⟩
  simp [hahn_series_eval_hom_conditional, h.1, h.2, hahn_series_eval_alg_hom_apply]

theorem complex_analytic_subalgebra_exists : valuation_hahn_evaluation := by
  refine ⟨convergent_hahn_series_subalgebra, hahn_series_eval_hom_conditional, fun f hf => bounded_coefficients_implies_convergent f hf,
    fun f hf ⟨c, hc, hc0, hcf⟩ => integral_element_in_valuation_ring_valuation_ring_integral_elements_3 hf hc hc0 hcf, fun f => ?_⟩
  have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  refine ⟨fun s hs => ?_, ?_, fun rational_in_zmultiples_implies_zero => ?_, fun hneg => ?_⟩
  · rw [hahn_series_eval_matches_linear_map hs]
    exact (f.2 s hs.2 (mem_ball_zero_iff.mp hs.1)).of_norm.hasSum
  · refine ⟨⟨LaurentSeries.derivative ℂ f.1, fun s hs hs1 => laurent_series_differentiation.derivative_laurent_summable f.2 hs hs1⟩,
      rfl, fun s hs => ?_⟩
    rw [hahn_series_eval_matches_linear_map hs]
    have hd := laurent_series_differentiation.laurent_series_has_deriv_at f.2 hs.2 (mem_ball_zero_iff.mp hs.1)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hs] with t ht
    exact hahn_series_eval_matches_linear_map ht f
  · have kernel_nonzero : f.1 ≠ 0 := fun h => rational_in_zmultiples_implies_zero (Subtype.ext h)
    refine (zero_set_countable_analytic_evaluation_properties f.2 kernel_nonzero).mono ?_
    rintro s ⟨hs, hs0⟩
    refine ⟨hs, ?_⟩
    rw [← hahn_series_eval_matches_linear_map hs f]
    exact hs0
  · refine (differentiable_on_full_ball f.2 hneg).congr fun s hs => ?_
    by_cases h0 : s = 0
    · subst h0
      simp
    · rw [Function.update_of_ne h0, Function.update_of_ne h0]
      exact hahn_series_eval_matches_linear_map ⟨hs, h0⟩ f

end bounded_height_framework.height_bound_conjectures_2.differential_operator_structure
