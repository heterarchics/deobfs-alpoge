import Proofs.polynomial_growth_analyticity

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

theorem liouville_condition_assertion : liouville_implication_chain := by
  intro k _ rem n m Δ f C hΔ hf hC
  have hd := nonvanishing_dense hΔ
  have hS : {ξ ∈ (univ : Set (complex_vector_main_multivariable_approximation n)) | MvPolynomial.eval ξ Δ ≠ 0} = {ξ | MvPolynomial.eval ξ Δ ≠ 0} := by simp
  have hw : Continuous fun ξ : complex_vector_main_multivariable_approximation n => C * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ m :=
    continuous_const.mul ((continuous_const.add squared_norm_continuous_on_complex_vectors).pow m)
  obtain ⟨g, hg, hgf⟩ := rem n univ (fun ξ => MvPolynomial.eval ξ Δ) f isOpen_univ
    (multivariate_polynomial_differentiable Δ).differentiableOn (by rw [hS, hd.closure_eq]) (by rwa [hS]) (by
      intro ξ _
      obtain ⟨b, hb⟩ := (isCompact_closedBall ξ 1).bddAbove_image hw.continuousOn
      refine ⟨1, one_pos, ?_⟩
      rw [hS]
      calc ∫⁻ z in ball ξ 1 ∩ {ξ | MvPolynomial.eval ξ Δ ≠ 0}, ‖f z‖ₑ ^ 2
          ≤ ∫⁻ _ in ball ξ 1 ∩ {ξ | MvPolynomial.eval ξ Δ ≠ 0}, ENNReal.ofReal b := by
            refine setLIntegral_mono' (isOpen_ball.inter (mv_polynomial_nonzero_set_open Δ)).measurableSet fun z hz => ?_
            rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
            exact ENNReal.ofReal_le_ofReal ((hC z hz.2).trans (hb ⟨z, ball_subset_closedBall hz.1, rfl⟩))
        _ < ⊤ := by
            rw [setLIntegral_const]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top))
  rw [hS] at hgf
  have hb : ∀ ξ, ‖g ξ‖ ^ 2 ≤ C * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ m := fun ξ =>
    closure_minimal (t := {ξ | ‖g ξ‖ ^ 2 ≤ C * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ m})
      (fun z hz => (congrArg (‖·‖ ^ 2) (hgf hz)).trans_le (hC z hz))
      (isClosed_le ((differentiableOn_univ.1 hg).continuous.norm.pow 2) hw) (hd ξ)
  obtain ⟨Q, hQ, h_last_hyp⟩ := polynomial_growth_implies_polynomial.analytic_polynomial_growth_implies_polynomial (k.complex_analytic_subalgebra_discriminant_fiber_algebra n univ isOpen_univ |>.1 g hg).1 hb
  exact ⟨Q, hQ, fun ξ hξ => (hgf hξ).symm.trans (h_last_hyp ξ)⟩

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
