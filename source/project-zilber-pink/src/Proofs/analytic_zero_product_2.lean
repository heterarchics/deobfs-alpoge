import Proofs.group_action_analytic_solution
set_option autoImplicit false

namespace almost_complex_lattice_automorphic.group_action_analytic_solution
open matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra.good_uniformization_hypotheses

open Filter Topology

theorem identity_principle_implies_analytic_zero_product : main_implication_symmetric_matrix_foundation := by
  intro hC g d e _ _ h S Γ hS hpre F F' hF
  rcases S.eq_empty_or_nonempty with hE | ⟨p0, hp0⟩
  · left
    intro p hp
    simp [hE] at hp
  obtain ⟨r, hr, 𝓑, -, h_cover_7, hcov⟩ := hS.loc p0.1 (hS.mem p0 hp0).1
  have hw0 : p0.1 ∈ Metric.ball p0.1 r := Metric.mem_ball_self hr
  obtain ⟨-, -, σ, h_sigma_4, -⟩ := hcov p0 hp0 hw0
  obtain ⟨witness_mem, hmem⟩ := h_cover_7 σ h_sigma_4
  have h_ball_open : IsOpen (Metric.ball p0.1 r) := Metric.isOpen_ball
  have hcomp : ∀ G : full_point g d e → ℂ, (∀ p ∈ S, AnalyticAt ℂ G p) →
      AnalyticOnNhd ℂ (fun w => G (w, σ w)) (Metric.ball p0.1 r) := fun G hG w hw =>
    AnalyticAt.comp (f := fun x => (x, σ x)) (hG _ (hmem w hw)) (analyticAt_id.prod (witness_mem w hw))
  have lift_to_QD : ∀ G : full_point g d e → ℂ, (∀ p ∈ S, AnalyticAt ℂ G p) →
      (∀ w ∈ Metric.ball p0.1 r, G (w, σ w) = 0) → ∀ p ∈ S, G p = 0 := by
    intro G hG h0
    refine hC g d e h S Γ hS hpre G (fun p hp => (hG p hp).restrictScalars)
      ⟨p0.1, σ, (witness_mem _ hw0).continuousAt, ?_⟩
    filter_upwards [h_ball_open.mem_nhds hw0] with w hw
    exact ⟨hmem w hw, h0 w hw⟩
  by_cases h1 : ∀ w ∈ Metric.ball p0.1 r, F (w, σ w) = 0
  · exact Or.inl (lift_to_QD F (fun p hp => (hF p hp).1) h1)
  · right
    push Not at h1
    obtain ⟨w_of_EE_identity, hw1, kernel_nonzero⟩ := h1
    have homogeneous_form_eval_diophantine_approximation_main_2 : (fun w => F' (w, σ w)) =ᶠ[𝓝 w_of_EE_identity] 0 := by
      filter_upwards [(hcomp F (fun p hp => (hF p hp).1) w_of_EE_identity hw1).continuousAt.eventually_ne kernel_nonzero,
        h_ball_open.mem_nhds hw1] with w hw hwB
      exact (mul_eq_zero.1 (hF _ (hmem w hwB)).2.2).resolve_left hw
    exact lift_to_QD F' (fun p hp => (hF p hp).2.1) fun w hw =>
      (hcomp F' fun p hp => (hF p hp).2.1).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected hw1 homogeneous_form_eval_diophantine_approximation_main_2 hw

end almost_complex_lattice_automorphic.group_action_analytic_solution
