import Proofs.group_action_analytic_solution
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace almost_complex_lattice_automorphic.group_action_analytic_solution
open matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra.good_uniformization_hypotheses

private lemma bezout_derivative_nonvanishing {d : Type} (P : Polynomial (MvPolynomial d ℂ))
    (h : MvPolynomial d ℂ) (sep : ∃ u v, u * P + v * Polynomial.derivative P = Polynomial.C h)
    (w : d → ℂ) (y : ℂ) (hw : MvPolynomial.eval w h ≠ 0) (hy : eval_mod_p P w y = 0) :
    eval_mod_p (Polynomial.derivative P) w y ≠ 0 := by
  obtain ⟨u, v, huv⟩ := sep
  have key := congrArg (fun R => eval_mod_p R w y) huv
  simp only [eval_mod_p, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C] at key hy ⊢
  rw [hy, mul_zero, zero_add] at key
  intro h0
  rw [h0, mul_zero] at key
  exact hw key.symm

theorem local_analytic_solution_from_hypotheses : local_solution_from_hypotheses := by
  intro valuation_compat_2 analytic_inverse_symmetric g m d e _ _ _ U Q w_is_grade_zero q0 h_solution_exists
  classical
  obtain ⟨hh, sym_implies, bounded_integral_power_and_root⟩ := h_solution_exists
  have homogeneous_poly_deriv_at_zero : ∀ j, eval_mod_p (Polynomial.derivative (Q.P j)) w_is_grade_zero (Sum.elim (U.x q0.1) q0.2 j) ≠ 0 :=
    fun j => bezout_derivative_nonvanishing _ _ (Q.sep j) w_is_grade_zero _ hh (bounded_integral_power_and_root j)
  choose y choose_bound h_choose_6 _ choose_result using fun j => valuation_compat_2 d (Q.P j) w_is_grade_zero _ (bounded_integral_power_and_root j) (homogeneous_poly_deriv_at_zero j)
  obtain ⟨f, hf⟩ := U.derivative_injectivity q0.1 sym_implies
  have h_analytic_at_12 : AnalyticAt ℂ U.x q0.1 := U.analytic q0.1 sym_implies
  have h_analytic_at_13 : AnalyticAt ℂ (fun v (p : finset_inr_univ g) => U.x v (f p)) q0.1 :=
    analyticAt_pi_iff.mpr fun p => analyticAt_pi_iff.mp h_analytic_at_12 (f p)
  obtain ⟨ψ, h_psi, hψφ, -⟩ := analytic_inverse_symmetric (finset_inr_univ g) (fun v p => U.x v (f p)) q0.1 h_analytic_at_13 hf
  have opaque_X_property_from_group_data : (fun w (p : finset_inr_univ g) => y (Sum.inl (f p)) w) w_is_grade_zero = fun p => U.x q0.1 (f p) := by
    funext p
    exact h_choose_6 (Sum.inl (f p))
  refine ⟨fun w => (ψ (fun p => y (Sum.inl (f p)) w), fun k => y (Sum.inr k) w), ?_, ?_, ?_⟩
  · refine AnalyticAt.prod (h_psi.comp_of_eq (analyticAt_pi_iff.mpr fun p => choose_bound _) opaque_X_property_from_group_data) ?_
    exact analyticAt_pi_iff.mpr fun k => choose_bound _
  · refine Prod.ext ?_ (funext fun k => h_choose_6 (Sum.inr k))
    show ψ ((fun w (p : finset_inr_univ g) => y (Sum.inl (f p)) w) w_is_grade_zero) = q0.1
    rw [opaque_X_property_from_group_data]
    exact hψφ.self_of_nhds
  · have hcont : ∀ j, ContinuousAt
        (fun p : (d → ℂ) × approximation_structure_probabilistic_independence_bounds g e => (p.1, Sum.elim (U.x p.2.1) p.2.2 j)) (w_is_grade_zero, q0) := by
      intro j
      refine continuousAt_fst.prodMk ?_
      cases j with
      | inl i =>
        exact ((analyticAt_pi_iff.mp h_analytic_at_12 i).continuousAt).comp (x := (w_is_grade_zero, q0))
          (f := fun p : (d → ℂ) × approximation_structure_probabilistic_independence_bounds g e => p.2.1) continuous_snd.fst.continuousAt
      | inr k =>
        exact ((continuous_apply k).comp continuous_snd.snd).continuousAt
    have hroots := Filter.eventually_all.2 fun j => Filter.Tendsto.eventually (hcont j) (choose_result j)
    have h_rk_apply := Filter.Tendsto.eventually (continuous_snd.fst.tendsto (w_is_grade_zero, q0)) hψφ
    filter_upwards [hroots, h_rk_apply] with p hp h_psi_eq hs
    have key : ∀ j, Sum.elim (U.x p.2.1) p.2.2 j = y j p.1 := fun j => hp j (hs.2.2 j)
    refine Prod.ext ?_ (funext fun k => key (Sum.inr k))
    calc p.2.1 = ψ (fun q => U.x p.2.1 (f q)) := h_psi_eq.symm
      _ = ψ (fun q => y (Sum.inl (f q)) p.1) := by
        congr 1
        funext q
        exact key (Sum.inl (f q))

end almost_complex_lattice_automorphic.group_action_analytic_solution
