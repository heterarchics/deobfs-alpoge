import Mathlib
import Proofs.analytic_local_solutions

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

private lemma continuous_on_polynomial_eval_composition {d : Type} (R : Polynomial (MvPolynomial d ℂ))
    {D : Set (d → ℂ)} {δ : (d → ℂ) → ℂ} (hδ : ContinuousOn δ D) :
    ContinuousOn (fun w => eval_mod_p R w (δ w)) D := by
  have hsum : (fun w => eval_mod_p R w (δ w)) = fun w => ∑ i ∈ Finset.range (R.natDegree + 1),
      MvPolynomial.eval w (R.coeff i) * δ w ^ i := by
    funext w
    simp only [eval_mod_p, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [hsum]
  exact continuousOn_finsetSum _ fun i _ =>
    (MvPolynomial.continuous_eval _).continuousOn.mul (hδ.pow i)

private lemma analytic_identity_on_open_preconnected {d : Type} [Fintype d] (D : Set (d → ℂ)) (δ : (d → ℂ) → ℂ)
    (a : ℂ → d → ℂ) (u0 : ℂ) (hD : IsOpen D) (hc : IsPreconnected D)
    (han : AnalyticOnNhd ℂ δ D) (hN : algebraic_dependence_identity D δ) (hind : generic_point_condition_symmetric_matrix_foundation u0 a)
    (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ᶠ u in 𝓝 u0, a u ∈ D ∧ δ (a u) = 0) : ∀ w ∈ D, δ w = 0 := by
  obtain ⟨P, hP0, hP⟩ := hN
  obtain ⟨R, hPR, hR⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP0 0
  rw [map_zero, sub_zero, Polynomial.X_dvd_iff] at hR
  generalize P.rootMultiplicity 0 = e at hPR
  have hsplit : ∀ w ∈ D, δ w ^ e * eval_mod_p R w (δ w) = 0 := by
    intro w hw
    have hw' := hP w hw
    rw [hPR] at hw'
    simpa [eval_mod_p, Polynomial.map_mul, Polynomial.map_pow] using hw'
  by_contra kernel_nonzero
  have hg : ∀ z ∈ D, eval_mod_p R z (δ z) = 0 := by
    intro z h_fixed_point
    have delta_neighborhood : ∃ᶠ w in 𝓝 z, δ w ≠ 0 := by
      intro homogeneous_form_eval_diophantine_approximation_main_2
      apply kernel_nonzero
      intro w hw
      have delta_eventually_zero : δ =ᶠ[𝓝 z] 0 := homogeneous_form_eval_diophantine_approximation_main_2.mono fun x hx => by simpa using hx
      simpa using han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc h_fixed_point delta_eventually_zero hw
    by_contra h_cond
    have hcont : ContinuousAt (fun w => eval_mod_p R w (δ w)) z :=
      (continuous_on_polynomial_eval_composition R han.continuousOn).continuousAt (hD.mem_nhds h_fixed_point)
    obtain ⟨w, ⟨pair_component, h_approx_bound_19⟩, h_witness_67⟩ :=
      ((delta_neighborhood.and_eventually (hcont.eventually_ne h_cond)).and_eventually (hD.mem_nhds h_fixed_point)).exists
    exact h_approx_bound_19 ((mul_eq_zero.mp (hsplit w h_witness_67)).resolve_left (pow_ne_zero _ pair_component))
  apply hR
  apply hind
  filter_upwards [house_zero_eq_zero_house_function_and_theta_polynomials] with u hu
  have hgu := hg (a u) hu.1
  rwa [hu.2, eval_mod_p, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at hgu

private lemma analytic_at_polynomial_eval_symmetric_matrix_foundation {d : Type} [Fintype d] {a : ℂ → d → ℂ} {z : ℂ}
    (ha : AnalyticAt ℂ a z) (P : MvPolynomial d ℂ) :
    AnalyticAt ℂ (fun w => MvPolynomial.eval (a w) P) z := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (((ContinuousLinearMap.proj i : (d → ℂ) →L[ℂ] ℂ).analyticAt _).comp ha)

theorem filter_dim_main_theorem : height_bound_implications := by
  intro d _
  refine ⟨fun D δ a u0 hD hc han hN hind house_zero_eq_zero_house_function_and_theta_polynomials => analytic_identity_on_open_preconnected D δ a u0 hD hc han hN hind house_zero_eq_zero_house_function_and_theta_polynomials,
    ?_⟩
  intro Δ a hΔ ha hI u hu P hP
  apply hI
  intro w hw
  have hA : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (a v) P) Δ :=
    fun v boolean_component_weight => analytic_at_polynomial_eval_symmetric_matrix_foundation (ha v boolean_component_weight) P
  simpa using hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΔ hu hP hw

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
