import Mathlib
import Proofs.analytic_matrix_cocycle
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses
open Filter Topology

theorem analytic_local_inverse_via_linear_equiv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : E → F) (a : E) (e : E ≃L[ℂ] F) (hf : AnalyticAt ℂ f a)
    (hd : fderiv ℂ f a = (e : E →L[ℂ] F)) :
    ∃ ψ : F → E, AnalyticAt ℂ ψ (f a) ∧ (∀ᶠ y in 𝓝 a, ψ (f y) = y) ∧
      ∀ᶠ z in 𝓝 (f a), f (ψ z) = z := by
  have hs : HasStrictFDerivAt f (e : E →L[ℂ] F) a := hd ▸ hf.hasStrictFDerivAt
  obtain ⟨p, hp⟩ := hf
  refine ⟨hs.localInverse f e a, ?_, hs.eventually_left_inverse, hs.eventually_right_inverse⟩
  have h1 : p 1 = (continuousMultilinearCurryFin1 ℂ E F).symm e := by
    rw [← hd, hp.fderiv_eq]; simp
  exact ⟨_, (hs.toOpenPartialHomeomorph f).hasFPowerSeriesAt_symm
    hs.mem_toOpenPartialHomeomorph_source hp h1⟩

theorem analytic_local_inverse_finite_dim {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (f : E → E) (a : E) (hf : AnalyticAt ℂ f a) (hi : Function.Injective (fderiv ℂ f a)) :
    ∃ ψ : E → E, AnalyticAt ℂ ψ (f a) ∧ (∀ᶠ y in 𝓝 a, ψ (f y) = y) ∧
      ∀ᶠ z in 𝓝 (f a), f (ψ z) = z := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℂ E
  let e : E ≃L[ℂ] E :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℂ f a : E →ₗ[ℂ] E) hi).toContinuousLinearEquiv
  exact analytic_local_inverse_via_linear_equiv f a e hf (by ext x; rfl)

theorem analytic_inverse_function_theorem_symmetric_matrix_foundation_2 : analytic_inverse_function_theorem_symmetric_matrix_foundation_3 := by
  intro κ _ φ v hφ hi
  exact analytic_local_inverse_finite_dim φ v hφ hi

theorem mv_polynomial_is_analytic_symmetric_matrix_foundation {d : Type} [Fintype d] (c : MvPolynomial d ℂ) (w : d → ℂ) :
    AnalyticAt ℂ (fun w : d → ℂ => MvPolynomial.eval w c) w := by
  induction c using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    have hi : AnalyticAt ℂ (fun w : d → ℂ => w i) w :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : d => ℂ) i).analyticAt w
    simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul hi

theorem polynomial_of_mv_polynomial_is_analytic {d : Type} [Fintype d] (P : Polynomial (MvPolynomial d ℂ)) (q : (d → ℂ) × ℂ) :
    AnalyticAt ℂ (fun q : (d → ℂ) × ℂ => eval_mod_p P q.1 q.2) q := by
  have h : (fun q : (d → ℂ) × ℂ => eval_mod_p P q.1 q.2) = fun q =>
      ∑ i ∈ Finset.range (P.natDegree + 1), MvPolynomial.eval q.1 (P.coeff i) * q.2 ^ i := by
    funext q
    simp only [eval_mod_p, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [h]
  have := Finset.analyticAt_sum (𝕜 := ℂ) (c := q) (Finset.range (P.natDegree + 1))
    (f := fun i (q : (d → ℂ) × ℂ) => MvPolynomial.eval q.1 (P.coeff i) * q.2 ^ i)
    (fun i _ => ((mv_polynomial_is_analytic_symmetric_matrix_foundation (P.coeff i) q.1).comp analyticAt_fst).mul (analyticAt_snd.pow i))
  convert this using 1
  funext q
  simp [Finset.sum_apply]

theorem axiom_approximation_compatibility_holds : eigenvalue_bound_set := by
  intro d _ P w_is_grade_zero y0_in_domain_X h0 h1
  have h_analytic_nearby := polynomial_of_mv_polynomial_is_analytic P
  have analytic_at_eval_mod_p : AnalyticAt ℂ (fun q : (d → ℂ) × ℂ => (q.1, eval_mod_p P q.1 q.2)) (w_is_grade_zero, y0_in_domain_X) :=
    analyticAt_fst.prod (h_analytic_nearby _)
  have hL := (h_analytic_nearby (w_is_grade_zero, y0_in_domain_X)).differentiableAt.hasFDerivAt
  have h_nat_degree_le_2 := (hasFDerivAt_fst (𝕜 := ℂ) (p := (w_is_grade_zero, y0_in_domain_X))).prodMk hL
  have hcomp : (fderiv ℂ (fun q : (d → ℂ) × ℂ => eval_mod_p P q.1 q.2) (w_is_grade_zero, y0_in_domain_X)).comp
      (ContinuousLinearMap.inr ℂ (d → ℂ) ℂ) =
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (eval_mod_p (Polynomial.derivative P) w_is_grade_zero y0_in_domain_X) := by
    have A := hL.comp y0_in_domain_X (hasFDerivAt_prodMk_right w_is_grade_zero y0_in_domain_X)
    have B := ((Polynomial.map (MvPolynomial.eval w_is_grade_zero) P).hasDerivAt y0_in_domain_X).hasFDerivAt
    refine A.unique ?_
    have e1 : ((fun q : (d → ℂ) × ℂ => eval_mod_p P q.1 q.2) ∘ fun y : ℂ => (w_is_grade_zero, y)) =
        fun y => (Polynomial.map (MvPolynomial.eval w_is_grade_zero) P).eval y := by
      funext y; rfl
    have e2 : eval_mod_p (Polynomial.derivative P) w_is_grade_zero y0_in_domain_X =
        (Polynomial.map (MvPolynomial.eval w_is_grade_zero) P).derivative.eval y0_in_domain_X := by
      simp only [eval_mod_p, Polynomial.derivative_map]
    rw [e1, e2]
    exact B
  have hinj : Function.Injective
      (fderiv ℂ (fun q : (d → ℂ) × ℂ => (q.1, eval_mod_p P q.1 q.2)) (w_is_grade_zero, y0_in_domain_X)) := by
    rw [h_nat_degree_le_2.fderiv, injective_iff_map_eq_zero]
    intro v boolean_component_weight
    have hv1 : v.1 = 0 := congrArg Prod.fst boolean_component_weight
    have global_presentation_existence_conjecture_trivial : (fderiv ℂ (fun q : (d → ℂ) × ℂ => eval_mod_p P q.1 q.2) (w_is_grade_zero, y0_in_domain_X)) v = 0 :=
      congrArg Prod.snd boolean_component_weight
    have hv' : v = (0, v.2) := Prod.ext hv1 rfl
    have h3 := congrArg (fun L : ℂ →L[ℂ] ℂ => L v.2) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, smul_eq_mul] at h3
    rw [← hv', global_presentation_existence_conjecture_trivial] at h3
    have h4 : v.2 = 0 := by
      rcases mul_eq_zero.1 h3.symm with h | h
      · exact h
      · exact absurd h h1
    exact Prod.ext hv1 h4
  obtain ⟨ψ, h_psi, hleft, hright⟩ := analytic_local_inverse_finite_dim _ (w_is_grade_zero, y0_in_domain_X) analytic_at_eval_mod_p hinj
  have phi_zero : ((w_is_grade_zero, (0 : ℂ)) : (d → ℂ) × ℂ) =
      (fun q : (d → ℂ) × ℂ => (q.1, eval_mod_p P q.1 q.2)) (w_is_grade_zero, y0_in_domain_X) := by
    simp [h0]
  have h_analytic_at_4 : AnalyticAt ℂ ψ (w_is_grade_zero, 0) := by rw [phi_zero]; exact h_psi
  have eventually_eval_fixes : ∀ᶠ z in 𝓝 ((w_is_grade_zero, 0) : (d → ℂ) × ℂ), ((ψ z).1, eval_mod_p P (ψ z).1 (ψ z).2) = z := by
    rw [phi_zero]; exact hright
  have h_next_component : AnalyticAt ℂ (fun w : d → ℂ => ((w, (0 : ℂ)) : (d → ℂ) × ℂ)) w_is_grade_zero :=
    analyticAt_id.prod analyticAt_const
  refine ⟨fun w => (ψ (w, 0)).2, analyticAt_snd.comp (h_analytic_at_4.comp_of_eq h_next_component rfl), ?_, ?_, ?_⟩
  · have h_val_bound_10 : ψ (w_is_grade_zero, 0) = (w_is_grade_zero, y0_in_domain_X) := by
      rw [phi_zero]; exact hleft.self_of_nhds
    show (ψ (w_is_grade_zero, 0)).2 = y0_in_domain_X
    rw [h_val_bound_10]
  · have ht : Tendsto (fun w : d → ℂ => ((w, (0 : ℂ)) : (d → ℂ) × ℂ)) (𝓝 w_is_grade_zero) (𝓝 (w_is_grade_zero, 0)) :=
      h_next_component.continuousAt.tendsto
    filter_upwards [ht.eventually eventually_eval_fixes] with w hw
    have hw1 : (ψ (w, 0)).1 = w := congrArg Prod.fst hw
    have exists_lift_with_decomposition : eval_mod_p P (ψ (w, 0)).1 (ψ (w, 0)).2 = 0 := congrArg Prod.snd hw
    rw [hw1] at exists_lift_with_decomposition
    exact exists_lift_with_decomposition
  · filter_upwards [hleft] with q hq h_pow_bound_3
    have hq' : ψ (q.1, 0) = q := by rw [← h_pow_bound_3]; exact hq
    exact (congrArg Prod.snd hq').symm

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
