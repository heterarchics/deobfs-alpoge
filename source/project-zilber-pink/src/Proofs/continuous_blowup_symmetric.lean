import Proofs.group_action_analytic_solution

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace almost_complex_lattice_automorphic.group_action_analytic_solution
open matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra.good_uniformization_hypotheses

private lemma continuous_on_preconnected_constant {d : Type} [IsEmpty d] {D : Set ℂ} (hD : IsPreconnected D)
    {ξ : ℂ → d → ℂ} {φ : ℂ → ℂ} (hφ : ContinuousOn φ D) (h : algebraic_dependence_symmetric_matrix_foundation D ξ φ) {w w' : ℂ}
    (hw : w ∈ D) (hw' : w' ∈ D) : φ w = φ w' := by
  obtain ⟨P, hP, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h
  let e : d → ℂ := isEmptyElim
  have hξ : ∀ v, ξ v = e := fun v => Subsingleton.elim _ _
  have hinj : Function.Injective (MvPolynomial.eval e : MvPolynomial d ℂ →+* ℂ) := by
    intro x y hxy
    rw [MvPolynomial.eq_C_of_isEmpty x, MvPolynomial.eq_C_of_isEmpty y] at hxy ⊢
    simpa using hxy
  have hq : P.map (MvPolynomial.eval e) ≠ 0 := by
    intro hq
    apply hP
    apply Polynomial.map_injective _ hinj
    simpa using hq
  have hmaps : Set.MapsTo φ D ((P.map (MvPolynomial.eval e)).roots.toFinset : Set ℂ) := by
    intro v boolean_component_weight
    have := homogeneous_form_eval_diophantine_approximation_main_2 v boolean_component_weight
    rw [eval_mod_p, hξ v] at this
    simpa [Polynomial.mem_roots hq] using this
  exact hD.constant_of_mapsTo (Set.Finite.isDiscrete (Finset.finite_toSet _)) hφ hmaps hw hw'

theorem hypotheses_implies_blowup_symmetric_matrix_foundation : hypotheses_implies_blowup_group_action_analytic_solution := by
  intro n1 h_poincare symmetric_matrix_found finite_algebraic_independence_extraction_symmetric_matrix_founda g m _ U α C hα hnc
  classical
  obtain ⟨r, hr, h_witness_1⟩ := hα.exists_ball_analyticOnNhd
  obtain ⟨ε, hε, h_thickening_subset⟩ := Metric.mem_nhds_iff.1
    (hα.continuousAt.preimage_mem_nhds (C.isOpen.mem_nhds C.mem))
  set ρ := min r ε
  have hρ : 0 < ρ := lt_min hr hε
  set D : Set ℂ := ball 0 ρ
  have h_derivative_alpha : AnalyticOnNhd ℂ α D := h_witness_1.mono (ball_subset_ball (min_le_left _ _))
  have h_intro_43 : Set.MapsTo α D C.W := fun u hu => h_thickening_subset (ball_subset_ball (min_le_right _ _) hu)
  have d_def_2 : IsOpen D := isOpen_ball
  have is_preconnected_2 : IsPreconnected D := (convex_ball 0 ρ).isPreconnected
  have bind_in_domain : (0 : ℂ) ∈ D := mem_ball_self hρ
  have h_d_nonempty : D.Nonempty := ⟨0, bind_in_domain⟩
  have hxW : ∀ j, AnalyticOnNhd ℂ (fun v => U.x v j) C.W := fun j =>
    (analyticOnNhd_pi_iff.1 (U.analytic.mono C.sub)) j
  have h_alpha_eq_p : ∀ p, AnalyticOnNhd ℂ (fun u => α u p) D := fun p => analyticOnNhd_pi_iff.1 h_derivative_alpha p
  have h_x_exists_2 : ∀ j, AnalyticOnNhd ℂ (fun u => U.x (α u) j) D := fun j => (hxW j).comp h_derivative_alpha h_intro_43
  let F : ℂ → finset_inr_univ g ⊕ finset_inr_univ g → ℂ := fun u => Sum.elim (α u) (fun p => U.x (α u) (C.f p))
  have hF : ∀ i, AnalyticOnNhd ℂ (fun u => F u i) D := by
    rintro (p | p)
    · exact h_alpha_eq_p p
    · exact h_x_exists_2 (C.f p)
  let quasi_regular_sequence : ℂ → topologically_generates g × topologically_generates g → ℂ := fun u e => C.G (α u) e.1 e.2
  have hGf : ∀ e, AnalyticOnNhd ℂ (fun u => quasi_regular_sequence u e) D := by
    intro e u hu
    have hW := h_intro_43 hu
    have hμ : AnalyticAt ℂ (fun u => (C.μ (α u))⁻¹) u :=
      ((C.analytic_on_nhd_2 _ hW).comp (h_derivative_alpha u hu)).inv (C.ne _ hW).1
    have hG : AnalyticAt ℂ (fun u => C.tower_fixed_subgroup (α u) e.1 e.2) u :=
      (C.matrix_analytic e.1 e.2 _ (C.sub hW)).comp (h_derivative_alpha u hu)
    have h_sum_elim_eq : (fun u => quasi_regular_sequence u e) = fun u => (C.μ (α u))⁻¹ * C.tower_fixed_subgroup (α u) e.1 e.2 := by
      funext u
      simp [quasi_regular_sequence, analytic_connection_data.G]
    rw [h_sum_elim_eq]
    exact hμ.mul hG
  obtain ⟨s, s_in_extend, h_indep_12⟩ := (finite_algebraic_independence_extraction_symmetric_matrix_founda ℂ (finset_inr_univ g ⊕ finset_inr_univ g) D F).1 h_d_nonempty
  have hFs : AnalyticOnNhd ℂ (fun u (i : s) => F u i.1) D :=
    analyticOnNhd_pi_iff.2 fun i => hF i.1
  have kernel_nonzero : Nonempty s := by
    rcases s.eq_empty_or_nonempty with h | h
    · exfalso
      subst h
      apply hnc
      filter_upwards [d_def_2.mem_nhds bind_in_domain] with u hu
      funext p
      exact continuous_on_preconnected_constant is_preconnected_2 (h_alpha_eq_p p).continuousOn (h_indep_12 (.inl p)) hu bind_in_domain
    · exact h.to_subtype
  obtain ⟨t, alg_indep_2, h_is_algebraic_8⟩ := (finite_algebraic_independence_extraction_symmetric_matrix_founda ℂ (topologically_generates g × topologically_generates g) D quasi_regular_sequence).2 s (fun u (i : s) => F u i.1) s_in_extend
  refine ⟨s, t, ρ, fun u => Sum.elim (fun i : s => F u i.1) (fun i : t => quasi_regular_sequence u i.1),
    ⟨hρ, h_derivative_alpha, h_intro_43, ?_, alg_indep_2, kernel_nonzero, fun p => h_indep_12 (.inl p), ?_, fun i j => h_is_algebraic_8 (i, j)⟩,
    (n1 s).2 D _ is_preconnected_2 hFs s_in_extend 0 bind_in_domain⟩
  · refine analyticOnNhd_pi_iff.2 ?_
    rintro (i | i)
    · exact hF i.1
    · exact hGf i.1
  · intro j
    obtain ⟨R, ⟨v0, ⟨u0, hu0, rfl⟩, r_nonneg⟩, hR⟩ :=
      h_poincare (finset_inr_univ g) C.W (α '' D) (fun v p => U.x v (C.f p)) (fun v => U.x v j) C.isOpen
        (analyticOnNhd_pi_iff.2 fun p => hxW (C.f p)) C.p_adic_lift_bound (hxW j).continuousOn (C.etale_nonvanishing_coefficient j)
        (Set.image_subset_iff.2 h_intro_43) (h_d_nonempty.image α)
    exact symmetric_matrix_found ℂ s (finset_inr_univ g) D (fun u (i : s) => F u i.1) (fun u p => U.x (α u) (C.f p))
      (fun u => U.x (α u) j) R d_def_2 is_preconnected_2 (fun i => hF i.1)
      (fun k => ⟨hF (.inr k), h_indep_12 (.inr k)⟩) ⟨u0, hu0, r_nonneg⟩
      (fun u hu => hR (α u) ⟨u, hu, rfl⟩)

end almost_complex_lattice_automorphic.group_action_analytic_solution
