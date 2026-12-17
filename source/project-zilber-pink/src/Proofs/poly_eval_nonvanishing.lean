import Proofs.group_action_analytic_solution

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace almost_complex_lattice_automorphic.group_action_analytic_solution
open matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra.good_uniformization_hypotheses

private lemma eval2_ring_hom_composition {d : Type} (P : Polynomial (MvPolynomial d ℂ)) (w : d → ℂ)
    (y : ℂ) : eval_mod_p P w y = Polynomial.eval₂RingHom (MvPolynomial.eval w) y P := by
  simp [eval_mod_p, Polynomial.eval_map]

private lemma eval_rename_inl_eq_eval {d1 d2 : Type} (P : Polynomial (MvPolynomial d1 ℂ))
    (w : d1 ⊕ d2 → ℂ) (y : ℂ) :
    eval_mod_p (P.map (MvPolynomial.rename Sum.inl).toRingHom) w y = eval_mod_p P (fun i => w (.inl i)) y := by
  simp only [eval_mod_p, Polynomial.map_map]
  congr 2
  exact RingHom.ext fun q => MvPolynomial.eval_rename _ _ _

private lemma analytic_on_inl_implies {E d1 d2 : Type} {D : Set E} {a : E → d1 ⊕ d2 → ℂ} {φ : E → ℂ}
    (h : algebraic_dependence_symmetric_matrix_foundation D (fun w i => a w (.inl i)) φ) : algebraic_dependence_symmetric_matrix_foundation D a φ := by
  obtain ⟨P, hP, hz⟩ := h
  refine ⟨P.map (MvPolynomial.rename Sum.inl).toRingHom, ?_, fun w hw => ?_⟩
  · exact (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective _ Sum.inl_injective)).2 hP
  · rw [eval_rename_inl_eq_eval]
    exact hz w hw

private lemma eval_zero_of_dvd_pow {d : Type} {P R : Polynomial (MvPolynomial d ℂ)} {n : ℕ}
    (hn : 0 < n) (hd : P ∣ R ^ n) {w : d → ℂ} {y : ℂ} (h : eval_mod_p P w y = 0) : eval_mod_p R w y = 0 := by
  rw [eval2_ring_hom_composition] at h ⊢
  have := map_dvd (Polynomial.eval₂RingHom (MvPolynomial.eval w) y) hd
  rw [h, map_pow, zero_dvd_iff] at this
  exact (pow_eq_zero_iff hn.ne').1 this

private lemma poly_family_nonzero {d ι : Type} (Q : bezout_coprime_data d ι) (j : ι) : Q.P j ≠ 0 := by
  intro h0
  have := Q.lc j
  rw [h0, Polynomial.leadingCoeff_zero, zero_dvd_iff] at this
  exact Q.ne this

private lemma derivative_eval_nonzero_symmetric_matrix_foundation {d ι : Type} (Q : bezout_coprime_data d ι) (j : ι) {w : d → ℂ} {y : ℂ}
    (hw : MvPolynomial.eval w Q.h ≠ 0) (hy : eval_mod_p (Q.P j) w y = 0) :
    eval_mod_p (Polynomial.derivative (Q.P j)) w y ≠ 0 := by
  obtain ⟨u, v, huv⟩ := Q.sep j
  intro h0
  apply hw
  rw [eval2_ring_hom_composition] at hy h0
  have := congrArg (Polynomial.eval₂RingHom (MvPolynomial.eval w) y) huv
  rw [map_add, map_mul, map_mul, hy, h0, mul_zero, mul_zero, add_zero] at this
  simpa using this.symm

private def bezout_coprime_data.comp {d ι κ : Type} (Q : bezout_coprime_data d ι) (f : κ → ι) : bezout_coprime_data d κ where
  P j := Q.P (f j)
  h := Q.h
  ne := Q.ne
  lc j := Q.lc (f j)
  sep j := Q.sep (f j)

private lemma exists_nonvanishing_eval_and_deriv {d : Type} [Fintype d] {ρ : ℝ} (hρ : 0 < ρ)
    {a : ℂ → d → ℂ} (ha : AnalyticOnNhd ℂ a (ball 0 ρ)) (hG : ∀ u ∈ ball (0 : ℂ) ρ, generic_point_condition_symmetric_matrix_foundation u a)
    {h : MvPolynomial d ℂ} (hh : h ≠ 0) (i0 : d) :
    ∃ u1 ∈ ball (0 : ℂ) ρ, MvPolynomial.eval (a u1) h ≠ 0 ∧ deriv (fun t => a t i0) u1 ≠ 0 := by
  obtain ⟨twisted_action_on_triple, hua, h_factor_nonzero⟩ : ∃ twisted_action_on_triple ∈ ball (0 : ℂ) ρ, MvPolynomial.eval (a twisted_action_on_triple) h ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hh (hG 0 (mem_ball_self hρ) h (Filter.mem_of_superset (ball_mem_nhds 0 hρ) hc))
  have hcont : ContinuousAt (fun u => MvPolynomial.eval (a u) h) twisted_action_on_triple :=
    (MvPolynomial.continuous_eval h).continuousAt.comp (ha twisted_action_on_triple hua).continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hcont.eventually_ne h_factor_nonzero).and (isOpen_ball.mem_nhds hua))
  by_contra hc
  push Not at hc
  have hconst : ∀ u ∈ ball twisted_action_on_triple r, a u i0 = a twisted_action_on_triple i0 := fun u hu =>
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball twisted_action_on_triple r).isPreconnected
      (fun v boolean_component_weight => ((analyticAt_pi_iff.1 (ha v (hball v boolean_component_weight).2)) i0).differentiableAt.differentiableWithinAt)
      (fun v boolean_component_weight => hc v (hball v boolean_component_weight).2 (hball v boolean_component_weight).1) hu (mem_ball_self hr)
  have h0 := hG twisted_action_on_triple hua (MvPolynomial.X i0 - MvPolynomial.C (a twisted_action_on_triple i0)) (by
    filter_upwards [ball_mem_nhds twisted_action_on_triple hr] with u hu
    simp [hconst u hu])
  have h1 := congrArg (MvPolynomial.eval fun _ => a twisted_action_on_triple i0 + 1) h0
  simp at h1

theorem main_result_71 : hypotheses_implies_blowup_nonempty := by
  intro valuation_compat_2 hN1 symmetric_matrix_foundation_4 g m d1 d2 _ _ _ U v1 C α ρ a hP
  let φ : finset_inr_univ g ⊕ (m ⊕ topologically_generates g × topologically_generates g) → ℂ → ℂ := fun j u =>
    Sum.elim (α u) (Sum.elim (U.x (α u)) fun e => C.G (α u) e.1 e.2) j
  have halg : ∀ j, algebraic_dependence_symmetric_matrix_foundation (ball 0 ρ) a (φ j) := by
    rintro (p | j | e)
    · exact analytic_on_inl_implies (hP.alg_dependence_2 p)
    · exact analytic_on_inl_implies (hP.etale_nonvanishing_coefficient j)
    · exact hP.algebraic_dependence_g e.1 e.2
  choose P hP0 hPz using halg
  obtain ⟨Q, hQ⟩ := symmetric_matrix_foundation_4 (d1 ⊕ d2) (finset_inr_univ g ⊕ (m ⊕ topologically_generates g × topologically_generates g)) P hP0
  choose n hn hdvd using hQ
  have hQz : ∀ j, ∀ u ∈ ball (0 : ℂ) ρ, eval_mod_p (Q.P j) (a u) (φ j u) = 0 := fun j u hu =>
    eval_zero_of_dvd_pow (hn j) (hdvd j) (hPz j u hu)
  have hG : ∀ u ∈ ball (0 : ℂ) ρ, generic_point_condition_symmetric_matrix_foundation u a :=
    (hN1 (d1 ⊕ d2)).2 _ a (convex_ball 0 ρ).isPreconnected hP.analytic_at_coefficient hP.ind
  obtain ⟨i0⟩ := hP.ne
  obtain ⟨u1, hu1, norm_le_one_2, moller_column_decomposition⟩ :=
    exists_nonvanishing_eval_and_deriv hP.pos hP.analytic_at_coefficient hG Q.ne (.inl i0)
  have bounded_integral_power_and_root : ∀ j, ∃ y : (d1 ⊕ d2 → ℂ) → ℂ, AnalyticAt ℂ y (a u1) ∧ y (a u1) = φ j u1 ∧
      (∀ᶠ w in 𝓝 (a u1), eval_mod_p (Q.P j) w (y w) = 0) ∧
      ∀ᶠ q in 𝓝 (a u1, φ j u1), eval_mod_p (Q.P j) q.1 q.2 = 0 → q.2 = y q.1 := fun j =>
    valuation_compat_2 (d1 ⊕ d2) (Q.P j) (a u1) (φ j u1) (hQz j u1 hu1)
      (derivative_eval_nonzero_symmetric_matrix_foundation Q j norm_le_one_2 (hQz j u1 hu1))
  choose y choose_bound _ hyz h_y_le_u_sq using bounded_integral_power_and_root
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ w in 𝓝 (a u1), MvPolynomial.eval w Q.h ≠ 0 ∧
      ∀ j, AnalyticAt ℂ (y j) w ∧ eval_mod_p (Q.P j) w (y j w) = 0 :=
    ((MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne norm_le_one_2).and
      (Filter.eventually_all.2 fun j => (choose_bound j).eventually_analyticAt.and (hyz j))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 homogeneous_form_eval_diophantine_approximation_main_2
  have hφc : ∀ j, ContinuousAt (φ j) u1 := by
    have h_continuous_at_3 : ContinuousAt α u1 := (hP.analytic_on_ball u1 hu1).continuousAt
    have hW : α u1 ∈ C.W := hP.mem hu1
    rintro (p | j | e)
    · exact (continuous_apply p).continuousAt.comp h_continuous_at_3
    · exact ((analyticAt_pi_iff.1 (U.analytic _ (C.sub hW))) j).continuousAt.comp h_continuous_at_3
    · have h_continuous_on_3 : ContinuousAt (fun v => C.G v e.1 e.2) (α u1) := by
        simp only [analytic_connection_data.G, Matrix.smul_apply, smul_eq_mul]
        exact ((C.analytic_on_nhd_2 _ hW).continuousAt.inv₀ (C.ne _ hW).1).mul
          (C.matrix_analytic e.1 e.2 _ (C.sub hW)).continuousAt
      exact h_continuous_on_3.comp h_continuous_at_3
  have complex_sign_to_zmod2 : ∀ j, ∀ᶠ u in 𝓝 u1, φ j u = y j (a u) := by
    intro j
    have ht : Tendsto (fun u => (a u, φ j u)) (𝓝 u1) (𝓝 (a u1, φ j u1)) :=
      ((hP.analytic_at_coefficient u1 hu1).continuousAt.prodMk (hφc j)).tendsto
    filter_upwards [ht.eventually (h_y_le_u_sq j), isOpen_ball.mem_nhds hu1] with u hu hu'
    exact hu (hQz j u hu')
  have hderiv : ContinuousAt (deriv fun t => a t (.inl i0)) u1 :=
    ((analyticAt_pi_iff.1 (hP.analytic_at_coefficient u1 hu1)) (.inl i0)).deriv.continuousAt
  have hΔ : ∀ᶠ u in 𝓝 u1, u ∈ ball (0 : ℂ) ρ ∧ a u ∈ ball (a u1) ε ∧
      deriv (fun t => a t (.inl i0)) u ≠ 0 ∧ ∀ j, φ j u = y j (a u) :=
    Filter.Eventually.and (isOpen_ball.mem_nhds hu1)
      (((hP.analytic_at_coefficient u1 hu1).continuousAt.tendsto.eventually_mem (ball_mem_nhds _ hε)).and
        ((hderiv.eventually_ne moller_column_decomposition).and (Filter.eventually_all.2 complex_sign_to_zmod2)))
  obtain ⟨δ, hδ, h_ball⟩ := Metric.eventually_nhds_iff_ball.1 hΔ
  refine ⟨{
    Δ := ball u1 δ
    D := ball (a u1) ε
    Q := bezout_coprime_data.comp Q Sum.inr
    σ := fun w p => y (.inl p) w
    ξ := fun w j => y (.inr (.inl j)) w
    gl_int_to_matrix_R := fun w => Matrix.of fun i k => y (.inr (.inr (i, k))) w
    perturbed_matrix :=
      { h_domain_open := isOpen_ball
        conv := convex_ball _ _
        isOpen := isOpen_ball
        ne := ⟨u1, mem_ball_self hδ⟩
        analytic := fun u hu => hP.analytic_at_coefficient u (h_ball u hu).1
        maps := fun u hu => (h_ball u hu).2.1
        ind := fun u hu => hG u (h_ball u hu).1 }
    sub := fun u hu => (h_ball u hu).1
    co_exp_ad_eq_xi := fun u hu => ⟨i0, (h_ball u hu).2.2.1⟩
    analytic_on_domain_2 := fun w hw => analyticAt_pi_iff.2 fun p => ((hball w hw).2 (.inl p)).1
    analytic_on_domain := fun w hw => analyticAt_pi_iff.2 fun j => ((hball w hw).2 (.inr (.inl j))).1
    triple_near_orthogonality_bound := fun i k w hw => ((hball w hw).2 (.inr (.inr (i, k)))).1
    alg_dep_id := fun p => ⟨Q.P (.inl p), poly_family_nonzero Q _, fun w hw => ((hball w hw).2 (.inl p)).2⟩
    lt_def_2 := fun w hw => ⟨(hball w hw).1, ?_⟩
    val := fun u hu => ?_ }⟩
  · rintro (j | e)
    · exact ((hball w hw).2 (.inr (.inl j))).2
    · exact ((hball w hw).2 (.inr (.inr e))).2
  · have h := (h_ball u hu).2.2.2
    refine ⟨funext fun p => (h (.inl p)).symm, funext fun j => (h (.inr (.inl j))).symm, ?_⟩
    ext i k
    exact (h (.inr (.inr (i, k)))).symm

end almost_complex_lattice_automorphic.group_action_analytic_solution
