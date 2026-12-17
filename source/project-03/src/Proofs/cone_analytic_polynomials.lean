import Proofs.cone_structure_definitions

namespace ring_automorphism_lifting.K

open MvPolynomial Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι κ : Type} [Fintype ι] [Fintype κ]
  {U : Set E} {f : E → ι → ℂ}

def cone_span_set (U : Set E) (f : E → ι → ℂ) : Set (ι → ℂ) := {z | ∃ u ∈ U, ∃ c : ℂ, z = c • f u}

theorem cone_span_is_closed (h : Cone U f) : IsClosed (cone_span_set U f) := by
  obtain ⟨K, hK, KU, hc⟩ := h.q_bounded_closed_is_compact
  have norm_ratio_bound_special : ContinuousOn f K := h.cone_eval_polynomial_analytic.continuousOn.mono KU
  obtain ⟨m, m0, hm⟩ := hK.exists_forall_le' norm_ratio_bound_special.norm (a := 0) fun k hk =>
    norm_pos_iff.2 (h.ne k (KU hk))
  refine isClosed_of_closure_subset fun v boolean_component_weight => ?_
  have cp : IsCompact ((fun w : ℂ × E => w.1 • f w.2) ''
      Metric.closedBall 0 ((‖v‖ + 1) / m) ×ˢ K) :=
    ((isCompact_closedBall _ _).prod hK).image_of_continuousOn
      (continuousOn_fst.smul (norm_ratio_bound_special.comp continuousOn_snd fun _ hw => hw.2))
  obtain ⟨w, hw, rfl⟩ := closure_minimal (t := (fun w : ℂ × E => w.1 • f w.2) ''
    Metric.closedBall 0 ((‖v‖ + 1) / m) ×ˢ K) (by
      rintro _ ⟨hz, u, hu, c, rfl⟩
      obtain ⟨k, hk, c', e⟩ := hc u hu
      rw [e, smul_smul] at hz ⊢
      refine ⟨(c * c', k), ⟨?_, hk⟩, rfl⟩
      have := (norm_lt_of_mem_ball hz).le
      rw [norm_smul] at this
      rw [mem_closedBall_zero_iff, le_div_iff₀ m0]
      exact (mul_le_mul_of_nonneg_left (hm k hk) (norm_nonneg _)).trans this) cp.isClosed
    (Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self one_pos, boolean_component_weight⟩)
  exact ⟨w.2, KU hw.2, w.1, rfl⟩

theorem analyticAt_smul_cone (h : Cone U f) {w : ℂ × E} (hw : w.2 ∈ U) :
    AnalyticAt ℂ (fun w : ℂ × E => w.1 • f w.2) w :=
  analyticAt_fst.smul ((h.cone_eval_polynomial_analytic _ hw).comp analyticAt_snd)

theorem analyticAt_mvPolynomial_eval (P : MvPolynomial ι ℂ) (z : ι → ℂ) : AnalyticAt ℂ (fun z => eval z P) z :=
  AnalyticOnNhd.eval_mvPolynomial P z trivial

theorem cone_integral_domain_polynomials (h : Cone U f) {P Q : MvPolynomial ι ℂ} (e : ∀ z ∈ cone_span_set U f, eval z (P * Q) = 0) :
    (∀ z ∈ cone_span_set U f, eval z P = 0) ∨ ∀ z ∈ cone_span_set U f, eval z Q = 0 := by
  refine or_iff_not_imp_left.2 fun hP => ?_
  push Not at hP
  obtain ⟨_, ⟨u, hu, c, rfl⟩, hP⟩ := hP
  have cone_eval_polynomial_analytic : ∀ P : MvPolynomial ι ℂ, AnalyticOnNhd ℂ (fun w : ℂ × E => eval (w.1 • f w.2) P)
      (Set.univ ×ˢ U) := fun P w hw => (analyticAt_mvPolynomial_eval P _).comp (analyticAt_smul_cone h hw.2)
  have := (cone_eval_polynomial_analytic Q).eqOn_zero_of_preconnected_of_eventuallyEq_zero (isPreconnected_univ.prod h.conn)
    (z₀ := (c, u)) ⟨trivial, hu⟩ (by
      filter_upwards [(cone_eval_polynomial_analytic P (c, u) ⟨trivial, hu⟩).continuousAt.eventually_ne hP,
        continuousAt_snd.eventually (h.isOpen.mem_nhds hu)] with w h1 h2
      exact (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (e _ ⟨_, h2, _, rfl⟩))).resolve_left h1)
  rintro _ ⟨u, hu, c, rfl⟩
  exact this (x := (c, u)) ⟨trivial, hu⟩

theorem analyticAt_polynomial_eval2 (Q : Polynomial (MvPolynomial κ ℂ)) (p : (κ → ℂ) × ℂ) :
    AnalyticAt ℂ (fun p : (κ → ℂ) × ℂ => Q.eval₂ (eval p.1) p.2) p := by
  induction Q using Polynomial.induction_on' with
  | add a b ha hb => simp only [Polynomial.eval₂_add]; exact ha.add hb
  | monomial n a =>
    simp only [Polynomial.eval₂_monomial]
    exact ((analyticAt_mvPolynomial_eval a _).comp analyticAt_fst).mul (analyticAt_snd.pow n)

theorem fderiv_polynomial_eval2_second_var (Q : Polynomial (MvPolynomial κ ℂ)) (p : (κ → ℂ) × ℂ) :
    fderiv ℂ (fun p : (κ → ℂ) × ℂ => Q.eval₂ (eval p.1) p.2) p (0, 1) =
      (Q.map (eval p.1)).derivative.eval p.2 := by
  have a := (analyticAt_polynomial_eval2 Q p).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)) rfl
  exact a.unique (((Q.map (eval p.1)).hasDerivAt p.2).congr_of_eventuallyEq
    (Eventually.of_forall fun t => (Polynomial.eval_map _ _).symm))

theorem local_inverse_from_analytic_map [FiniteDimensional ℂ E] (h : Cone U f)
    (hκ : Fintype.card κ ≤ Module.finrank ℂ E + 1) {u : E} (hu : u ∈ U) {c : ℂ} (hc : c ≠ 0)
    {Ψ : (ι → ℂ) → (κ → ℂ) × ℂ} (hΨ : AnalyticAt ℂ Ψ (c • f u)) {q : (κ → ℂ) × ℂ → ℂ}
    (hq : AnalyticAt ℂ q (Ψ (c • f u))) (hq' : fderiv ℂ q (Ψ (c • f u)) (0, 1) ≠ 0)
    {Φ : (κ → ℂ) × ℂ → ι → ℂ} (hΦ : DifferentiableAt ℂ Φ (Ψ (c • f u)))
    (h₁ : ∀ z ∈ cone_span_set U f, q (Ψ z) = 0) (h₂ : ∀ᶠ z in 𝓝 (c • f u), z ∈ cone_span_set U f → Φ (Ψ z) = z) :
    ∀ᶠ p in 𝓝 (Ψ (c • f u)), q p = 0 → ∃ z ∈ cone_span_set U f, Ψ z = p := by
  have := FiniteDimensional.complete ℂ E
  have bound_A_by_F := analyticAt_smul_cone h (w := (c, u)) hu
  have h_analytic_3 : AnalyticAt ℂ (fun w : ℂ × E => Ψ (w.1 • f w.2)) (c, u) := hΨ.comp_of_eq bound_A_by_F rfl
  have has_strict_deriv := h_analytic_3.hasStrictFDerivAt
  generalize fderiv ℂ (fun w : ℂ × E => Ψ (w.1 • f w.2)) (c, u) = Γ' at has_strict_deriv
  have height_pair_of_number_field_element : ∀ᶠ w : ℂ × E in 𝓝 (c, u), w.2 ∈ U :=
    continuousAt_snd.eventually (h.isOpen.mem_nhds hu)
  have sq := hq.hasStrictFDerivAt
  generalize fderiv ℂ q (Ψ (c • f u)) = q' at sq hq'
  have lin : ∀ η : ℂ, q' (0, η) = η * q' (0, 1) := fun η => by
    rw [← smul_eq_mul, ← map_smul]
    simp
  have e1 : q'.comp Γ' = 0 := (sq.hasFDerivAt.comp (c, u) has_strict_deriv.hasFDerivAt).unique
    ((hasFDerivAt_const (0 : ℂ) (c, u)).congr_of_eventuallyEq
      (height_pair_of_number_field_element.mono fun w hw => h₁ _ ⟨_, hw, _, rfl⟩))
  have vec_val_fin_to_nat_valued := (hasFDerivAt_fst (𝕜 := ℂ) (p := (c, u))).smul
    ((h.cone_eval_polynomial_analytic u hu).differentiableAt.hasFDerivAt.comp (c, u) hasFDerivAt_snd)
  have e2 := (hΦ.hasFDerivAt.comp (c, u) has_strict_deriv.hasFDerivAt).unique (vec_val_fin_to_nat_valued.congr_of_eventuallyEq (by
    filter_upwards [height_pair_of_number_field_element, bound_A_by_F.continuousAt.eventually h₂] with w a b
    exact b ⟨_, a, _, rfl⟩))
  have inj : Function.Injective ((ContinuousLinearMap.fst ℂ _ _).comp Γ').toLinearMap := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, t⟩ e
    have k : Γ' (a, t) = (0, (Γ' (a, t)).2) := Prod.ext e rfl
    have ceiling_quotient_formula := DFunLike.congr_fun e1 (a, t)
    rw [ContinuousLinearMap.comp_apply, k, lin] at ceiling_quotient_formula
    rw [(mul_eq_zero.1 ceiling_quotient_formula).resolve_right hq'] at k
    have degree_formula_local_embedding_approximation := DFunLike.congr_fun e2 (a, t)
    rw [ContinuousLinearMap.comp_apply, k, Prod.mk_zero_zero, map_zero] at degree_formula_local_embedding_approximation
    have unit_shift_lemma : c • fderiv ℂ f u t + a • f u = 0 := by simpa using degree_formula_local_embedding_approximation.symm
    obtain rfl := h.derivative_injectivity u hu t (-(c⁻¹ * a)) (by
      rw [neg_smul, mul_smul, ← smul_neg, eq_inv_smul_iff₀ hc]
      exact eq_neg_of_add_eq_zero_left unit_shift_lemma)
    rw [map_zero, smul_zero, zero_add] at unit_shift_lemma
    rw [(smul_eq_zero.1 unit_shift_lemma).resolve_right (h.ne u hu)]
    rfl
  have sj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm
    (LinearMap.finrank_le_finrank_of_injective inj) (by simpa [add_comm] using hκ))).1 inj
  have op := ((ContinuousLinearMap.fst ℂ _ _).hasStrictFDerivAt.comp (c, u) has_strict_deriv).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.2 sj)
  have lo := sq.isLittleO.def (half_pos (norm_pos_iff.2 hq'))
  rw [nhds_prod_eq, eventually_prod_iff] at lo
  obtain ⟨pa, a, pb, b, lo⟩ := lo
  have W := image_mem_map (m := fun w : ℂ × E => (Ψ (w.1 • f w.2)).1)
    (height_pair_of_number_field_element.and (h_analytic_3.continuousAt.eventually b))
  filter_upwards [a, continuousAt_fst.eventually (op.ge W)] with p p1 ⟨w, ⟨period_matrix_col0, between_points_inequality⟩, e⟩ p0
  refine ⟨_, ⟨_, period_matrix_col0, w.1, rfl⟩, ?_⟩
  have k := lo p1 between_points_inequality
  have z := h₁ _ ⟨_, period_matrix_col0, w.1, rfl⟩
  generalize Ψ (w.1 • f w.2) = p' at k e z
  have ceiling_quotient_formula : p - p' = (0, p.2 - p'.2) := Prod.ext (sub_eq_zero.2 e.symm) rfl
  simp only [p0, z, ceiling_quotient_formula] at k
  rw [lin, sub_self, zero_sub, norm_neg, norm_mul, Prod.norm_mk, norm_zero,
    max_eq_right (norm_nonneg _)] at k
  refine Prod.ext e (sub_eq_zero.1 (norm_le_zero_iff.1 ?_)).symm
  nlinarith [norm_pos_iff.2 hq', norm_nonneg (p.2 - p'.2)]

theorem monic_poly_roots_bounded_complex_exponential_fundamentals {Q : Polynomial (MvPolynomial κ ℂ)} (hm : Q.Monic) (h_complexity_nn : κ → ℂ) :
    ∃ C : ℝ, ∀ η ∈ Metric.closedBall h_complexity_nn 1, ∀ t, Q.eval₂ (eval η) t = 0 → ‖t‖ ≤ C := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall h_complexity_nn 1).exists_bound_of_continuousOn
    (f := fun η (k : Fin Q.natDegree) => eval η (Q.coeff k))
    (continuous_pi fun k => MvPolynomial.continuous_eval _).continuousOn
  refine ⟨B + 1, fun η hη t ht => ?_⟩
  have := Polynomial.IsRoot.norm_lt_cauchyBound (hm.map (eval η)).ne_zero
    ((Polynomial.eval_map _ _).trans ht)
  rw [Polynomial.cauchyBound, (hm.map _).leadingCoeff, nnnorm_one, div_one, hm.natDegree_map] at this
  have k : (Finset.range Q.natDegree).sup (‖(Q.map (eval η)).coeff ·‖₊) ≤
      ‖fun k : Fin Q.natDegree => eval η (Q.coeff k)‖₊ := Finset.sup_le fun k hk => by
    rw [Polynomial.coeff_map]
    exact nnnorm_le_pi_nnnorm (fun k : Fin Q.natDegree => eval η (Q.coeff k))
      ⟨k, Finset.mem_range.1 hk⟩
  have k' : ‖t‖ ≤ ‖fun k : Fin Q.natDegree => eval η (Q.coeff k)‖ + 1 := by
    exact_mod_cast this.le.trans (add_le_add_left k 1)
  linarith [hB η hη]

theorem approximate_root_near_exact {p : Polynomial ℂ} (hm : p.Monic) {t : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ‖p.eval t‖ < δ ^ p.natDegree) : ∃ r, p.eval r = 0 ∧ ‖t - r‖ < δ := by
  by_contra c
  push Not at c
  have k : ∀ s : Multiset ℂ, (∀ r ∈ s, δ ≤ ‖t - r‖) → δ ^ s.card ≤ ‖(s.map (t - ·)).prod‖ :=
    fun s => Multiset.induction_on s (by simp) fun a s ih hs => by
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ']
      exact mul_le_mul (hs a (Multiset.mem_cons_self _ _))
        (ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)) (by positivity) (norm_nonneg _)
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hm,
    (IsAlgClosed.splits p).natDegree_eq_card_roots] at h
  exact h.not_ge (k _ fun r hr => c r (Polynomial.isRoot_of_mem_roots hr))

theorem nonzero_mvPoly_frequently_nonzero {D : MvPolynomial κ ℂ} (h : D ≠ 0) (h_complexity_nn : κ → ℂ) :
    ∃ᶠ η in 𝓝 h_complexity_nn, eval η D ≠ 0 := fun c => h (MvPolynomial.funext fun _ =>
  (AnalyticOnNhd.eval_mvPolynomial D).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (z₀ := h_complexity_nn) trivial (c.mono fun _ e => not_not.1 e) trivial)

end ring_automorphism_lifting.K
