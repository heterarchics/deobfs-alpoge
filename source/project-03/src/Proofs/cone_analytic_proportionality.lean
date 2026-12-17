import Proofs.cone_span_geometry
import Proofs.homogeneous_vanishing_ideal

set_option linter.unusedSectionVars false
namespace vanishing_ideal_cone_geometry

open MvPolynomial ring_automorphism_lifting.K galois_stabilizer_arithmetic Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {J κ : Type}
  [Fintype J] [Fintype κ] {ι : J → Type} [∀ j, Fintype (ι j)] {U : Set E} {g : ∀ j, E → ι j → ℂ}
  {f : E → κ → ℂ}

theorem analytic_identity_on_preconnected (ho : IsOpen U) (hc : IsPreconnected U) {P Q : E → ℂ} (hP : AnalyticOnNhd ℂ P U)
    (hQ : AnalyticOnNhd ℂ Q U) {v : E} (boolean_component_weight : v ∈ U) (h₀ : P v ≠ 0)
    (h : ∀ u ∈ U, P u ≠ 0 → Q u = 0) : ∀ u ∈ U, Q u = 0 :=
  hQ.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc boolean_component_weight (by
    filter_upwards [ho.mem_nhds boolean_component_weight, (hP v boolean_component_weight).continuousAt.eventually_ne h₀] with u a b
    exact h u a b)

section
variable {I : Type} [Fintype I] {G : E → I → ℂ}

theorem analytic_on_nhd_prod_right (cone_eval_polynomial_analytic : AnalyticOnNhd ℂ f U) (k : κ) :
    AnalyticOnNhd ℂ (fun v : E × ℂ => f v.1 k) (U ×ˢ Set.univ) := fun v boolean_component_weight =>
  (analyticAt_pi_iff.1 (cone_eval_polynomial_analytic v.1 boolean_component_weight.1) k).comp analyticAt_fst

theorem analytic_eval_cone_mvPoly (h : Cone U G) (r : MvPolynomial I ℂ) :
    AnalyticOnNhd ℂ (fun v : E × ℂ => eval (v.2 • G v.1) r) (U ×ˢ Set.univ) :=
  analytic_eval_polynomial_composition (RingHom.id ℂ) (g := fun i (v : E × ℂ) => v.2 * G v.1 i)
    (fun i => analyticOnNhd_snd.mul (analytic_on_nhd_prod_right h.cone_eval_polynomial_analytic i)) r

theorem cone_analytic_dependence (h : Cone U G) (cone_eval_polynomial_analytic : AnalyticOnNhd ℂ f U) (ne : ∀ u ∈ U, f u ≠ 0)
    (h₂ : ∀ u ∈ U, ∀ u' ∈ U, (∃ c : ℂ, G u = c • G u') → ∃ c : ℂ, f u = c • f u')
    {x : I → ℂ} {y : κ → ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (H : ∀ j : MvPolynomial κ (MvPolynomial I ℂ), (∀ u ∈ U, ∀ c t : ℂ,
      eval₂ (eval (c • G u)) (t • f u) j = 0) → eval₂ (eval x) y j = 0) :
    ∃ u ∈ U, (∃ c : ℂ, x = c • G u) ∧ ∃ c : ℂ, y = c • f u := by
  have a1 := fun u hu i => analyticAt_pi_iff.1 (h.cone_eval_polynomial_analytic u hu) i
  have a2 := fun u hu i => analyticAt_pi_iff.1 (cone_eval_polynomial_analytic u hu) i
  have cone : Cone U fun u (z : I × κ) => G u z.1 * f u z.2 :=
    { isOpen := h.isOpen
      conn := h.conn
      cone_eval_polynomial_analytic := fun u hu => analyticAt_pi_iff.2 fun z => (a1 u hu _).mul (a2 u hu _)
      ne := fun u hu e => by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne u hu)
        obtain ⟨k, hk⟩ := Function.ne_iff.1 (ne u hu)
        exact mul_ne_zero hi hk (congrFun e (i, k))
      q_bounded_closed_is_compact := by
        obtain ⟨K, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := h.q_bounded_closed_is_compact
        refine ⟨K, ceiling_quotient_formula, degree_formula_local_embedding_approximation, fun u hu => ?_⟩
        obtain ⟨w, hw, c, hc⟩ := unit_shift_lemma u hu
        obtain ⟨c', hc'⟩ := h₂ u hu w (degree_formula_local_embedding_approximation hw) ⟨c, hc⟩
        exact ⟨w, hw, c * c', funext fun z => by simp [hc, hc']; ring⟩
      derivative_injectivity := fun u hu t c hc => by
        obtain ⟨k, hk⟩ := Function.ne_iff.1 (ne u hu)
        refine h.derivative_injectivity u hu t (c - fderiv ℂ (fun u => f u k) u t / f u k) (funext fun i => ?_)
        have h1 := congrFun hc (i, k)
        rw [fderiv_pi fun z : I × κ => ((a1 u hu z.1).fun_mul (a2 u hu z.2)).differentiableAt,
          ContinuousLinearMap.pi_apply, fderiv_fun_mul (a1 u hu i).differentiableAt
            (a2 u hu k).differentiableAt] at h1
        have h4 : fderiv ℂ G u t i = fderiv ℂ (fun u => G u i) u t :=
          congrFun (congrArg (fun L : E →L[ℂ] I → ℂ => L t)
            (fderiv_pi fun i => (a1 u hu i).differentiableAt)) i
        simp only [add_apply, smul_apply, smul_eq_mul, Pi.smul_apply, Pi.zero_apply] at h1 hk ⊢
        rw [h4]
        field_simp
        linear_combination h1 }
  let θ : MvPolynomial (I × κ) ℂ →+* MvPolynomial κ (MvPolynomial I ℂ) :=
    eval₂Hom (C.comp C) fun z => C (X z.1) * X z.2
  have e : ∀ (x : I → ℂ) (y : κ → ℂ) P, eval₂ (eval x) y (θ P) = eval (fun z => x z.1 * y z.2) P :=
    fun x y => RingHom.congr_fun (f := (eval₂Hom (eval x) y).comp θ)
      (ringHom_ext (fun _ => by simp [θ]) fun _ => by simp [θ])
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hy
  obtain ⟨u, hu, c, hc⟩ := cone.cone_zero_set_characterization (v := fun z => x z.1 * y z.2)
    (fun e => mul_ne_zero hi hk (congrFun e (i, k))) fun P hP => by
      rw [← e]
      refine H _ fun u hu c t => ?_
      rw [e, ← hP u hu (c * t)]
      congr 2
      funext z
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  simp only [Pi.zero_apply] at hi hk
  refine ⟨u, hu, ⟨c * f u k / y k, funext fun i => ?_⟩, c * G u i / x i, funext fun k => ?_⟩
  · have := congrFun hc (i, k)
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    field_simp
    linear_combination this
  · have := congrFun hc (i, k)
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    field_simp
    linear_combination this

theorem cone_analytic_ratio_representation (h : Cone U G) (h₁ : centralizing_condition U fun _ : Unit => G) (cone_eval_polynomial_analytic : AnalyticOnNhd ℂ f U)
    (ne : ∀ u ∈ U, f u ≠ 0)
    (h₂ : ∀ u ∈ U, ∀ u' ∈ U, (∃ c : ℂ, G u = c • G u') → ∃ c : ℂ, f u = c • f u')
    {u₀ : E} (hu : u₀ ∈ U) {k₀ : κ} (h₀ : f u₀ k₀ ≠ 0) (k : κ) :
    ∃ a b : MvPolynomial I ℂ, eval (G u₀) b ≠ 0 ∧ ∀ u ∈ U, f u k₀ ≠ 0 → ∀ c : ℂ,
      eval (c • G u) a * f u k₀ = eval (c • G u) b * f u k := by
  have algebraic_dependence_scaling_algebraic_dependence_bounds : IsOpen (U ×ˢ (Set.univ : Set ℂ)) := h.isOpen.prod isOpen_univ
  have pi_coding : IsPreconnected (U ×ˢ (Set.univ : Set ℂ)) := h.conn.prod isPreconnected_univ
  let ev : E × ℂ → MvPolynomial κ (MvPolynomial I ℂ) →+* ℂ := fun v =>
    eval₂Hom (eval (v.2 • G v.1)) ((f v.1 k₀)⁻¹ • f v.1)
  have den : ∀ j, ∃ (N : ℕ) (F : E × ℂ → ℂ), AnalyticOnNhd ℂ F (U ×ˢ Set.univ) ∧
      ∀ v : E × ℂ, f v.1 k₀ ≠ 0 → F v = f v.1 k₀ ^ N * ev v j := fun j => by
    induction j using MvPolynomial.induction_on with
    | C r => exact ⟨0, _, analytic_eval_cone_mvPoly h r, fun v _ => by simp [ev]⟩
    | add p q hp hq =>
      obtain ⟨N, F, a, b⟩ := hp
      obtain ⟨N', F', a', b'⟩ := hq
      refine ⟨N + N', fun v => f v.1 k₀ ^ N' * F v + f v.1 k₀ ^ N * F' v,
        (((analytic_on_nhd_prod_right cone_eval_polynomial_analytic k₀).pow _).mul a).add (((analytic_on_nhd_prod_right cone_eval_polynomial_analytic k₀).pow _).mul a'), fun v boolean_component_weight => ?_⟩
      simp only [b v boolean_component_weight, b' v boolean_component_weight, map_add]
      ring
    | mul_X p l hp =>
      obtain ⟨N, F, a, b⟩ := hp
      refine ⟨N + 1, fun v => F v * f v.1 l, a.mul (analytic_on_nhd_prod_right cone_eval_polynomial_analytic l), fun v boolean_component_weight => ?_⟩
      simp only [b v boolean_component_weight, map_mul, ev, eval₂Hom_X', Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
  let P : Ideal (MvPolynomial κ (MvPolynomial I ℂ)) :=
    ⨅ v : {v : E × ℂ // v.1 ∈ U ∧ f v.1 k₀ ≠ 0}, RingHom.ker (ev v.1)
  have action_end : ∀ j, j ∈ P ↔ ∀ v : E × ℂ, v.1 ∈ U → f v.1 k₀ ≠ 0 → ev v j = 0 := fun j => by
    simp only [P, Ideal.mem_iInf, RingHom.mem_ker, Subtype.forall, and_imp]
  have : P.IsPrime := ⟨fun e => one_ne_zero
    ((map_one _).symm.trans ((action_end 1).1 (e ▸ Submodule.mem_top) (u₀, 1) hu h₀)), fun {j j'} H => by
      rw [or_iff_not_imp_left, action_end, action_end]
      push Not
      rintro ⟨v, v1, v2, v3⟩ w period_matrix_col0 between_points_inequality
      obtain ⟨N, F, a, b⟩ := den j
      obtain ⟨N', F', a', b'⟩ := den j'
      have := analytic_identity_on_preconnected algebraic_dependence_scaling_algebraic_dependence_bounds pi_coding (a.mul (analytic_on_nhd_prod_right cone_eval_polynomial_analytic k₀)) a' (v := v) ⟨v1, trivial⟩
        (mul_ne_zero (b v v2 ▸ mul_ne_zero (pow_ne_zero _ v2) v3) v2) (fun z derivation_pair_in_closure total_scale => by
          have power_p_minus_one_in_closure := right_ne_zero_of_mul total_scale
          have := (action_end _).1 H z derivation_pair_in_closure.1 power_p_minus_one_in_closure
          rw [map_mul] at this
          rw [b' z power_p_minus_one_in_closure, (mul_eq_zero.1 this).resolve_left fun e =>
            left_ne_zero_of_mul total_scale (by rw [b z power_p_minus_one_in_closure, e, mul_zero]), mul_zero]) w ⟨period_matrix_col0, trivial⟩
      rw [b' w between_points_inequality] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ between_points_inequality)⟩
  obtain ⟨Ω, _, _, φ, hφ⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω)
      (φ : MvPolynomial κ (MvPolynomial I ℂ) →+* Ω), ∀ j, φ j = 0 ↔ j ∈ P :=
    ⟨AlgebraicClosure (FractionRing (_ ⧸ P)), inferInstance, inferInstance,
      ((algebraMap (FractionRing (_ ⧸ P)) _).comp (algebraMap (_ ⧸ P) _)).comp
        (Ideal.Quotient.mk P), fun j => by
      simp only [RingHom.comp_apply, map_eq_zero, FaithfulSMul.algebraMap_eq_zero_iff,
        Ideal.Quotient.eq_zero_iff_mem]⟩
  have := charZero_of_injective_ringHom ((φ.comp C).comp C).injective
  have hC : ∀ r, φ (C r) = 0 ↔ ∀ u ∈ U, ∀ c : ℂ, eval (c • G u) r = 0 := fun r => by
    rw [hφ, action_end]
    exact ⟨fun H u hu' c => analytic_identity_on_preconnected algebraic_dependence_scaling_algebraic_dependence_bounds pi_coding (analytic_on_nhd_prod_right cone_eval_polynomial_analytic k₀) (analytic_eval_cone_mvPoly h r) (v := (u₀, 1))
      ⟨hu, trivial⟩ h₀ (fun v v1 v2 => by simpa [ev] using H v v1.1 v2) (u, c) ⟨hu', trivial⟩,
      fun H v v1 _ => by simpa [ev] using H v.1 v1 v.2⟩
  have one : φ (X k₀) = 1 := by
    rw [← sub_eq_zero, ← map_one φ, ← map_sub, hφ, action_end]
    intro v _ v2
    simp [ev, v2]
  have sub : ∀ j : MvPolynomial κ (MvPolynomial I ℂ), (∀ u ∈ U, ∀ c t : ℂ,
      eval₂ (eval (c • G u)) (t • f u) j = 0) → φ j = 0 := fun j H =>
    (hφ j).2 ((action_end j).2 fun v v1 _ => H v.1 v1 _ _)
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 (h.ne u₀ hu)
  obtain ⟨a, b, index_three, hab⟩ := algebraic_independence_clearing_denominators φ (i₀ := i₀)
    (fun e => hi (by simpa using (hC _).1 e u₀ hu 1)) (fun x y y' hx H H' => by
      have ceiling_quotient_formula : ∀ {y : κ → ℂ}, (∀ j, φ j = 0 → eval₂ (eval x) y j = 0) → y k₀ = 1 := fun H => by
        have := H (X k₀ - 1) (by simp [one])
        rwa [eval₂_sub, eval₂_X, eval₂_one, sub_eq_zero] at this
      obtain ⟨u, u1, ⟨c, rfl⟩, d, rfl⟩ := cone_analytic_dependence h cone_eval_polynomial_analytic ne h₂ hx
        (fun e => by simpa [e] using ceiling_quotient_formula H) fun j hj => H j (sub j hj)
      obtain ⟨u', cone_u_mem, ⟨c', e⟩, d', rfl⟩ := cone_analytic_dependence h cone_eval_polynomial_analytic ne h₂ hx
        (fun e => by simpa [e] using ceiling_quotient_formula H') fun j hj => H' j (sub j hj)
      obtain ⟨m, hm⟩ := h₂ u u1 u' cone_u_mem ⟨c⁻¹ * c', by
        rw [mul_smul, ← e, inv_smul_smul₀ (left_ne_zero_of_smul hx)]⟩
      have a := ceiling_quotient_formula H
      have a' := ceiling_quotient_formula H'
      simp only [hm, smul_smul, Pi.smul_apply, smul_eq_mul] at a a' ⊢
      have e' : d * m = d' := mul_right_cancel₀ (right_ne_zero_of_mul_eq_one a') (by
        rw [a', ← a]; ring)
      rw [e']) k
  let _ := (φ.comp C).toAlgebra
  obtain ⟨a₀, a1, a2⟩ := integral_scaling_existence_vanishing_ideal_cone_geometry (eval (G u₀)) (fun c => ⟨C c, eval_C c⟩)
    { φ with commutes' := fun _ => rfl } one
    (⨅ v : U × ℂ × ℂ, RingHom.ker (eval₂Hom (eval (v.2.1 • G v.1)) (v.2.2 • f v.1)))
    (fun j hj n => (hφ _).2 ((action_end _).2 fun v v1 v2 => by
      change eval₂ _ _ _ = 0
      rw [eval₂_eq_eval_map, map_commutes_with_homogeneous_component_vanishing_ideal_cone_geometry]
      refine homogeneous_component_vanishes_on_scaled_eval_vanishing_ideal_cone_geometry (fun c => ?_) n
      rw [smul_smul, ← eval₂_eq_eval_map]
      exact Ideal.mem_iInf.1 hj (⟨v.1, v1⟩, v.2, _)))
    fun y H residual_vector => by
      by_contra hy
      obtain ⟨u, u1, c, d, rfl⟩ := cone_analytic_dependence h cone_eval_polynomial_analytic ne h₂ (h.ne u₀ hu) hy fun j hj =>
        H j (Ideal.mem_iInf.2 fun v => hj v.1 v.1.2 _ _)
      obtain ⟨m, hm⟩ := h₂ u₀ hu u u1 c
      refine h₀ ?_
      rw [hm, Pi.smul_apply, (smul_eq_zero.1 residual_vector).resolve_left (left_ne_zero_of_smul hy), smul_zero]
  obtain ⟨Q, product_manifold_block_decomposition, matrix_auxiliary_linear_relation_existence⟩ := a2 k
  change Q.eval₂ (φ.comp C) (φ (C a₀) * φ (X k)) = 0 at matrix_auxiliary_linear_relation_existence
  obtain ⟨a', b', c1, c2⟩ := rational_function_clearing_denominator h h₁ hu (a := a₀ * a) (b := b)
    (by simpa [hC] using index_three) product_manifold_block_decomposition fun u u1 c hb => by
      have e := (hC ((Q.scaleRoots b).eval (a₀ * a))).1 (by
        change (φ.comp C) _ = 0
        rw [← Polynomial.eval₂_at_apply, show (φ.comp C) (a₀ * a) =
          (φ.comp C) b * (φ (C a₀) * φ (X k)) by simp [← hab]; ring,
          Polynomial.scaleRoots_eval₂_mul, matrix_auxiliary_linear_relation_existence, mul_zero]) u u1 c
      rw [← Polynomial.eval₂_at_apply, ← mul_div_cancel₀ (eval (c • G u) (a₀ * a)) hb,
        Polynomial.scaleRoots_eval₂_mul] at e
      exact (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ hb)
  refine ⟨a', a₀ * b', by simp [a1, c1], fun u u1 primrec_snd_unpair c => ?_⟩
  have e := (hC _).2 c2
  have := (action_end _).1 ((hφ (C a' - C (a₀ * b') * X k)).1 (mul_left_cancel₀ index_three (by
    simp only [map_sub, map_mul] at e ⊢
    linear_combination -e - φ (C a₀) * φ (C b') * hab))) (u, c) u1 primrec_snd_unpair
  simp only [ev, map_sub, map_mul, eval₂Hom_C, eval₂Hom_X', Pi.smul_apply, smul_eq_mul] at this ⊢
  field_simp at this
  linear_combination this

theorem cone_homogeneous_polynomial_factorization (h : Cone U G) (h₁ : centralizing_condition U fun _ : Unit => G) (cone_eval_polynomial_analytic : AnalyticOnNhd ℂ f U)
    (ne : ∀ u ∈ U, f u ≠ 0)
    (h₂ : ∀ u ∈ U, ∀ u' ∈ U, (∃ c : ℂ, G u = c • G u') → ∃ c : ℂ, f u = c • f u')
    {u₀ : E} (hu : u₀ ∈ U) : ∃ (p : κ → MvPolynomial I ℂ) (d : ℕ), (∀ k, (p k).IsHomogeneous d) ∧
      (fun k => eval (G u₀) (p k)) ≠ 0 ∧ ∀ u ∈ U, ∃ c : ℂ, (fun k => eval (G u) (p k)) = c • f u := by
  classical
  obtain ⟨k₀, h₀⟩ := Function.ne_iff.1 (ne u₀ hu)
  choose a b index_three hab using cone_analytic_ratio_representation h h₁ cone_eval_polynomial_analytic ne h₂ hu h₀
  let p : κ → MvPolynomial I ℂ := fun k => a k * ∏ l ∈ Finset.univ.erase k, b l
  have p1 : ∀ u ∈ U, f u k₀ ≠ 0 → ∀ (c : ℂ) k,
      eval (c • G u) (p k) * f u k₀ = eval (c • G u) (∏ l, b l) * f u k := fun u u1 primrec_snd_unpair c k => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), map_mul, map_mul, mul_right_comm,
      hab k u u1 primrec_snd_unpair c, mul_right_comm]
  have p0 : eval (G u₀) (p k₀) ≠ 0 := by
    have := mul_right_cancel₀ h₀ (p1 u₀ hu h₀ 1 k₀)
    rw [one_smul] at this
    rw [this, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => index_three l
  rw [← sum_homogeneousComponent (p k₀), map_sum] at p0
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero p0
  have a1 := fun r => analytic_eval_polynomial_composition (RingHom.id ℂ) (g := fun i u => G u i)
    (fun i u hu => analyticAt_pi_iff.1 (h.cone_eval_polynomial_analytic u hu) i) r
  have a2 : ∀ k, AnalyticOnNhd ℂ (fun u => f u k) U := fun k u hu =>
    analyticAt_pi_iff.1 (cone_eval_polynomial_analytic u hu) k
  refine ⟨fun k => homogeneousComponent d (p k), d, fun _ => homogeneousComponent_isHomogeneous _ _,
    fun e => hd (congrFun e k₀), fun u u1 => ?_⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (ne u u1)
  refine ⟨eval (G u) (homogeneousComponent d (p l)) / f u l, funext fun k => ?_⟩
  have := analytic_identity_on_preconnected h.isOpen h.conn (a2 k₀) (((a2 l).mul (a1 (homogeneousComponent d (p k)))).sub
    ((a2 k).mul (a1 (homogeneousComponent d (p l))))) hu h₀ (fun w period_matrix_col0 between_points_inequality => by
      have := homogeneous_component_vanishes_on_scaled_eval_vanishing_ideal_cone_geometry (q := C (f w l) * p k - C (f w k) * p l) (x := G w) (fun c => by
        refine mul_right_cancel₀ between_points_inequality ?_
        simp only [map_sub, map_mul (eval _) (C _), eval_C]
        linear_combination f w l * p1 w period_matrix_col0 between_points_inequality c k - f w k * p1 w period_matrix_col0 between_points_inequality c l) d
      simp only [map_sub, homogeneousComponent_C_mul, map_mul, eval_C] at this
      exact this) u u1
  change f u l * eval _ _ - f u k * eval _ _ = 0 at this
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hl ⊢
  field_simp
  linear_combination this

end

variable [DecidableEq J]

theorem product_proportionality_componentwise_vanishing_ideal_cone_geometry {P Q : ∀ j, ι j → ℂ} (hP : ∀ j, P j ≠ 0) {c : ℂ}
    (h : (fun y : ∀ j, ι j => ∏ j, P j (y j)) = c • fun y => ∏ j, Q j (y j)) (j : J) :
    ∃ c : ℂ, P j = c • Q j := by
  choose x hx using fun j => Function.ne_iff.1 (hP j)
  refine ⟨c * (∏ k ∈ Finset.univ.erase j, Q k (x k)) / ∏ k ∈ Finset.univ.erase j, P k (x k),
    funext fun i => ?_⟩
  have h0 : ∏ k ∈ Finset.univ.erase j, P k (x k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hx k
  have h1 := congrFun h (Function.update x j i)
  simp only [Pi.smul_apply, smul_eq_mul] at h1 ⊢
  rw [product_update_factorization_complex_exponential_fundamentals P, product_update_factorization_complex_exponential_fundamentals Q] at h1
  field_simp
  linear_combination h1

theorem product_map_preserves_second_predicate (h : multi_cone_structure U g) (h₁ : centralizing_condition U g) :
    centralizing_condition U fun (_ : Unit) u (y : ∀ j, ι j) => ∏ j, g j u (y j) := fun u hu u' hu' H N hN =>
  (h₁ u hu u' hu' (product_proportionality_componentwise_vanishing_ideal_cone_geometry (h.ne u' hu') (H ()).choose_spec) N hN).mono
    fun w ⟨w', period_matrix_col0, between_points_inequality⟩ => ⟨w', period_matrix_col0, fun _ => by
      choose c hc using between_points_inequality
      exact ⟨∏ j, c j, funext fun x => by simp [hc, Finset.prod_mul_distrib]⟩⟩

theorem eval_bind1_product_substitution_vanishing_ideal_cone_geometry (z : (Σ j, ι j) → ℂ) (Q : MvPolynomial (∀ j, ι j) ℂ) :
    eval z (bind₁ (fun y : ∀ j, ι j => ∏ j, X ⟨j, y j⟩) Q) = eval (fun y => ∏ j, z ⟨j, y j⟩) Q := by
  have := eval₂Hom_bind₁ (RingHom.id ℂ) z (fun y : ∀ j, ι j => ∏ j, X ⟨j, y j⟩) Q
  simp only [map_prod, eval₂Hom_X'] at this
  exact this

omit [DecidableEq J]

theorem integral_element_subalgebra (h : multi_cone_structure U g) (h₁ : centralizing_condition U g) (cone_eval_polynomial_analytic : AnalyticOnNhd ℂ f U) (ne : ∀ u ∈ U, f u ≠ 0)
    (h₂ : ∀ u ∈ U, ∀ u' ∈ U, (∀ j, ∃ c : ℂ, g j u = c • g j u') → ∃ c : ℂ, f u = c • f u') :
    entropy_admissibility (RingHom.id ℂ) (fun (u : U) j => g j u) fun u => f u := by
  classical
  intro u₀
  obtain ⟨p, d, p1, p2, two_pow_le_ack_three⟩ := cone_homogeneous_polynomial_factorization (cone_product_analytic h) (product_map_preserves_second_predicate h h₁) cone_eval_polynomial_analytic ne
    (fun u hu u' hu' ⟨c, hc⟩ => h₂ u hu u' hu' (product_proportionality_componentwise_vanishing_ideal_cone_geometry (h.ne u hu) hc)) u₀.2
  refine ⟨fun k => bind₁ (fun y : ∀ j, ι j => ∏ j, X ⟨j, y j⟩) (p k),
    d • ∑ j, Finsupp.single j 1, fun k => ?_, ?_, fun u => ?_⟩
  · beta_reduce
    rw [(p k).as_sum, map_sum]
    refine IsWeightedHomogeneous.sum _ _ _ fun m hm => ?_
    rw [bind₁_monomial, (p1 k).degree_eq_sum_deg_support hm, Finset.sum_smul]
    exact (IsWeightedHomogeneous.prod _ _ _ fun y _ => (IsWeightedHomogeneous.prod _ _ _
      fun j _ => isWeightedHomogeneous_X ℂ _ (⟨j, y j⟩ : Σ j, ι j)).pow _).C_mul _
  · refine fun e => p2 (funext fun k => ?_)
    rw [← eval_bind1_product_substitution_vanishing_ideal_cone_geometry (fun s => g s.1 u₀ s.2) (p k)]
    have := congrFun e k
    exact this
  · obtain ⟨c, hc⟩ := two_pow_le_ack_three u u.2
    refine ⟨c, funext fun k => ?_⟩
    have := congrFun hc k
    rw [← eval_bind1_product_substitution_vanishing_ideal_cone_geometry (fun s => g s.1 u s.2) (p k)] at this
    exact this

end vanishing_ideal_cone_geometry
