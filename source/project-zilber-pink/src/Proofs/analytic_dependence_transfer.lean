import Proofs.cocycle_symmetric_algebra

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.C
open Matrix Complex matrix_quadratic_form_bounds Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem analyticAt_eval_mvPolynomial {κ E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → κ → ℂ} {w : E}
    (h : ∀ i, AnalyticAt ℂ (fun w => f w i) w) (P : MvPolynomial κ ℂ) : AnalyticAt ℂ (fun w => eval (f w) P) w := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact analyticAt_const
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p i a => simp only [map_mul, eval_X]; exact a.mul (h i)
theorem continuous_on_co_map (bound_iterated : germ_valuation_axioms) (M : ℕ) (k : coefficient_sum_type g r M) : ContinuousOn (fun T => co M T k) (extended_siegel_domain g r) :=
  fun T h => (((bound_iterated g r).1 T h).2.2.1 _).continuousAt.continuousWithinAt
theorem ratio_field_extension (unit_shift_lemma : F.base_case_prop) {A κ : Type} [Fintype κ] [TopologicalSpace A] {θ : A → κ → ℂ} {W : Set A}
    (hc : ∀ i, ContinuousOn (fun T => θ T i) W) (ne : ∀ T ∈ W, θ T ≠ 0)
    (d : ∀ T ∈ W, T ∈ closure {x ∈ W | ∀ c₀ c, θ x c / θ x c₀ ∈ F.algebraic_closure_Q_in_C}) : F.homogeneous_span_condition θ F.algebraic_closure_Q_in_C W :=
  (unit_shift_lemma _ _ W θ).2 F.algebraic_closure_Q_in_C W {x ∈ W | ∀ c₀ c, θ x c / θ x c₀ ∈ F.algebraic_closure_Q_in_C} (fun _ h => h.1) (fun x h => ⟨ne x h.1, h.2⟩) (by
    rintro _ ⟨k, P, -, -, rfl⟩ h T hT
    exact closure_minimal (t := {0}) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) isClosed_singleton
      ((((MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 hc) T hT).mono
        fun _ h => h.1).mem_closure_image (d T hT)))
theorem algebraic_dependence_transfer_symmetric_algebra_coefficients {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {K : Subfield ℂ} {a b : A} (h : a ∈ F.unit_avoidance_subset X θ K b) {c₀ : κ}
    (ha : θ a c₀ ≠ 0) : θ b c₀ ≠ 0 ∧ ∀ P, Over K P → eval (F.proportional_entries_from θ c₀ b) P = 0 → eval (F.proportional_entries_from θ c₀ a) P = 0 := by
  have hb : θ b c₀ ≠ 0 := fun e => ha (by
    simpa using h.2 _ ⟨1, MvPolynomial.X c₀, isHomogeneous_X _ _, over_X K c₀, rfl⟩ (by simpa using e))
  refine ⟨hb, fun P o e => ?_⟩
  obtain ⟨n, Q, q_bracket_bound, pm_identity, ev_negation_identity⟩ := of_constant_weight o c₀
  exact (mul_eq_zero.1 ((ev_negation_identity _ ha).symm.trans (h.2 _ ⟨n, Q, q_bracket_bound, pm_identity, rfl⟩
    ((ev_negation_identity _ hb).trans (mul_eq_zero_of_right _ e))))).resolve_left (pow_ne_zero _ ha)
theorem algebraic_dependence_transfer_generalized {A κ ι : Type} {X : Set A} {θ : A → κ → ℂ} {K : Subfield ℂ} {a b : A} (h : a ∈ F.unit_avoidance_subset X θ K b) {c₀ : κ}
    (ha : θ a c₀ ≠ 0) (j : ι → κ) {P : MvPolynomial ι ℂ} (o : Over K P) (e : eval (fun i => θ b (j i) / θ b c₀) P = 0) :
    eval (fun i => θ a (j i) / θ a c₀) P = 0 :=
  (eval_rename j (F.proportional_entries_from θ c₀ a) P).symm.trans
    ((algebraic_dependence_transfer_symmetric_algebra_coefficients h ha).2 _ (over_preserved_by_rename o j) ((eval_rename j (F.proportional_entries_from θ c₀ b) P).trans e))
theorem homogeneous_decomposition_ratio {κ : Type} (P : MvPolynomial κ ℂ) (c₀ : κ) : ∃ (n : ℕ) (Q : MvPolynomial κ ℂ), Q.IsHomogeneous n ∧
    ∀ x : κ → ℂ, eval x Q = 0 ↔ (x c₀ ≠ 0 → eval (fun c => x c / x c₀) P = 0) := by
  obtain ⟨n, Q, q_bracket_bound, -, ev_negation_identity⟩ := of_constant_weight (K := ⊤) (P := P) (fun _ => trivial) c₀
  refine ⟨_, _, (isHomogeneous_X _ c₀).mul q_bracket_bound, fun x => ?_⟩
  by_cases h : x c₀ = 0
  · simp [h]
  · simp [h, ev_negation_identity x h]

variable (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (k : transcendence_rank_axioms_bundle) (bound_iterated : germ_valuation_axioms) {M : ℕ} {𝒯 : Finset (Finset (separating_model_data g M))}
include l bound_iterated in
theorem affine_substitution (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) {𝔥 : Lie (g + r)} {T : triplet_structure (g + r)} (n : compatible_tau_lie 𝔥 T) {c₀ : coefficient_sum_type g r M}
    (h0 : co M T c₀ ≠ 0) {m : ℕ} (e : product_height 𝔥 T = m) : ∃ (Ψ : (Fin m → ℂ) → coefficient_sum_type g r M → ℂ) (ρ : ℝ), 0 < ρ ∧
      Ψ 0 = F.proportional_entries_from (co M) c₀ T ∧ DifferentiableOn ℂ Ψ (Metric.ball 0 ρ) ∧ Function.Injective (fderiv ℂ Ψ 0) ∧
      ∀ w ∈ Metric.ball (0 : Fin m → ℂ) ρ, Ψ w ∈ F.proportional_entries_from (co M) c₀ '' {x ∈ shifted_set 𝔥 T | co M x c₀ ≠ 0} := by
  subst e
  obtain ⟨D, Φ, Ξ, h⟩ := l.chart_existence g r 𝔥 T n
  obtain ⟨op, -, z, e0, im⟩ := h.op
  have mem : ∀ w ∈ D, Φ w ∈ shifted_set 𝔥 T := fun w a => im.le ⟨w, a, rfl⟩
  have analytic : ∀ w ∈ D, ∀ i, AnalyticAt ℂ (fun w => co M (Φ w) i) w := fun w a =>
    coefficient_analytic bound_iterated (fun i j => h.analytic i j w a) (mem w a).1 M
  have ev : ∀ᶠ w in 𝓝 0, w ∈ D ∧ co M (Φ w) c₀ ≠ 0 :=
    Eventually.and (op.mem_nhds z) ((analytic 0 z c₀).continuousAt.eventually_ne (by rwa [e0]))
  obtain ⟨ρ, product_triple_homomorphism, hρ⟩ := Metric.eventually_nhds_iff_ball.1 ev
  have relation_monotone_zero_level : ∀ w ∈ Metric.ball 0 ρ, DifferentiableAt ℂ (fun w => F.proportional_entries_from (co M) c₀ (Φ w)) w := fun w a =>
    differentiableAt_pi.2 fun i => ((analytic w (hρ w a).1 i).div (analytic w (hρ w a).1 c₀) (hρ w a).2).differentiableAt
  refine ⟨_, ρ, product_triple_homomorphism, by rw [e0], fun w a => (relation_monotone_zero_level w a).differentiableWithinAt,
    (injective_iff_map_eq_zero _).2 fun y hy => (injective_iff_map_eq_zero _).1 (h.tan 0 z).1 y ?_,
    fun w a => ⟨_, ⟨mem w (hρ w a).1, (hρ w a).2⟩, rfl⟩⟩
  have L : HasDerivAt (fun t : ℂ => t • y) y 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const y
  replace ev := (show Tendsto (fun t : ℂ => t • y) (𝓝 0) (𝓝 0) by simpa using L.continuousAt.tendsto).eventually ev
  have d1 := (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
    (h.analytic i j 0 z).differentiableAt : DifferentiableAt ℂ (fun w i j => Φ w i j) 0).hasFDerivAt.comp_hasDerivAt_of_eq
      0 L (zero_smul _ _).symm
  have d2 := (relation_monotone_zero_level 0 (Metric.mem_ball_self product_triple_homomorphism)).hasFDerivAt.comp_hasDerivAt_of_eq 0 L (zero_smul _ _).symm
  rw [hy] at d2
  generalize fderiv ℂ (fun w i j => Φ w i j) 0 y = Δ at d1
  have d3 : ∀ i, HasDerivAt (fun t : ℂ => co M (Φ (t • y)) i) (deriv (fun t : ℂ => co M (T + t • Matrix.of Δ) i) 0) 0 :=
    fun i => by
      have a : DifferentiableAt ℂ (fun x : Fin (g + r) → Fin (g + r) → ℂ => co M (Matrix.of x) i) (Matrix.of.symm T) :=
        (((bound_iterated g r).1 T n.1).2.2.1 _).differentiableAt
      have L' : HasDerivAt (fun t : ℂ => Matrix.of.symm T + t • Δ) Δ 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const Δ).const_add (Matrix.of.symm T)
      exact (a.hasFDerivAt.comp_hasDerivAt_of_eq 0 d1 (by simp only [Function.comp, zero_smul, e0]; rfl)).congr_deriv
        (a.hasFDerivAt.comp_hasDerivAt_of_eq 0 L' (by simp)).deriv.symm
  refine graded_alg_hom_iterated.derivative_injectivity T n.1 (Matrix.of Δ) (deriv (fun t : ℂ => co M (T + t • Matrix.of Δ) c₀) 0 / co M T c₀) ?_ fun i => ?_
  · ext i j
    exact (hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 j) i).unique
      ((hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i) j).congr_of_eventuallyEq (ev.mono fun t a => (mem _ a.1).1.1.apply i j))
  · rw [(d3 i).unique (((hasDerivAt_pi.1 d2 i).mul (d3 c₀)).congr_of_eventuallyEq
      (ev.mono fun t a => (div_mul_cancel₀ _ a.2).symm))]
    simp only [Function.comp, zero_smul, e0, F.proportional_entries_from, Pi.zero_apply]
    ring

include G l k bound_iterated in
theorem tendsto_pow_zero_of_eps (graded_alg_hom_iterated : measurable_bounded_measurable_bounded_integrability) (height_of_evaluation : rank_bound_inequality) (bounded_search_existence : refinement_existence) : prop_canonical_bound := by
  intro g r M c 𝒯 hg 𝔥 T a
  classical
  have b := graded_alg_hom_iterated g r M c 𝒯 hg
  have r1 : ∀ x ∈ shifted_set 𝔥 T, rank_in_subset F.algebraic_closure_Q_in_C (co M x) ≤ product_height 𝔥 T := fun x hx => by
    have hm := G.f.exists_reduction g M 𝒯 hg.compatible_structure_canonical_family
    have hs := G.existence_of_torsion_free_subalgebra g M 𝒯 hg.compatible_structure_canonical_family hg.p_adic_main_theorem
    have n0 := hm.ne (delta_i x) hx.1.2
    obtain ⟨c₀, hc⟩ := Function.ne_iff.1 n0
    have e1 := (((((G.f.lie_adjoint_bilinear_forms _ _ _ _ _ hm).2 (hs.sub _ hs.top).2 F.algebraic_closure_Q_in_C inferInstance (delta_i x) hx.1.2).2 c₀ hc).2 _).2
      (((k.hRK _ _ F.algebraic_closure_Q_in_C _ _ n0 n0).1 c₀ hc _).1 le_rfl)).trans (((G.f.height_bound_implies_2 _ _ _ (G.f.dimension_equals_height _ _ _ _ _ hm).1).2.2.2.1 _ _
        ((G.f.gaussian_sum_period_domain_2 _ _ _ _ _ _ _ _ _ hm hs).2.1 F.algebraic_closure_Q_in_C inferInstance (delta_i x) hx.1.2).1).trans
          ((G.f.spec_condition_b_2 g M 𝒯 hg.compatible_structure_canonical_family).2.2 (delta_i x) hx.1.2).2.1.le)
    have e2 := (k.hRK _ _ F.algebraic_closure_Q_in_C _ _ n0 (complement_level_set_sup b hx.1)).2.1
    have g_inverse_lipschitz := height_of_evaluation g r M c 𝒯 hg x hx.1
    have eventually_property_c_at_top := lie_ideal_monotone ((a.kernel_membership_iff_stability.1 hx).point_stabilizer_le_submodule l) x
    have bounded_height_and_index_main_implication := a.rank_formula_two_times_dim l (a.kernel_membership_iff_stability.1 hx)
    omega
  obtain ⟨D, Φ, Ξ, h⟩ := l.chart_existence g r 𝔥 T (a.top_divides_y0 l)
  obtain ⟨op, matrix_map_subtype, z, -, im⟩ := h.op
  have analytic : ∀ P, AnalyticOnNhd ℂ (fun w => eval (co M (Φ w)) P) D := fun P w hw =>
    analyticAt_eval_mvPolynomial (coefficient_analytic bound_iterated (fun i j => h.analytic i j w hw) (im.le ⟨w, hw, rfl⟩).1 M) P
  have : Countable (MvPolynomial (coefficient_sum_type g r M) F.algebraic_closure_Q_in_C) := Cardinal.mk_le_aleph0_iff.1
    (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  obtain ⟨w₀, hw₀, gen⟩ := k.identity_theorem_countable _ D (Set.range fun Q w => eval (co M (Φ w)) (map F.algebraic_closure_Q_in_C.subtype Q)) op
    (matrix_map_subtype.isConnected ⟨0, z⟩) (Set.countable_range _) (by rintro _ ⟨Q, rfl⟩; exact analytic _)
  have m₀ : Φ w₀ ∈ shifted_set 𝔥 T := im.le ⟨_, hw₀, rfl⟩
  have sub : shifted_set 𝔥 T ⊆ F.unit_avoidance_subset (extended_siegel_domain g r) (co M) F.algebraic_closure_Q_in_C (Φ w₀) := fun x hx => ⟨hx.1, by
    rintro _ ⟨n, P, -, o, rfl⟩ e
    obtain ⟨Q, rfl⟩ := over_subfield_iff_liftable.1 o
    obtain ⟨w, hw, rfl⟩ := im.ge hx
    exact gen _ ⟨Q, rfl⟩ e w hw⟩
  have x0 := complement_level_set_sup b m₀.1
  refine ⟨r1, ⟨_, m₀, (r1 _ m₀).antisymm ?_, sub⟩, ratio_field_extension G.f.valuation_bounds_3 (fun i => (continuous_on_co_map bound_iterated M i).mono fun _ h => h.1)
    (fun x h => complement_level_set_sup b h.1) fun x h => a.equivalence_of_members (a.kernel_membership_iff_stability.1 h) ▸ bounded_search_existence g r M c 𝒯 hg 𝔥 x (a.kernel_membership_iff_stability.1 h),
    fun x ⟨⟨U, hU, xU⟩, option_elim_fun⟩ hx => ?_⟩
  · obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (complement_level_set_sup b a.1)
    obtain ⟨Ψ, ρ, product_triple_homomorphism, -, d, inj, mem⟩ := affine_substitution l bound_iterated b (a.top_divides_y0 l) hc rfl
    obtain ⟨j, hj⟩ := G.f.implicit_function_2 _ _ Ψ ρ product_triple_homomorphism d inj
    refine ((k.hRK _ _ F.algebraic_closure_Q_in_C _ _ x0 x0).1 c₀ (algebraic_dependence_transfer_symmetric_algebra_coefficients (sub (y_in _ a.1)) hc).1 _).2
      ⟨j, alg_indep_iff_poly_vanishes.2 fun P o e => hj P fun w hw => ?_⟩
    obtain ⟨y, hy, e'⟩ := mem w hw
    rw [← e']
    exact algebraic_dependence_transfer_generalized (sub hy.1) hy.2 j o e
  choose cc hcc using option_elim_fun
  obtain ⟨c₀, hc⟩ : ∃ c₀, x c₀ ≠ 0 := ⟨_, hcc none⟩
  let A := F.proportional_entries_from (co M) c₀ '' {y ∈ shifted_set 𝔥 T | co M y c₀ ≠ 0}
  have mv : ∀ P, P ∈ vanishingIdeal ℂ A ↔ ∀ y ∈ shifted_set 𝔥 T, co M y c₀ ≠ 0 → eval (F.proportional_entries_from (co M) c₀ y) P = 0 := fun P =>
    ⟨fun h y a b => h _ ⟨y, ⟨a, b⟩, rfl⟩, fun h _ ⟨y, a, e⟩ => e ▸ h y a.1 a.2⟩
  have zeta_eval_triple : ∀ P ∈ vanishingIdeal ℂ A, eval (fun i => x i / x c₀) P = 0 := fun P h =>
    let ⟨n, Q, q_bracket_bound, pm_identity⟩ := homogeneous_decomposition_ratio P c₀
    (pm_identity x).1 (hx n Q q_bracket_bound fun y a => (pm_identity _).2 ((mv P).1 h y a)) hc
  have pr : (vanishingIdeal ℂ A).IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun h => by simpa using zeta_eval_triple 1 h, fun {P P'} h => by
    obtain ⟨n, Q, -, q⟩ := homogeneous_decomposition_ratio P c₀
    obtain ⟨n', Q', -, q'⟩ := homogeneous_decomposition_ratio P' c₀
    refine ((G.f.homogeneous_ideal_membership_2 _ D _ op matrix_map_subtype (analytic Q).differentiableOn).2 _ (analytic Q').differentiableOn fun w hw => ?_).imp
      (fun e => (mv _).2 fun y a => ?_) fun e => (mv _).2 fun y a => ?_
    · rw [mul_eq_zero, q, q', ← imp_or]
      exact fun n => mul_eq_zero.1 ((map_mul _ _ _).symm.trans ((mv _).1 h _ (im.le ⟨w, hw, rfl⟩) n))
    · obtain ⟨w, hw, rfl⟩ := im.ge a; exact (q _).1 (e w hw)
    · obtain ⟨w, hw, rfl⟩ := im.ge a; exact (q' _).1 (e w hw)⟩
  have hh : ∀ y : coefficient_sum_type g r M → ℂ, eval y ((∏ i ∈ U, X (none, i)) * ∏ o, X (o, cc o)) ≠ 0 ↔
      (∀ i ∈ U, y (none, i) ≠ 0) ∧ ∀ o, y (o, cc o) ≠ 0 := fun y => by
    simp only [map_mul, map_prod, eval_X, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff]
  obtain ⟨y, hy, e⟩ := G.f.analytic_dense _ _ ((∏ i ∈ U, X (none, i)) * ∏ o, X (o, cc o)) (product_height 𝔥 T) A pr rfl
    (prime_ideal_aeval_existence pr fun j => by
      by_contra! n
      have c0 : co M (Φ w₀) c₀ ≠ 0 := fun e => pr.1 ((Ideal.eq_top_iff_one _).2 ((mv 1).2 fun y a b =>
        ((algebraic_dependence_transfer_symmetric_algebra_coefficients (sub a) b).1 e).elim))
      have := ((k.hRK _ _ F.algebraic_closure_Q_in_C _ _ x0 x0).1 c₀ c0 _).2 ⟨j, alg_indep_iff_poly_vanishes.2 fun P o e => by_contra fun p => n P p
        ((mv _).2 fun y a b => (eval_rename j (F.proportional_entries_from (co M) c₀ y) P).trans (algebraic_dependence_transfer_generalized (sub a) b j o e))⟩
      have := r1 _ m₀
      omega)
    (fun y hy h0 => by
      obtain ⟨K, K1, K2, base_case_prop⟩ := local_compact_nhds ((MvPolynomial.continuous_eval _).continuousAt.eventually_ne h0)
      obtain ⟨K', s1, s2, cancellation_mod_three⟩ := b.proper K base_case_prop fun y h =>
        ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 ((hh y).1 (K2 h)).1⟩, fun o => ⟨_, ((hh y).1 (K2 h)).2 o⟩⟩
      have : ∀ y, ∃ p, y ∈ K ∩ A → p ∈ K' ∧ p ∈ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔥 T) ∧ ∀ i, co M p i = y i * co M p c₀ := fun y => by
        by_cases h : y ∈ K ∩ A
        swap
        · exact ⟨T, fun a => (h a).elim⟩
        obtain ⟨h, p, hp, rfl⟩ := h
        obtain ⟨γ, hγ, p', hp', rfl⟩ := cancellation_mod_three p hp.1.1 (co M p c₀)⁻¹ (by
          convert h using 1; funext i; exact (div_eq_inv_mul _ _).symm)
        obtain ⟨s, s0, twisted_eval_hom⟩ := ((b.mem γ).1 hγ).2 p' (s1 hp')
        refine ⟨p', fun _ => ⟨hp', ⟨γ⁻¹, inv_mem hγ, _, hp.1, (action_inv_right G l (bounded_element_satisfies_condition l hγ) (s1 hp')).symm⟩, fun i => ?_⟩⟩
        rw [F.proportional_entries_from, proportional_ratios ⟨s, s0, twisted_eval_hom⟩, div_mul_cancel₀ _ (right_ne_zero_of_mul (congrFun twisted_eval_hom c₀ ▸ hp.2))]
      choose p hp using this
      have := mem_closure_iff_nhdsWithin_neBot.1 hy
      have u := Ultrafilter.of_le (𝓝[A] y)
      have ev := Eventually.mono (f := Ultrafilter.of (𝓝[A] y)) (p := (· ∈ K ∩ A))
        (u (inter_mem (nhdsWithin_le_nhds K1) self_mem_nhdsWithin)) hp
      obtain ⟨q, hq, t⟩ := s2.ultrafilter_le_nhds ((Ultrafilter.of (𝓝[A] y)).map p)
        (le_principal_iff.2 (ev.mono fun _ h => h.1))
      have complex_analytic_bound := fun i => (continuous_on_co_map bound_iterated M i q (s1 hq)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨t, ev.mono fun _ h => s1 h.1⟩)
      have e : ∀ i, co M q i = y i * co M q c₀ := fun i => tendsto_nhds_unique (complex_analytic_bound i)
        (((((continuous_apply i).tendsto y).mono_left (u.trans nhdsWithin_le_nhds)).mul (complex_analytic_bound c₀)).congr'
          (ev.mono fun _ h => (h.2.2 i).symm))
      have q0 : co M q c₀ ≠ 0 := fun n => complement_level_set_sup b (s1 hq) (funext fun i => by rw [e, n, mul_zero]; rfl)
      obtain ⟨γ, hγ, q', hq', rfl⟩ := (l.approx_eigen_valuation g r).2.2 _ 𝔥 T (fun γ => bounded_element_satisfies_condition l) a q (s1 hq)
        (mem_closure_of_tendsto t (ev.mono fun _ h => h.2.1))
      obtain ⟨s, s0, twisted_eval_hom⟩ := ((b.mem γ).1 hγ).2 q' hq'.1
      exact ⟨q', ⟨hq', right_ne_zero_of_mul (congrFun twisted_eval_hom c₀ ▸ q0)⟩, funext fun i => by
        rw [F.proportional_entries_from, ← proportional_ratios ⟨s, s0, twisted_eval_hom⟩, e i, mul_div_cancel_right₀ _ q0]⟩)
    (by
      rintro _ ⟨y, hy, rfl⟩ -
      have := affine_substitution l bound_iterated b ((a.kernel_membership_iff_stability.1 hy.1).top_divides_y0 l) hy.2 (a.rank_formula_two_times_dim l (a.kernel_membership_iff_stability.1 hy.1))
      rwa [a.equivalence_of_members (a.kernel_membership_iff_stability.1 hy.1)] at this)
    _ zeta_eval_triple ((hh _).2 ⟨fun i h => div_ne_zero (Finset.prod_ne_zero_iff.1 xU i h) hc, fun o => div_ne_zero (hcc o) hc⟩)
  refine ⟨y, hy.1, x c₀ / co M y c₀, div_ne_zero hc hy.2, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show co M y i / co M y c₀ = _ from congrFun e i, div_mul_cancel₀ _ hc]

include G l in
theorem lie_subalgebra_existence_symmetric_algebra_coefficients : ∃ (𝔭 : Lie (g + r)) (T : triplet_structure (g + r)), good_sequence_properties 𝔭 T ∧ shifted_set 𝔭 T = extended_siegel_domain g r ∧ ∀ A, is_block_upper_triangular A → A ∈ 𝔭 := by
  obtain ⟨𝔭, hp, h⟩ := (l.orbit_stabilizer_axioms_2 g r).2.1
  obtain ⟨τ, hτ⟩ := (G.f.complexification_tensor_lift g).2.2.2
  have m := ((l.orbit_decomposition_axioms_2 g r).2.1 τ hτ 0 0 isSymm_zero).1
  exact ⟨𝔭, _, (h _ m).1, (h _ m).2.1, fun A => (hp A).2⟩

include G l in
theorem bounded_composition_growth (graded_alg_hom_iterated : measurable_bounded_measurable_bounded_integrability) (cl : prop_canonical_bound) : m_property := by
  intro g r M c 𝒯 hg
  classical
  have b := graded_alg_hom_iterated g r M c 𝒯 hg
  obtain ⟨𝔭, T, a, e, -⟩ := lie_subalgebra_existence_symmetric_algebra_coefficients G l (g := g) (r := r)
  obtain ⟨-, -, d, im⟩ := cl g r M c 𝒯 hg 𝔭 T a
  rw [e] at d im
  refine ⟨⟨Finset.univ.filter fun V => ∀ x : coefficient_sum_type g r M → ℂ, ∏ i ∈ V, x i ≠ 0 → bounded_prime_predicate 𝒯 x, fun x h => complement_level_set_sup b h,
    fun x h => ⟨Finset.univ.filter fun i => co M x i ≠ 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun y hy => ?_⟩,
      Finset.prod_ne_zero_iff.2 fun i h => (Finset.mem_filter.1 h).2⟩,
    fun x _ ⟨V, h1, h2⟩ => im x ((Finset.mem_filter.1 h1).2 x h2)⟩, d⟩
  have : ∀ i, co M x i ≠ 0 → y i ≠ 0 := fun i h =>
    Finset.prod_ne_zero_iff.1 hy i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  obtain ⟨⟨U, hU, h1⟩, h2⟩ := b.off x h
  exact ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun i h => this _ (Finset.prod_ne_zero_iff.1 h1 i h)⟩,
    fun o => (h2 o).imp fun _ => this _⟩

end theta_series_lie_algebra.C
