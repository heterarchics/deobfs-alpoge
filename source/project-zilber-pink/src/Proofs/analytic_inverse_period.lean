import Proofs.automorphic_transfer_framework
import Proofs.analytic_branch_covering
import Proofs.uniform_norm_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_solution.P
open matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra.good_uniformization_hypotheses
open theta_series_lie_algebra.good_uniformization_hypotheses.P (polynomial_annihilator_on_nonzero_locus analyticAt_eval_mvPolynomial polynomial_of_analytic_is_analytic analytic_family_reindex_equiv_no_phi analytic_family_reindex_equiv mv_poly_vanishes_near_point polynomial_divisibility_vanishing)
open Matrix Complex Filter Topology Metric
variable {G : main_structure_unitary_approximation_setup} {m : Type} [Fintype m] (U : proper_analytic_action_data G m)

theorem analytic_function_constant_on_lifts {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (full_point G d e)} {Γ : Subgroup (multiplicative_submultiplicative G)}
    (hS : good_set_conditions h S Γ) (F : full_point G d e → ℂ) (hA : ∀ p ∈ S, AnalyticAt ℂ F p) (hF : ∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, fiber_action_on_point γ p.2) = F p)
    (hE : ∀ β, Lift h S β → has_exponential_bound fun u => F (β u)) : algebraic_dependence_symmetric_matrix_foundation S Prod.fst F := by
  obtain ⟨P, P0, hP⟩ := polynomial_annihilator_on_nonzero_locus h (fiber_image_set_finite_branch_covering S F) (nonvanishing_set_connected_group_action_analytic_solution d h hS.ne) (fun w hw => by
    obtain ⟨r, hr, 𝓑, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := local_finite_branch_decomposition hS hF hw
    refine ⟨r, hr, _, bound_iterated.image _, ?_, card_le_two_pow_T⟩
    rintro _ ⟨σ, hσ, rfl⟩ x hx
    exact AnalyticAt.comp (g := F) (f := fun y => (y, σ y)) (hA _ ((k_leq_R_bound σ hσ).2 x hx))
      (analyticAt_id.prod ((k_leq_R_bound σ hσ).1 x hx))) fun a ha => by
    obtain ⟨𝓑, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := finite_basis_lift_existence finite_branch_cover_group_action_analytic_solution_3 hS hF ha
    choose! C hC using fun β (hβ : β ∈ 𝓑) => hE β (k_leq_R_bound β hβ)
    obtain ⟨M, hM⟩ := (bound_iterated.image C).bddAbove
    refine ⟨|M|, fun u u1 double_submodule_via_product v boolean_component_weight => ?_⟩
    obtain ⟨β, hβ, rfl⟩ := card_le_two_pow_T u (by linarith) v boolean_component_weight
    have := (hM ⟨β, hβ, rfl⟩).trans (le_abs_self M)
    exact (hC β hβ u u1 double_submodule_via_product).trans (mul_le_mul this (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right this (by linarith))) (Real.exp_pos _).le (abs_nonneg M))
  exact ⟨P, P0, fun p hp => hP p.1 (hS.mem p hp).1 _ ⟨p.2, hp, rfl⟩⟩

theorem analytic_at_section_map_exponential_growth_bounds_2 (f : finset_inr_univ G → m) {v : upper_triangle_function G} (boolean_component_weight : v ∈ U.Ω) : AnalyticAt ℂ (fun y p => U.x y (f p)) v :=
  AnalyticAt.pi fun p => analyticAt_pi_iff.1 (U.analytic v boolean_component_weight) (f p)

theorem inverse_satisfies_growth (f : finset_inr_univ G → m) {v : upper_triangle_function G} (boolean_component_weight : v ∈ U.Ω)
    (hi : Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v)) : ∃ ψ : upper_triangle_function G → upper_triangle_function G,
    (∀ᶠ y in 𝓝 v, ψ (fun p => U.x y (f p)) = y) ∧
    ∀ᶠ z in 𝓝 (fun p => U.x v (f p)), AnalyticAt ℂ ψ z ∧ ψ z ∈ U.Ω ∧ (fun p => U.x (ψ z) (f p)) = z := by
  obtain ⟨ψ, a1, a2, a3⟩ := analytic_inverse_function_theorem_proof _ _ v (analytic_at_section_map_exponential_growth_bounds_2 U f boolean_component_weight) hi
  refine ⟨ψ, a2, a1.eventually_analyticAt.and (Filter.Eventually.and ?_ a3)⟩
  exact a1.continuousAt.eventually (U.isOpen.mem_nhds (by rw [a2.self_of_nhds]; exact boolean_component_weight))

theorem zero_set_periodic_point_existence (fill : matrix_quadratic_form_bounds.analytic_zariski_dense_extension) (f : finset_inr_univ G → m) (hc : IsPreconnected U.Ω) {v1} (hv1 : v1 ∈ U.Ω)
    (hi : Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1))
    (hx : ∀ j, algebraic_dependence_symmetric_matrix_foundation U.Ω (fun v p => U.x v (f p)) fun v => U.x v j) : ∃ P, ideal_is_prime_zero_locus U P := by
  have mem : ∀ R, R ∈ MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω) ↔ ∀ v ∈ U.Ω, MvPolynomial.eval (U.x v) R = 0 :=
    fun R => by simp [MvPolynomial.mem_vanishingIdeal_iff]
  have pr : (MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω)).IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).2 fun k => by simpa using (mem _).1 k v1 hv1, fun {a b} k => ?_⟩
    rw [mem, mem, or_iff_not_imp_left]
    intro ha
    obtain ⟨v, boolean_component_weight, h0⟩ : ∃ v ∈ U.Ω, MvPolynomial.eval (U.x v) a ≠ 0 := by simpa using ha
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun y => MvPolynomial.eval (U.x y) b) (fun y hy => analyticAt_eval_mvPolynomial (U.analytic y hy) b) hc boolean_component_weight ?_
    filter_upwards [(analyticAt_eval_mvPolynomial (U.analytic v boolean_component_weight) a).continuousAt.eventually_ne h0, U.isOpen.mem_nhds boolean_component_weight] with y one_le_y_x y2
    have := (mem _).1 k y y2
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_left one_le_y_x
  have sub : U.x '' U.Ω ⊆ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω)) :=
    MvPolynomial.zeroLocus_vanishingIdeal_le _
  let e := (Fintype.equivFin (finset_inr_univ G)).symm
  refine ⟨_, pr, Set.Subset.antisymm (fun z hz => fill m _ 1 (Fintype.card (finset_inr_univ G)) _ pr rfl
    (prime_ideal_projection_property_holds_group_action_analytic_solution m _ _ (f ∘ e) pr (analytic_family_reindex_equiv_no_phi (ξ := fun z => z ∘ f) (fun R hR => ?_) e)
      fun j => analytic_family_reindex_equiv (ξ := fun z => z ∘ f) ?_ e).2 (fun y hy _ => ?_) ?_ z hz (by simp)) sub⟩
  · obtain ⟨ψ, -, a⟩ := inverse_satisfies_growth U f hv1 hi
    refine mv_poly_vanishes_near_point (a.mono fun y hy => ?_)
    rw [← hy.2.2]
    exact hR _ (sub ⟨_, hy.2.1, rfl⟩)
  · obtain ⟨P, P0, hP⟩ := hx j
    have ev : ∀ y : m → ℂ, eval_mod_p P (y ∘ f) (y j) = MvPolynomial.eval y
        (P.eval₂ (MvPolynomial.rename f).toRingHom (MvPolynomial.X j)) := fun y => by
      rw [Polynomial.hom_eval₂, eval_mod_p, Polynomial.eval_map, MvPolynomial.eval_X]
      congr 1
      ext <;> simp
    refine ⟨P, P0, fun y hy => ?_⟩
    rw [ev]
    refine (MvPolynomial.mem_zeroLocus_iff.1 hy) _ ((mem _).2 fun v boolean_component_weight => ?_)
    rw [← ev]
    exact hP v boolean_component_weight
  · obtain ⟨K, a1, a2, a3⟩ := U.proper _ (isCompact_closedBall y 1)
    have cl := (a2.image_of_continuousOn (U.analytic.continuousOn.mono a1)).isClosed
    refine Set.image_mono a1 (cl.closure_subset_iff.2 ?_
      ((isOpen_ball (x := y) (ε := 1)).inter_closure ⟨mem_ball_self one_pos, hy⟩))
    rintro _ ⟨b, v, boolean_component_weight, rfl⟩
    obtain ⟨γ, hγ, k⟩ := a3 v boolean_component_weight (ball_subset_closedBall b)
    exact ⟨_, k, (U.u_range_countable γ hγ v boolean_component_weight).2⟩
  · rintro _ ⟨v, boolean_component_weight, rfl⟩ -
    let L : (Fin (Fintype.card (finset_inr_univ G)) → ℂ) →L[ℂ] upper_triangle_function G :=
      ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (e.symm p)
    have hl : ∀ w, HasFDerivAt (fun w => v + L w) L w := fun w => L.hasFDerivAt.const_add v
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
      ((hl 0).continuousAt.eventually (U.isOpen.mem_nhds (by simpa using boolean_component_weight)))
    refine ⟨fun w => U.x (v + L w), r, hr, by simp, fun w hw =>
      ((U.analytic _ (hb w hw)).differentiableAt.comp w (hl w).differentiableAt).differentiableWithinAt, ?_,
      fun w hw => ⟨_, hb w hw, rfl⟩⟩
    have d1 := (U.analytic v boolean_component_weight).differentiableAt.hasFDerivAt
    have d2 : HasFDerivAt (fun w => U.x (v + L w)) ((fderiv ℂ U.x v).comp L) 0 :=
      HasFDerivAt.comp (g := U.x) 0 (by simpa using d1) (hl 0)
    obtain ⟨f', i_two_ge_one⟩ := U.derivative_injectivity v boolean_component_weight
    have d3 := ((ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : m => ℂ)
      (f' p)).hasFDerivAt.comp v d1).fderiv
    rw [show fderiv ℂ (fun y p => U.x y (f' p)) v = _ from d3] at i_two_ge_one
    rw [d2.fderiv]
    intro a b k
    have matrix_right_inverse : fderiv ℂ U.x v (L a) = fderiv ℂ U.x v (L b) := k
    have matrix_left_inverse : L a = L b := i_two_ge_one (by simp only [ContinuousLinearMap.comp_apply, matrix_right_inverse])
    funext i
    simpa [L] using congrFun matrix_left_inverse (e i)

theorem is_algebraic_transfer {P} (f : finset_inr_univ G → m) (one_point_weighted_sum_probabilistic_independence_bounds : ideal_is_prime_zero_locus U P) (hc : IsPreconnected U.Ω) {v1} (hv1 : v1 ∈ U.Ω)
    (hi : Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1)) {φ} (hφ : AnalyticOnNhd ℂ φ U.Ω)
    (hinv : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (extend_action γ v) = φ v) (ht : chain_and_tails_property U φ) : algebraic_dependence_symmetric_matrix_foundation U.Ω (fun v p => U.x v (f p)) φ := by
  choose R pair_relation_def hR using etale_nonvanishing_coefficient finite_algebraic_independence_extraction_theorem common_multiple_existence_proof lifting_property_holds_group_action_analytic_solution prime_ideal_projection_property_holds_group_action_analytic_solution analytic_section_property_holds_group_action_analytic_solution G m U P f one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨Q, hQ⟩ := common_multiple_existence_proof _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [pair_relation_def j, j.elim])
  have unique_solution_bound : ∀ p ∈ analytic_solution_set U Q, sub_equiv_inductive U Q p.1 p.2 := fun p ⟨σ, _, a, b⟩ => a ▸ b.self_of_nhds
  obtain ⟨T, spec_condition_a, hT⟩ := analytic_function_constant_on_lifts (mod3_specialization_property_proof G m _ Empty U Q) (fun p => φ p.2.1)
    (fun p hp => AnalyticAt.comp (g := φ) (f := fun p : full_point G (finset_inr_univ G) Empty => p.2.1) (hφ _ (unique_solution_bound p hp).2.1)
      (analyticAt_fst.comp analyticAt_snd))
    (fun γ hγ p hp => hinv γ hγ _ (unique_solution_bound p hp).2.1) fun β hβ => ht _ (factorization_exponent_stability_result G m _ Empty U Q _ β unique_solution_bound hβ).1
  refine ⟨Polynomial.C Q.h * T, mul_ne_zero (Polynomial.C_ne_zero.2 Q.ne) spec_condition_a,
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun v => eval_mod_p (Polynomial.C Q.h * T) (fun p => U.x v (f p)) (φ v))
      (fun v boolean_component_weight => polynomial_of_analytic_is_analytic (analytic_at_section_map_exponential_growth_bounds_2 U f boolean_component_weight) (hφ v boolean_component_weight) _) hc hv1 ?_⟩
  obtain ⟨ψ, a1, a2⟩ := inverse_satisfies_growth U f hv1 hi
  filter_upwards [a1, (analytic_at_section_map_exponential_growth_bounds_2 U f hv1).continuousAt.eventually a2.eventually_nhds] with v bound_iterated k_leq_R_bound
  simp only [eval_mod_p, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, Pi.zero_apply,
    mul_eq_zero, or_iff_not_imp_left]
  intro h0
  refine hT (fun p => U.x v (f p), v, Empty.elim) ⟨fun w => (ψ w, Empty.elim),
    k_leq_R_bound.self_of_nhds.1.prod analyticAt_const, by simp only [bound_iterated], ?_⟩
  filter_upwards [k_leq_R_bound, (MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne h0] with w c1 c2
  refine ⟨c2, c1.2.1, ?_⟩
  rintro (j | j)
  · obtain ⟨_, _, k⟩ := hQ (.inl j)
    have := hR j _ c1.2.1
    simp only [c1.2.2] at this
    exact polynomial_divisibility_vanishing k this
  · exact j.elim

theorem property_from_element (fill : matrix_quadratic_form_bounds.analytic_zariski_dense_extension) : automorphic_transfer_framework.evaluation_range_property := by
  intro G m _ U P Λ φ one_point_weighted_sum_probabilistic_independence_bounds hc le proper_subgroup_existence analytic inv ht
  obtain ⟨v, boolean_component_weight⟩ : U.Ω.Nonempty := Set.nonempty_iff_ne_empty.2 fun e => one_point_weighted_sum_probabilistic_independence_bounds.1.ne_top (Ideal.radical_eq_top.1 (by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ), one_point_weighted_sum_probabilistic_independence_bounds.2, e, Set.image_empty, MvPolynomial.vanishingIdeal_empty]))
  obtain ⟨f, hf⟩ := U.derivative_injectivity v boolean_component_weight
  let V : proper_analytic_action_data G m := ⟨Λ, U.Ω, U.x, U.isOpen, fun γ h => U.unit_sum_preservation_hypothesis_r3 γ (le h), fun γ h => U.u_range_countable γ (le h), U.analytic, U.derivative_injectivity, fun K k => by
    obtain ⟨K', a, b, c⟩ := U.proper K k
    refine ⟨⋃ q : U.Γ ⧸ Λ.subgroupOf U.Γ, extend_action (q.out⁻¹).1 '' K', Set.iUnion_subset fun q => Set.image_subset_iff.2 fun y h =>
      (U.u_range_countable _ (q.out⁻¹).2 y (a h)).1, isCompact_iUnion fun q => b.image_of_continuousOn fun y h =>
        ((prove_group_action_analyticity G y).2 _ (U.unit_sum_preservation_hypothesis_r3 _ (q.out⁻¹).2 y (a h))).1.continuousAt.continuousWithinAt, fun y h h' => ?_⟩
    obtain ⟨γ, i, j⟩ := c y h h'
    obtain ⟨s, e⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf U.Γ) ⟨γ, i⟩
    refine ⟨_, Λ.inv_mem s.2, Set.mem_iUnion.2 ⟨QuotientGroup.mk ⟨γ, i⟩, _, j, ?_⟩⟩
    rw [← (((prove_group_action_analyticity G y).2 γ (U.unit_sum_preservation_hypothesis_r3 γ i y h)).2.2.2 _).2, e]
    simp⟩
  let V' : proper_analytic_action_data G (Option m) := ⟨Λ, U.Ω, fun v o => o.elim (φ v) (U.x v), U.isOpen, V.unit_sum_preservation_hypothesis_r3, fun γ h y i =>
    ⟨(V.u_range_countable γ h y i).1, by rw [inv γ h y i, (U.u_range_countable γ (le h) y i).2]⟩, fun y i => analyticAt_pi_iff.2
      (Option.rec (analytic y i) (analyticAt_pi_iff.1 (U.analytic y i))), fun y i => (U.derivative_injectivity y i).elim fun f h => ⟨some ∘ f, h⟩, fun K k =>
    (V.proper _ (k.image (continuous_pi fun j => continuous_apply (some j)))).imp fun _ h =>
      ⟨h.1, h.2.1, fun y i j => h.2.2 y i ⟨_, j, rfl⟩⟩⟩
  exact ⟨V', rfl, rfl, rfl, zero_set_periodic_point_existence V' fill (some ∘ f) hc boolean_component_weight hf
    (Option.rec (is_algebraic_transfer V f one_point_weighted_sum_probabilistic_independence_bounds hc boolean_component_weight hf analytic inv ht) (etale_nonvanishing_coefficient finite_algebraic_independence_extraction_theorem common_multiple_existence_proof lifting_property_holds_group_action_analytic_solution prime_ideal_projection_property_holds_group_action_analytic_solution analytic_section_property_holds_group_action_analytic_solution G m U P f one_point_weighted_sum_probabilistic_independence_bounds))⟩
end almost_complex_lattice_automorphic.group_action_analytic_solution.P
