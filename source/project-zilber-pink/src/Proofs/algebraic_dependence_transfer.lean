import Mathlib
import Proofs.lie_theoretic_analytic_solution
import Proofs.linear_map_frechet_deriv
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses.symmetric_maps_and_von_mangoldt_structure
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

open MvPolynomial (eval monomial rename)

section
variable {X ι n : Type} {𝒩 : Subring (X → ℂ)}
theorem finite_sum_preserves_class (s : Finset ι) {f : ι → X → ℂ} (h : ∀ i, f i ∈ 𝒩) : (fun w => ∑ i ∈ s, f i w) ∈ 𝒩 := by
  have h1 := 𝒩.sum_mem (t := s) fun i _ => h i
  rwa [Finset.sum_fn] at h1
theorem reversed_projection [Fintype ι] {K : Subfield ℂ} (hK : ∀ t ∈ K, (fun _ => t) ∈ 𝒩) {φ : X → ι → ℂ}
    (h : ∀ i, (fun w => φ w i) ∈ 𝒩) {R : MvPolynomial ι ℂ} (hR : Over K R) : (fun w => eval (φ w) R) ∈ 𝒩 := by
  simp only [MvPolynomial.eval_eq']
  refine finite_sum_preserves_class _ fun α => 𝒩.mul_mem (hK _ (hR α)) ?_
  have h1 := 𝒩.prod_mem (t := Finset.univ) fun i _ => 𝒩.pow_mem (h i) (α i)
  rwa [Finset.prod_fn] at h1
theorem det_and_adjugate_preserve_class [Fintype n] [DecidableEq n] {N : X → Matrix n n ℂ} (h : ∀ i j, (fun x => N x i j) ∈ 𝒩) :
    (fun x => (N x).det) ∈ 𝒩 ∧ ∀ i j, (fun x => (N x).adjugate i j) ∈ 𝒩 := by
  let N' : Matrix n n 𝒩 := of fun i j => ⟨_, h i j⟩
  let φ : X → 𝒩 →+* ℂ := fun x => (Pi.evalRingHom _ x).comp 𝒩.subtype
  refine ⟨?_, fun i j => ?_⟩
  · convert N'.det.2 using 1
    exact funext fun x => ((φ x).map_det N').symm
  · convert (N'.adjugate i j).2 using 1
    exact funext fun x => (congrFun (congrFun ((φ x).map_adjugate N') i) j).symm
end

theorem algebraic_independent_eval_nonzero_symmetric_maps_and_von_mangoldt_structure {d : Type} {K : Subfield ℂ} {a : d → ℂ} (ha : AlgebraicIndependent K a) {h : MvPolynomial d ℂ}
    (hK : Over K h) (h0 : h ≠ 0) : eval a h ≠ 0 := fun e => by
  have e1 : MvPolynomial.map (algebraMap K ℂ) (∑ α ∈ h.support, monomial α (⟨_, hK α⟩ : K)) = h := by
    simp only [map_sum, MvPolynomial.map_monomial]
    exact h.as_sum.symm
  rw [← e1, MvPolynomial.eval_map] at e
  rw [algebraicIndependent_iff.1 ha _ e, map_zero] at e1
  exact h0 e1.symm

theorem algebraic_dependent_via_inl {d1 d2 : Type} {K : Subfield ℂ} {a : d1 ⊕ d2 → ℂ} {t : ℂ} (h : is_over_subfield_at_point K (a ∘ .inl) t) : is_over_subfield_at_point K a t := by
  obtain ⟨P, h0, h1, h2⟩ := h
  refine ⟨P.map (rename (R := ℂ) Sum.inl).toRingHom,
    (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective _ Sum.inl_injective)).2 h0, fun k α => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    change (rename Sum.inl (P.coeff k)).coeff α ∈ K
    by_cases e : (rename Sum.inl (P.coeff k)).coeff α = 0
    · rw [e]; exact K.zero_mem
    obtain ⟨u, rfl, -⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ e
    rw [MvPolynomial.coeff_rename_mapDomain _ Sum.inl_injective]
    exact h1 k u
  · rw [← h2, eval_mod_p, eval_mod_p, Polynomial.map_map]
    congr 2
    exact RingHom.ext fun R => MvPolynomial.eval_rename _ _ R

theorem algebraic_dependent_local_congr {d : Type} [Fintype d] {K : Subfield ℂ} {a : d → ℂ} {ψ ψ' : (d → ℂ) → ℂ} (h : analytic_over_subfield K a ψ)
    (e : ∀ᶠ w in 𝓝 a, ψ w = ψ' w) : analytic_over_subfield K a ψ' :=
  let ⟨h1, P, h2, h3, h4⟩ := h
  ⟨h1.congr e, P, h2, h3, (h4.and e).mono fun _ hw => hw.2 ▸ hw.1⟩

theorem existence_of_pqc_system (c0 : matrix_quadratic_form_bounds.good_uniformization_hypotheses.eigenvalue_bound_set) (polynomial_factorization_with_bezout_opaque : nonsingular_extension_property) {d ι : Type} [Fintype d] [Fintype ι] {K : Subfield ℂ} {a : d → ℂ}
    (ha : AlgebraicIndependent K a) (t : ι → ℂ) (ht : ∀ j, is_over_subfield_at_point K a (t j)) :
    ∃ (Q : bezout_coprime_data d ι) (φ : (d → ℂ) → ι → ℂ), eval a Q.h ≠ 0 ∧ φ a = t ∧ ∀ j, all_coeffs_over_subfield K (Q.P j) ∧
      analytic_over_subfield K a (fun w => φ w j) ∧ ∀ᶠ w in 𝓝 a, eval_mod_p (Q.P j) w (φ w j) = 0 := by
  choose P h0 h1 h2 using ht
  obtain ⟨Q, q_bracket_bound, pm_identity⟩ := polynomial_factorization_with_bezout_opaque d ι K P fun j => ⟨h0 j, h1 j⟩
  have ev_negation_identity := algebraic_independent_eval_nonzero_symmetric_maps_and_von_mangoldt_structure ha q_bracket_bound Q.ne
  have r1 : ∀ j, eval_mod_p (Q.P j) a (t j) = 0 := fun j => by
    obtain ⟨n, -, R, e⟩ := (pm_identity j).2.1
    have e1 := congrArg (fun S => eval_mod_p S a (t j)) e
    have e2 : (Polynomial.map (eval a) (P j)).eval (t j) = 0 := h2 j
    simp only [eval_mod_p, Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul, e2,
      zero_mul] at e1
    exact pow_eq_zero_iff'.1 e1 |>.1
  have r2 : ∀ j, eval_mod_p (Polynomial.derivative (Q.P j)) a (t j) ≠ 0 := fun j e => by
    obtain ⟨u, v, e0⟩ := Q.sep j
    have e1 := congrArg (fun S => eval_mod_p S a (t j)) e0
    have e2 := r1 j
    unfold eval_mod_p at e e1 e2
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul, e, e2, mul_zero,
      add_zero, Polynomial.map_C, Polynomial.eval_C] at e1
    exact ev_negation_identity e1.symm
  choose φ p1 p2 two_pow_le_ack_three _ using fun j => c0 d _ a _ (r1 j) (r2 j)
  exact ⟨Q, fun w j => φ j w, ev_negation_identity, funext p2, fun j => ⟨(pm_identity j).1, ⟨p1 j, _, fun e => r2 j (by simp [e, eval_mod_p]), (pm_identity j).1,
    two_pow_le_ack_three j⟩, two_pow_le_ack_three j⟩⟩

theorem algebraic_transfer_implication_instance : algebraic_transfer_implication := by
  intro u1 double_submodule_via_product c0 square_cubic_bound hypothesis_for_derivative_vanishing_2 polynomial_factorization_with_bezout_opaque noetherian_implies_factorization_opaque exists_extension_of_ring_hom_to_field G m d1 d2 _ _ _ _ _ U v1 C K 𝒢 a σ y v boolean_component_weight sep full fin matrix_compatibility_under_map zero_set_periodic_point_existence ha hσ hx hy differentiability_of_matrix_determinant flag
  obtain ⟨𝒩, hN, hK, hX, h⟩ := noetherian_implies_factorization_opaque _ K a ha
  have analytic : ∀ φ ∈ 𝒩, AnalyticAt ℂ φ a := fun φ hφ => ((hN φ).1 hφ).1
  have flat : ∀ ψ ∈ 𝒩, is_over_subfield_at_point K (a ∘ .inl) (ψ a) → ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ ψ a z = 0 := by
    intro ψ hψ ⟨P, p0, p1, p2⟩
    have h1 : (fun w : d1 ⊕ d2 → ℂ => eval_mod_p P (fun i => w (.inl i)) (ψ w)) ∈ 𝒩 := by
      simp only [eval_mod_p, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      exact finite_sum_preserves_class _ fun k => 𝒩.mul_mem (reversed_projection hK (fun i => hX _) (p1 k)) (𝒩.pow_mem hψ k)
    obtain ⟨D, d1, d2, d3⟩ := _root_.eventually_nhds_iff.1
      (((h _ h1).2.2.1 p2).and (analytic ψ hψ).eventually_analyticAt)
    exact square_cubic_bound.2 _ _ D ψ d2 (fun w hw => (d1 w hw).2) ⟨P, p0, fun w hw => (d1 w hw).1⟩ a d3
  obtain ⟨Q, φ, q_bracket_bound, pm_identity, ev_negation_identity⟩ := existence_of_pqc_system c0 polynomial_factorization_with_bezout_opaque ha (Sum.elim (U.x v) fun x : topologically_generates G × topologically_generates G => y x.1 x.2)
    (by rintro (j | j); exacts [algebraic_dependent_via_inl (hx j), hy _ _])
  obtain ⟨Q', τ, -, t2, sum_bounded_by_next_growth⟩ := existence_of_pqc_system c0 polynomial_factorization_with_bezout_opaque ha σ fun p => algebraic_dependent_via_inl (hσ p)
  have h_matrix_div_result : ∀ p, (fun w => τ w p) ∈ 𝒩 := fun p => (hN _).2 (sum_bounded_by_next_growth p).2.1
  obtain ⟨ξ, hξ⟩ : ∃ ξ : (d1 ⊕ d2 → ℂ) → m → ℂ, ∀ w j, ξ w j = φ w (.inl j) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨gl_int_to_matrix_R, hgm⟩ : ∃ gl_int_to_matrix_R : (d1 ⊕ d2 → ℂ) → matrix_over G ℂ, ∀ w i j, gl_int_to_matrix_R w i j = φ w (.inr (i, j)) :=
    ⟨fun w => of fun i j => φ w (.inr (i, j)), fun _ _ _ => rfl⟩
  have h_norm_sq_3 : ∀ j, (fun w => ξ w j) ∈ 𝒩 := fun j => by simp only [hξ]; exact (hN _).2 (ev_negation_identity _).2.1
  have star_pair_index : ∀ i j, (fun w => gl_int_to_matrix_R w i j) ∈ 𝒩 := fun i j => by simp only [hgm]; exact (hN _).2 (ev_negation_identity _).2.1
  have w_val_2 : ξ a = U.x v := funext fun j => by rw [hξ, pm_identity]; rfl
  have ga : gl_int_to_matrix_R a = y := Matrix.ext fun i j => by rw [hgm, pm_identity]; rfl
  obtain ⟨hW, hμ⟩ := full.all
  obtain ⟨ψ, l1, choice_q_H_pi_bound, m_divisible_by_three⟩ := exists_extension_of_ring_hom_to_field G m U C.f sep v boolean_component_weight (C.p_adic_lift_bound v (hW ▸ boolean_component_weight))
  rw [← w_val_2] at l1 choice_q_H_pi_bound m_divisible_by_three
  have h_intro_param_3 : AnalyticAt ℂ ξ a := analyticAt_pi_iff.2 fun j => analytic _ (h_norm_sq_3 j)
  have xi_compose_f_analytic : AnalyticAt ℂ (fun w => ξ w ∘ C.f) a := analyticAt_pi_iff.2 fun p => analytic _ (h_norm_sq_3 (C.f p))
  obtain ⟨s, hs⟩ : ∃ s : (d1 ⊕ d2 → ℂ) → upper_triangle_function G, s = ψ ∘ fun w => ξ w ∘ C.f := ⟨_, rfl⟩
  have as : AnalyticAt ℂ s a := hs ▸ l1.comp (f := fun w => ξ w ∘ C.f) xi_compose_f_analytic
  have property_B_monotone_in_R : s a = v := by rw [hs]; exact choice_q_H_pi_bound
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ z, z ∈ U.x '' U.Ω ↔ ∀ P ∈ 𝒢, eval z P = 0 := fun z => by
    rw [← zero_set_periodic_point_existence.2, MvPolynomial.zeroLocus_span]; rfl
  have e1 : ∀ᶠ w in 𝓝 a, U.x (s w) = ξ w := by
    filter_upwards [h_intro_param_3.continuousAt.eventually m_divisible_by_three, fin.eventually_all.2 fun P hP =>
      (h _ (reversed_projection hK h_norm_sq_3 (matrix_compatibility_under_map P hP))).2.2.1 ((one_point_weighted_sum_probabilistic_independence_bounds _).1 ⟨v, boolean_component_weight, w_val_2.symm⟩ P hP)] with w matrix_right_inverse matrix_left_inverse
    rw [hs]
    exact matrix_right_inverse ((one_point_weighted_sum_probabilistic_independence_bounds _).2 matrix_left_inverse)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (show ∀ᶠ w in 𝓝 a, U.x (s w) = ξ w ∧ s w ∈ U.Ω ∧
      AnalyticAt ℂ s w ∧ (∀ x : topologically_generates G × topologically_generates G, AnalyticAt ℂ (fun w => gl_int_to_matrix_R w x.1 x.2) w) ∧ eval w Q.h ≠ 0 ∧
      (gl_int_to_matrix_R w).det ≠ 0 ∧ ∀ j, eval_mod_p (Q.P j) w (φ w j) = 0 from
    e1.and ((as.continuousAt.eventually (U.isOpen.mem_nhds (property_B_monotone_in_R ▸ boolean_component_weight))).and (as.eventually_analyticAt.and
      ((eventually_all.2 fun x : topologically_generates G × topologically_generates G => (analytic _ (star_pair_index x.1 x.2)).eventually_analyticAt).and
        (((MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne q_bracket_bound).and
          (((analytic _ (det_and_adjugate_preserve_class star_pair_index).1).continuousAt.eventually_ne (ga ▸ differentiability_of_matrix_determinant)).and (eventually_all.2 fun j => (ev_negation_identity j).2.2)))))))
  choose n hn using full.restrict_upper
  obtain ⟨E, hE⟩ : ∃ E : (d1 ⊕ d2 → ℂ) → (d1 ⊕ d2 → ℂ) → matrix_over G ℂ, ∀ w z, E w z = matrix_fderiv ℂ gl_int_to_matrix_R w z -
    gl_int_to_matrix_R w * ∑ k, fderiv ℂ (fun w => ξ w (C.f k)) w z • (of fun i j => ξ w (n k i j) : matrix_over G ℂ) := ⟨_, fun _ _ => rfl⟩
  have key : ∀ w ∈ ball a ε, (∀ z, matrix_fderiv ℂ (fun w => gl_int_to_matrix_R w * (C.tower_fixed_subgroup (s w))⁻¹) w z = E w z * (C.tower_fixed_subgroup (s w))⁻¹) ∧
      ∀ i, alternating_bilinear_form_siegel_parabolic_covering (fun w => gl_int_to_matrix_R w * (C.tower_fixed_subgroup (s w))⁻¹) i w = E w (Pi.single i 1) * (gl_int_to_matrix_R w)⁻¹ := by
    intro w hw
    obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, -⟩ := hb w hw
    have g_at_base := (C.ne _ (hW ▸ matrix_left_inverse)).2
    have u := isUnit_iff_ne_zero.2 g_at_base
    have g1 : matrix_analytic_on ℂ (fun w => C.tower_fixed_subgroup (s w)) {w} := fun i j x hx => by
      rw [hx]
      exact AnalyticAt.comp (g := fun v => C.tower_fixed_subgroup v i j) (f := s) (C.matrix_analytic i j _ matrix_left_inverse) unit_shift_lemma
    have g2 : matrix_analytic_on ℂ gl_int_to_matrix_R {w} := fun i j x hx => by rw [hx]; exact pair_four_eq_neg_2 (i, j)
    have eta2_over_eta3_cubed : ∀ z, matrix_fderiv ℂ (fun w => gl_int_to_matrix_R w * (C.tower_fixed_subgroup (s w))⁻¹) w z = E w z * (C.tower_fixed_subgroup (s w))⁻¹ := fun z => by
      have c1 := C.conn _ (hW ▸ matrix_left_inverse) (fderiv ℂ s w z)
      simp only [hμ, Pi.one_apply, inv_one, one_smul] at c1
      have c2 : ∀ k, fderiv ℂ (fun y => U.x y (C.f k)) (s w) (fderiv ℂ s w z) • C.B k (s w) =
          fderiv ℂ (fun w => ξ w (C.f k)) w z • (of fun i j => ξ w (n k i j) : matrix_over G ℂ) := fun k => by
        have abs_le_one_cases : (fun w => ξ w (C.f k)) =ᶠ[𝓝 w] (fun y => U.x y (C.f k)) ∘ s :=
          (isOpen_ball.eventually_mem hw).mono fun x hx => (congrFun (hb x hx).1 _).symm
        rw [abs_le_one_cases.fderiv_eq, fderiv_comp w (analyticAt_pi_iff.1 (U.analytic _ matrix_left_inverse) _).differentiableAt unit_shift_lemma.differentiableAt]
        congr 1
        exact Matrix.ext fun i j => by rw [hn k i j _ matrix_left_inverse, matrix_right_inverse]; rfl
      rw [((u1 ℂ _ {w}).1 _ _ _ _ _ g2 (((u1 ℂ _ {w}).2.2 _ _ g1).2.2 fun x hx => by rw [hx]; exact g_at_base)).2 w rfl,
        (double_submodule_via_product ℂ _ _ _ w z g1 g_at_base).1, matrix_chain_rule (f := C.tower_fixed_subgroup) (fun i j => (C.matrix_analytic i j _ matrix_left_inverse).differentiableAt)
          unit_shift_lemma.differentiableAt, c1, Matrix.nonsing_inv_mul_cancel_left _ _ u, hE, Matrix.sub_mul, Matrix.mul_neg,
        ← sub_eq_add_neg, Matrix.mul_assoc]
      simp only [c2]
    exact ⟨eta2_over_eta3_cubed, fun i => by
      rw [alternating_bilinear_form_siegel_parabolic_covering, eta2_over_eta3_cubed, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ u, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul_cancel_left _ _ u]⟩
  have stabilizer_fixed_3 : ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → ∀ j, fderiv ℂ (fun w => ξ w j) a z = 0 :=
    fun z hz j => flat _ (h_norm_sq_3 j) (by simpa only [w_val_2] using hx j) z hz
  have preserves_mem := key a (mem_ball_self hε)
  refine ⟨Q, ball a ε, s, gl_int_to_matrix_R, ⟨⟨isOpen_ball, convex_ball a ε, mem_ball_self hε⟩,
    ⟨fun w hw => (hb w hw).2.2.1, fun i j w hw => (hb w hw).2.2.2.1 (i, j)⟩, fun w hw => ?_, ?_⟩, property_B_monotone_in_R, ga,
    fun j => (ev_negation_identity j).1, fun j => algebraic_dependent_local_congr ((hN _).1 (h_norm_sq_3 j)) (e1.mono fun w hw => (congrFun hw j).symm),
    fun z hz => ?_, fun i p q => ?_, fun i => ?_, fun δ hδ e => ?_⟩
  · obtain ⟨matrix_right_inverse, matrix_left_inverse, -, -, K_difference_in_span, bounded_isotropic_set_cardinality, ackermann_7_realization⟩ := hb w hw
    refine ⟨⟨K_difference_in_span, matrix_left_inverse, ?_⟩, bounded_isotropic_set_cardinality⟩
    rintro (j | j)
    · rw [← ackermann_7_realization (.inl j), ← hξ, ← matrix_right_inverse]; rfl
    · rw [← ackermann_7_realization (.inr j), ← hgm]; rfl
  · rw [ga, property_B_monotone_in_R, Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.2 differentiability_of_matrix_determinant)]
  · have h1 : fderiv ℂ (fun w => ξ w ∘ C.f) a z = 0 := by
      rw [show (fun w => ξ w ∘ C.f) = fun w p => ξ w (C.f p) from rfl,
        fderiv_pi fun p => (analytic _ (h_norm_sq_3 (C.f p))).differentiableAt]
      exact funext fun p => stabilizer_fixed_3 z hz _
    rw [hs, fderiv_comp a l1.differentiableAt xi_compose_f_analytic.differentiableAt, ContinuousLinearMap.comp_apply, h1, map_zero]
  · refine algebraic_dependent_local_congr (ψ := fun w => (E w (Pi.single i 1) * (gl_int_to_matrix_R w)⁻¹) p q) ((hN _).1 ?_)
      (Filter.mem_of_superset (ball_mem_nhds a hε) fun w hw => congrFun (congrFun ((key w hw).2 i).symm p) q)
    simp only [hE, Matrix.mul_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.inv_def,
      Ring.inverse_eq_inv, smul_eq_mul, of_apply, matrix_fderiv]
    exact finite_sum_preserves_class _ fun l => 𝒩.mul_mem (𝒩.sub_mem ((h _ (star_pair_index p l)).1 i) (finite_sum_preserves_class _ fun l' => 𝒩.mul_mem (star_pair_index p l')
      (finite_sum_preserves_class _ fun k => 𝒩.mul_mem ((h _ (h_norm_sq_3 _)).1 i) (h_norm_sq_3 _))))
      (𝒩.mul_mem ((h _ (det_and_adjugate_preserve_class star_pair_index).1).2.1 (ga ▸ differentiability_of_matrix_determinant)) ((det_and_adjugate_preserve_class star_pair_index).2 l q))
  · have hz : ∀ j, (Pi.single (.inr i) 1 : d1 ⊕ d2 → ℂ) (.inl j) = 0 := fun j => Pi.single_eq_of_ne Sum.inl_ne_inr 1
    have subgroup_finiteness_property_base : ∀ p q, (fun w => sym (τ w) p q) ∈ 𝒩 := fun p q => by
      by_cases e : p ≤ q
      · simp only [sym, of_apply, dif_pos e]; exact h_matrix_div_result _
      · simp only [sym, of_apply, dif_neg e]; exact h_matrix_div_result _
    rw [preserves_mem.2, hE, ← t2]
    simp only [stabilizer_fixed_3 _ hz, zero_smul, Finset.sum_const_zero, Matrix.mul_zero, sub_zero]
    refine hypothesis_for_derivative_vanishing_2 G _ gl_int_to_matrix_R τ a _ (fun p q x hx => by rw [hx]; exact analytic _ (star_pair_index p q))
      (analyticAt_pi_iff.2 fun p => analytic _ (h_matrix_div_result p)) ?_ (ga ▸ differentiability_of_matrix_determinant) ?_
    · refine (eventually_all.2 fun x : Fin G × Fin G => (h _ (𝒩.sub_mem (star_pair_index (.inl x.1) (.inr x.2))
        (finite_sum_preserves_class Finset.univ fun l => 𝒩.mul_mem (subgroup_finiteness_property_base x.1 l) (star_pair_index (.inr l) (.inr x.2))))).2.2.1 ?_).mono fun w hw =>
          Matrix.ext fun p q => sub_eq_zero.1 (hw (p, q))
      rw [← ga, ← t2] at flag
      exact sub_eq_zero.2 (congrFun (congrFun flag x.1) x.2)
    · rw [fderiv_pi fun p => (analytic _ (h_matrix_div_result p)).differentiableAt]
      exact funext fun p => flat _ (h_matrix_div_result p) (by simpa only [t2] using hσ p) _ hz
  · have h1 : matrix_fderiv ℂ gl_int_to_matrix_R a (fun i => δ (a i)) = y.map δ :=
      Matrix.ext fun i j => ((h _ (star_pair_index i j)).2.2.2 δ hδ).symm.trans (by rw [← ga]; rfl)
    have h2 : ∀ k, fderiv ℂ (fun w => ξ w (C.f k)) a (fun i => δ (a i)) • (of fun i j => ξ a (n k i j) : matrix_over G ℂ) =
        δ (U.x v (C.f k)) • C.B k v := fun k => by
      rw [← (h _ (h_norm_sq_3 (C.f k))).2.2.2 δ hδ, w_val_2]
      congr 1
      exact Matrix.ext fun i j => (hn k i j v boolean_component_weight).symm
    rw [preserves_mem.1, hE, h1, ga]
    simp only [h2]
    rw [← e, sub_self, Matrix.zero_mul]

end theta_series_lie_algebra.good_uniformization_hypotheses.symmetric_maps_and_von_mangoldt_structure
