import Mathlib
import Proofs.linear_bound_lie_conclusion
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem alternative_hypothesis_chain_conclusion : alternative_hypothesis_chain := by
  intro n1 triple_product_cubic_bound blowup_nonempty base_hypotheses_2 main_hypotheses_a_2 main_hypotheses_chain_one_2 bound_iterated hypothesis_for_derivative_vanishing_2 norm_slice_decomp_2 h_q_times_h1_exp_le_h1_pi germ atlas fin g
  classical
  obtain ⟨M₀, omega1_relation, h_pos_zero_two⟩ := atlas g
  refine ⟨M₀, omega1_relation, fun M hM hd r T c₀ ⟨jet_implies, hs⟩ ⟨t1, main_hypothesis_bundle_instance, kernel_nonzero⟩ h0 => ?_⟩
  obtain ⟨L, -, -, 𝒞, -, hcov⟩ := h_pos_zero_two M hM hd r c₀
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsym : ∀ t ∈ ball (0 : ℂ) 1, sym (restrict_upper (T t)) = T t := fun t ht => sym_is_symm_inv (hs t ht).1
  set α : ℂ → upper_triangle_function (g + r) := fun t => restrict_upper (T t) with hα
  have bilinear_sum_eq : ∀ t ∈ ball (0 : ℂ) 1, sym (α t) ∈ extended_siegel_domain g r := fun t ht => by rw [hsym t ht]; exact hs t ht
  have han : AnalyticOnNhd ℂ α (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (jet_implies p.1).analyticOnNhd isOpen_ball t ht
  obtain ⟨Y, -, hY⟩ := hcov (α 0) (bilinear_sum_eq 0 hz) (by rw [hsym 0 hz]; exact h0 0 hz)
  let C : analytic_connection_data Y.U (α 0) := { Y.C with mem := Y.full.all.1 ▸ hY }
  have hF : normalization_structure Y.U C := ⟨Y.full.all, Y.full.sign, Y.full.to_witness, Y.full.restrict_upper⟩
  obtain ⟨s, t, ρ, a, hP, hind⟩ := triple_product_cubic_bound _ _ Y.U α C (han 0 hz) fun h => by
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h main_hypothesis_bundle_instance
    exact kernel_nonzero (by rw [← hsym _ main_hypothesis_bundle_instance, ← hsym _ hz]; exact congrArg sym this)
  obtain ⟨R⟩ := blowup_nonempty _ _ s t Y.U _ C α ρ a hP
  obtain ⟨X⟩ := base_hypotheses_2 _ _ s t Y.U _ C α ρ a hP R
  obtain ⟨hcan, differentiability_of_matrix_determinant, house_one_le_one_house_function_and_theta_polynomials, det_bound_2, h_dual_result⟩ := main_hypotheses_chain_one_2 _ _ s t Y.U _ C α ρ a X
  have reduction_coordinate_height_dichotomy := main_hypotheses_a_2 _ _ s t Y.U _ C α ρ a hP X
  obtain ⟨double_submodule_via_product, hu2, hsum, homogeneous_submodule, hmem⟩ := bound_iterated _ _ X.c a X.Δ X.D X.perturbed_matrix hcan differentiability_of_matrix_determinant house_one_le_one_house_function_and_theta_polynomials det_bound_2
  have hw0 : a double_submodule_via_product ∈ X.D := X.perturbed_matrix.maps hu2
  have hD : ∀ᶠ w in 𝓝 (a double_submodule_via_product), w ∈ X.D := X.perturbed_matrix.h_domain_open.mem_nhds hw0
  have hΔ : ∀ᶠ u in 𝓝 double_submodule_via_product, u ∈ X.Δ := X.perturbed_matrix.isOpen.mem_nhds hu2
  have hG : C.G = C.tower_fixed_subgroup := funext fun v => by simp [analytic_connection_data.G, hF.all.2]
  have hc : (fun w => 1 * X.gl_int_to_matrix_R w * (C.tower_fixed_subgroup (X.s w))⁻¹) = X.c := funext fun w => by
    rw [Matrix.one_mul, ← hG]; rfl
  have hg0 : matrix_analytic_on ℂ X.gl_int_to_matrix_R {a double_submodule_via_product} := fun i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact X.triple_near_orthogonality_bound i j _ hw0
  have boolean_component_weight : ∀ i : t, ev (sym (α double_submodule_via_product)) (alternating_bilinear_form_siegel_parabolic_covering X.c (.inr i) (a double_submodule_via_product)) = 0 := fun i => by
    have hz := (reduction_coordinate_height_dichotomy _ hw0).2.2 (Pi.single (.inr i) 1) (fun k => by simp)
    rw [h_dual_result _ hw0 _ hz.2, ← (X.val double_submodule_via_product hu2).1]
    exact hypothesis_for_derivative_vanishing_2 _ _ X.gl_int_to_matrix_R X.σ _ _ hg0 (X.analytic_on_domain_2 _ hw0) (hD.mono fun w hw => (reduction_coordinate_height_dichotomy w hw).2.1) (X.eventually_finite_set_in_reduction _ hw0).2.1 hz.1
  obtain ⟨E, hE, homogeneous_form_eval_diophantine_approximation_main_2⟩ := norm_slice_decomp_2 _ s t (sym (α double_submodule_via_product)) (fun i => alternating_bilinear_form_siegel_parabolic_covering X.c i (a double_submodule_via_product))
    (fun i => deriv (fun t => a t i) double_submodule_via_product) boolean_component_weight hsum (X.co_exp_ad_eq_xi double_submodule_via_product hu2)
  have hdn : good_subalgebra_structure X.c (a double_submodule_via_product) := by
    rintro ψ hψ ⟨D', hD', P, hP0, hP1⟩ existence_of_differentiable_determinant_function
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hψ.eventually_analyticAt.and hD')
    have hypotheses_imply_all_satisfying := (X.perturbed_matrix.analytic double_submodule_via_product hu2).continuousAt.tendsto
    have h1 : ∀ᶠ u in 𝓝 double_submodule_via_product, DifferentiableAt ℂ (fun u => ψ (a u)) u ∧ fderiv ℂ (fun u => ψ (a u)) u = 0 := by
      filter_upwards [hΔ, hypotheses_imply_all_satisfying.eventually existence_of_differentiable_determinant_function, hypotheses_imply_all_satisfying.eventually hψ.eventually_analyticAt] with u hu hk h_period_pair_eq_2
      have hau := (X.perturbed_matrix.analytic u hu).differentiableAt
      refine ⟨h_period_pair_eq_2.differentiableAt.comp u hau, ?_⟩
      rw [fderiv_fun_comp u h_period_pair_eq_2.differentiableAt hau]
      ext1
      refine hk (fderiv ℂ a u 1) ?_
      rw [← matrix_chain_rule (fun i j => (hcan i j _ (X.perturbed_matrix.maps hu)).differentiableAt) hau,
        fderiv_congr_eventuallyEq (Filter.mem_of_superset (X.perturbed_matrix.isOpen.mem_nhds hu) house_one_le_one_house_function_and_theta_polynomials), fderiv_const_x]
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have h3 : ∀ᶠ u in 𝓝 double_submodule_via_product, ψ (a u) - ψ (a double_submodule_via_product) = 0 := Filter.mem_of_superset (ball_mem_nhds _ hη) fun u hu =>
      sub_eq_zero.2 (isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (convex_ball _ _).isPreconnected
        (fun y hy => (h2 y hy).1.differentiableWithinAt) (fun y hy => (h2 y hy).2) hu (mem_ball_self hη))
    have h4 := (n1 _).1 (ball (a double_submodule_via_product) ε) (fun w => ψ w - ψ (a double_submodule_via_product)) a double_submodule_via_product isOpen_ball (convex_ball _ _).isPreconnected
      (fun w hw => (hb w hw).1.sub analyticAt_const)
      ⟨P.comp (Polynomial.X + Polynomial.C (MvPolynomial.C (ψ (a double_submodule_via_product)))),
        Polynomial.comp_X_add_C_ne_zero_iff.2 hP0, fun w hw => by
          simpa [eval_mod_p, Polynomial.map_comp, Polynomial.eval_comp] using hP1 w (hb w hw).2⟩
      (X.perturbed_matrix.ind double_submodule_via_product hu2) ((hypotheses_imply_all_satisfying.eventually (ball_mem_nhds _ hε)).and h3)
    exact Filter.mem_of_superset (ball_mem_nhds _ hε) fun w hw => sub_eq_zero.1 (h4 w hw)
  have multi_index_state_construction := fin g r _ _ Y.U _ C X.Q X.D (a double_submodule_via_product) X.s X.gl_int_to_matrix_R 1 Y.mu hF
    ⟨⟨X.perturbed_matrix.h_domain_open, X.perturbed_matrix.conv, hw0⟩, ⟨X.integer_nullstellensatz_bound, X.triple_near_orthogonality_bound⟩, fun w hw => ⟨⟨(X.lt_def_2 w hw).1, C.sub (X.eventually_finite_set_in_reduction w hw).1, fun j => by
      have := (X.lt_def_2 w hw).2 j
      rw [← (reduction_coordinate_height_dichotomy w hw).1] at this
      exact this⟩, (X.eventually_finite_set_in_reduction w hw).2.1⟩, by rw [Matrix.one_mul, X.fiber_image_set_finite_branch_covering double_submodule_via_product hu2, ← hG]; exact (X.val double_submodule_via_product hu2).2.2⟩
  simp only [hc] at multi_index_state_construction
  obtain ⟨S, Γ, 𝔩, 𝔫, -, hn, cone_witt_cond, h_half_dim⟩ := multi_index_state_construction hdn homogeneous_submodule hmem
  rw [X.fiber_image_set_finite_branch_covering double_submodule_via_product hu2] at h_half_dim
  have hB : ∀ u ∈ X.Δ, sym (α u) ∈ (fun p : full_point (g + r) (s ⊕ t) (topologically_generates (g + r) × topologically_generates (g + r)) => sym p.2.1) '' S :=
    fun u hu => ⟨_, cone_witt_cond _ (X.perturbed_matrix.maps hu), congrArg sym (X.fiber_image_set_finite_branch_covering u hu)⟩
  obtain ⟨h_dom, hsub, -⟩ := hn.top_divides_y0 _ (hB double_submodule_via_product hu2)
  have g1 := (germ g r 𝔩 (sym (α double_submodule_via_product))).2 α (ball 0 ρ) (convex_ball _ _).isPreconnected hP.analytic_on_ball
    (fun u hu => Y.mu.mem _ (C.sub (hP.mem hu))) double_submodule_via_product (X.sub hu2) (hΔ.mono fun u hu => hsub (hB u hu))
  have g2 := (germ g r 𝔩 (sym (α double_submodule_via_product))).2 α (ball 0 1) (convex_ball _ _).isPreconnected han bilinear_sum_eq 0 hz
    (Filter.mem_of_superset (ball_mem_nhds _ hP.pos) g1)
  obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := (h_q_times_h1_exp_le_h1_pi g r 𝔩 _ h_dom).2.1 _ (g2 0 hz)
  rw [hsym 0 hz] at matrix_right_inverse matrix_left_inverse unit_shift_lemma
  refine ⟨𝔩, matrix_right_inverse, fun u hu => by rw [matrix_left_inverse, ← hsym u hu]; exact g2 u hu, fun a' b ha hb => ?_⟩
  choose f hf using Y.cf
  have aeval_injective : generic_point_condition_symmetric_matrix_foundation 0 fun u (i : s) => Sum.elim (α u) (fun p => F.proportional_entries_from (co M) c₀ (T u) (f p)) i.1 := fun P hP' => by
    refine hind P ?_
    filter_upwards [hP', ball_mem_nhds _ hP.pos, ball_mem_nhds (0 : ℂ) one_pos] with u h1 h2 h3
    have : (fun p => Y.U.x (α u) (C.f p)) = fun p => F.proportional_entries_from (co M) c₀ (T u) (f p) := funext fun p => by
      rw [show C.f p = Y.ι (f p) from hf p, (Y.rat _ (C.sub (hP.mem h2))).2, hsym u h3]
    rw [this]
    exact h1
  have h1 := finset_card_bound_by_rank s _ aeval_injective (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _ ha (by
    rintro (p | p) hp
    · exact ⟨p.1, fun u _ => rfl⟩
    · simp at hp)
  have h2 := finset_card_bound_by_rank s _ aeval_injective (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u _ => rfl⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  have h5 := h_half_dim E homogeneous_form_eval_diophantine_approximation_main_2
  rw [Fintype.card_coe] at hE
  omega

theorem support_extraction_from_finset {g r M : ℕ} {𝒯 : Finset (Finset (separating_model_data g M))} {x : coefficient_sum_type g r M → ℂ} (h : bounded_prime_predicate 𝒯 x) :
    ∃ 𝒰 : Finset (coefficient_sum_type g r M), growth_param_conditions 𝒯 𝒰 ∧ ∀ k, k ∈ 𝒰 ↔ x k ≠ 0 := by
  classical
  obtain ⟨⟨T, hT, h1⟩, h2⟩ := h
  refine ⟨Finset.univ.filter fun k => x k ≠ 0, ⟨⟨T, hT, fun c hc => ?_⟩, fun o => (h2 o).imp fun c hc => ?_⟩,
    fun k => by simp⟩
  · simpa using Finset.prod_ne_zero_iff.1 h1 c hc
  · simpa using hc

theorem nonvanishing_product_implies {g r M : ℕ} {𝒯 : Finset (Finset (separating_model_data g M))} {𝒰 : Finset (coefficient_sum_type g r M)} (h : growth_param_conditions 𝒯 𝒰)
    {x : coefficient_sum_type g r M → ℂ} (hx : ∏ k ∈ 𝒰, x k ≠ 0) : bounded_prime_predicate 𝒯 x := by
  obtain ⟨⟨T, hT, h1⟩, h2⟩ := h
  rw [Finset.prod_ne_zero_iff] at hx
  exact ⟨⟨T, hT, Finset.prod_ne_zero_iff.2 fun c hc => hx _ (h1 c hc)⟩, fun o => (h2 o).imp fun c hc => hx _ hc⟩

theorem main_hypothesis_chain_1_holds : main_hypothesis_chain_1_good_uniformization_hypotheses := by
  intro good hypothesis_9 graded_alg_hom_iterated cl prove_group_action_analyticity G_property_6 units_map_matrix root w_condition_implies_k_condition h_root_3 least g
  obtain ⟨M₀, omega1_relation, h_pos_zero_two⟩ := good g
  refine ⟨M₀, omega1_relation, fun M hM hd r W hW => ?_⟩
  obtain ⟨c, 𝒯, hG⟩ := h_pos_zero_two M hM hd
  have hB := graded_alg_hom_iterated g r M c 𝒯 hG
  have hWs : ∀ T ∈ W, T ∈ extended_siegel_domain g r := fun T h => by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact h.1
  obtain ⟨T1, analytic_approx_3⟩ := hW.2.1
  obtain ⟨𝒰, h_det_norm_lower_bound, h𝒰⟩ := support_extraction_from_finset (hB.off T1 (hWs _ analytic_approx_3))
  obtain ⟨c₀, hc₀⟩ := h_det_norm_lower_bound.2 none
  obtain ⟨U, ⟨hΓ, sym_implies, hx⟩, hU, -⟩ := (units_map_matrix g r M c 𝒯 hG).2 𝒰 h_det_norm_lower_bound _ hc₀
  obtain ⟨hhom, hprime⟩ := G_property_6 _ _ (extended_siegel_domain g r) (co M) 𝒰 _ hc₀
  obtain ⟨𝔭, -, h_intro_var_8⟩ := (hypothesis_9 g r).2.1
  obtain ⟨P, hP, one_point_weighted_sum_probabilistic_independence_bounds, hiff⟩ := hprime (fun x hx0 hrel => by
    have := (cl g r M c 𝒯 hG 𝔭 T1 (h_intro_var_8 T1 (hWs _ analytic_approx_3)).1).2.2.2 x (nonvanishing_product_implies h_det_norm_lower_bound hx0)
    rw [(h_intro_var_8 T1 (hWs _ analytic_approx_3)).2.1] at this
    exact this hrel) W hW ⟨T1, analytic_approx_3, hWs _ analytic_approx_3, Finset.prod_ne_zero_iff.2 fun k hk => (h𝒰 k).1 hk⟩
  have sym_index_var : ∀ T ∈ nonvanishing_product_set (extended_siegel_domain g r) (co M) 𝒰, restrict_upper T ∈ U.Ω ∧ U.x (restrict_upper T) = dx_ratio_eq_co_ratio (co M) (none, c₀) 𝒰 T := fun T h => by
    rw [sym_implies, hx, Set.mem_preimage]
    simp only [sym_is_symm_inv h.1.1]
    exact ⟨h, trivial⟩
  obtain ⟨n, i, Q, S, Γ, hle, hcov, hconn, hS, h_morphism_eval_4⟩ := w_condition_implies_k_condition _ _ U P hP fun z hz => by
    obtain ⟨T, hT, rfl⟩ := one_point_weighted_sum_probabilistic_independence_bounds hz
    exact ⟨_, (sym_index_var T hT).1, (sym_index_var T hT).2⟩
  have h_mem_omega : ∀ p ∈ S, p.2.1 ∈ U.Ω := fun p hp => (hS p hp).1.2.1
  have hO : ∀ p ∈ S, sym p.2.1 ∈ nonvanishing_product_set (extended_siegel_domain g r) (co M) 𝒰 := fun p hp => by
    have := h_mem_omega p hp
    rwa [sym_implies] at this
  have hxp : ∀ v, U.x v = dx_ratio_eq_co_ratio (co M) (none, c₀) 𝒰 (sym v) := fun v => by rw [hx]
  obtain ⟨𝔩, 𝔫, hn⟩ := h_root_3 g r _ _ Q.h S Γ ⟨hcov, hconn, fun γ hγ => (hU.h_fixes_low_vectors γ (hle hγ)).1,
    fun p hp => hU.mem _ (h_mem_omega p hp), fun β hβ => hU.lift (root _ _ _ _ U Q S β (fun p hp => (hS p hp).1) hβ).1⟩
  obtain ⟨Φ, hΦ, phi_zero⟩ := hhom (MvPolynomial.rename i Q.h)
  simp only [MvPolynomial.eval_rename] at phi_zero
  have h_wronskian_vanish : ∀ p ∈ S, sym p.2.1 ∈ W := fun p hp => (hiff _ (hO p hp)).1 (hxp _ ▸ (hS p hp).2.1)
  refine ⟨(fun p => sym p.2.1) '' S, Φ, 𝔩, ?_, hΦ, ?_, fun T hT h0 => ?_,
    fun T hT => ⟨(hn.top_divides_y0 T hT).1, (hn.top_divides_y0 T hT).2.1, least g r _ Γ 𝔩 𝔫 hn T hT⟩, fun A hA => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact h_wronskian_vanish p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, h_wronskian_vanish p hp, (phi_zero _ (hO p hp).1).2 ⟨hO p hp, by rw [← hxp, (hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h3, h4⟩ := (phi_zero _ (hWs T hT)).1 h0
    obtain ⟨p, hp, hpx⟩ := h_morphism_eval_4 _ ((hiff _ h3).2 hT) h4
    obtain ⟨γ, hγ, hh⟩ := hU.sep _ (h_mem_omega p hp) _ (sym_index_var T h3).1 (hpx.trans (sym_index_var T h3).2.symm)
    refine ⟨γ, hΓ ▸ hγ, _, ⟨p, hp, rfl⟩, ?_⟩
    rw [← ((prove_group_action_analyticity _ _).2 γ (U.unit_sum_preservation_hypothesis_r3 γ hγ _ (h_mem_omega p hp))).2.1, ← hh, sym_is_symm_inv (hWs T hT).1]
  · obtain ⟨k, t, γ, h1, h2⟩ := hn.span A hA
    exact ⟨k, t, γ, fun j => ⟨hΓ ▸ hle (h1 j), (hn.u_range_countable _ (h1 j)).2.1⟩, h2⟩

end theta_series_lie_algebra.good_uniformization_hypotheses
