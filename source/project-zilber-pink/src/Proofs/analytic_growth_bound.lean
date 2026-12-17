import Proofs.inductive_fiber_predicates
import Proofs.analytic_rank_growth_bound
import Proofs.finite_covering_property

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace automorphic_transfer_framework.A
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Filter Topology Metric augmented_filter_structure Module
open matrix_quadratic_form_bounds (fin_g_coproduct triplet_structure)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (finset_inr_univ sym restrict_upper matrix_analytic_on matrix_fderiv alternating_bilinear_form_siegel_parabolic_covering good_analytic_map_structure eval_mod_p generic_point_condition_symmetric_matrix_foundation submodule_is_closed_under_commutator matrix_chain_rule fderiv_congr_eventuallyEq fderiv_const_x finset_card_bound_by_rank)
open theta_series_lie_algebra.good_uniformization_hypotheses (good_subalgebra_structure)
variable {g r L M : ℕ} {B : augmented_filter_structure g} {G : automorphic_data_structure_automorphic_transfer_framework B r L M}
theorem _root_.diophantine_height_bound.lie_theoretic_nonvanishing_growth_bound {infinite_place_coefficient_data : ℕ} (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (j : six_condition_conjunction_structure) (atlas : theta_series_lie_algebra.good_uniformization_hypotheses.finite_covering_existence_property infinite_place_coefficient_data) (en : theta_series_lie_algebra.good_uniformization_hypotheses.uniqueness_claim) (l1 : dimension_and_lattice_properties) (m_divisible_by_three : analytic_continuation_property_automorphic_transfer_framework_2) (choice_cp_log_q_bound : sublattice_dimension_bound) (opaque_theorem_analytic_functions_and_invariant_measures : analytic_continuation_property_automorphic_transfer_framework_3) : diophantine_height_bound.property_growth_bound infinite_place_coefficient_data := by
  classical
  intro g
  refine fun M ⟨hM, hd⟩ h3 r B κ _ θ 𝒯 hB z c₀ ⟨⟨h_phi_lower, m₁⟩, witness_component, m₂, t₁, ht₁, ne⟩ h0 => ?_
  obtain ⟨L, -, -, 𝒞, -, block_to_move_alt⟩ := atlas g M ⟨hM, hd⟩ r c₀.1
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have witt_trunc_lift : ∀ t ∈ ball (0 : ℂ) 1, sym (restrict_upper (z t).1) = (z t).1 := fun t ht => matrix_quadratic_form_bounds.good_uniformization_hypotheses.sym_is_symm_inv (m₁ t ht).1
  obtain ⟨Y, -, hY⟩ := block_to_move_alt (restrict_upper (z 0).1) ((congrArg (· ∈ theta_series_lie_algebra.extended_siegel_domain g r) (witt_trunc_lift 0 hz)).mpr (m₁ 0 hz))
    ((witt_trunc_lift 0 hz).symm ▸ left_ne_zero_of_mul (h0 0 hz))
  obtain ⟨G, U, v₁, C, e₁, -, -, -, hU, f₂, f₁, hG⟩ := opaque_theorem_analytic_functions_and_invariant_measures g r L M M B _ Y κ θ 𝒯 c₀.2 hM h3 hB _ ⟨m₁ 0 hz, m₂ 0 hz⟩ hY
    (right_ne_zero_of_mul (h0 0 hz))
  have commutator_maps_B_to_L := fun t ht => G.c.bij.2 _ (m₂ t ht)
  let α : ℂ → group_action_analytic_solution.upper_triangle_function G.to_transfer_data := fun t => Sum.elim (restrict_upper (z t).1) (G.c.cd (z t).2)
  have pa : ∀ t ∈ ball (0 : ℂ) 1, G.scaled_y0 (α t) = z t := fun t ht => Prod.ext (witt_trunc_lift t ht) (commutator_maps_B_to_L t ht).2.1
  obtain rfl : v₁ = α 0 := (Sum.elim_comp_inl_inr v₁).symm.trans (congrArg₂ Sum.elim
    ((matrix_quadratic_form_bounds.good_uniformization_hypotheses.sym_inv_x _).symm.trans (congrArg (restrict_upper ·.1) e₁))
    ((G.c.bij.1 _ (U.unit_sum_preservation_hypothesis_r3 1 (one_mem _) _ (C.sub C.mem)).2).2.symm.trans (congrArg (G.c.cd ·.2) e₁)))
  obtain ⟨A, hA⟩ := G.c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 G.c.op.2.2.2.1)
  have lin : ∀ p, ∃ P : MvPolynomial _ ℂ, ∀ t ∈ ball (0 : ℂ) 1, α t p = MvPolynomial.eval (to_lex_ordering (z t)) P := by
    rintro (p | p)
    · exact ⟨.X (.inl p.1), fun t _ => (MvPolynomial.eval_X (f := to_lex_ordering (z t)) (Sum.inl p.1)).symm⟩
    · refine ⟨∑ i, .C (LinearMap.toMatrix' A p i) * .X (.inr i), fun t ht => (congrFun (LinearMap.congr_fun hA _) p).symm.trans ?_⟩
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, to_lex_ordering, Sum.elim_inr, ← (commutator_maps_B_to_L t ht).2.2]
      exact congrFun (LinearMap.toMatrix'_mulVec A _).symm p
  have jet_implies : matrix_quadratic_form_bounds.smooth_decay_condition fun t => to_lex_ordering (z t) := fun p => p.rec h_phi_lower witness_component
  have analytic := fun p => (jet_implies p).analyticOnNhd isOpen_ball
  have han : AnalyticOnNhd ℂ α (ball 0 1) := fun t ht => analyticAt_pi_iff.2 fun p => (lin p).elim fun P e =>
    AnalyticOnNhd.congr isOpen_ball (fun t ht => AnalyticAt.aeval_mvPolynomial (analytic · t ht) P) (fun t ht => (e t ht).symm) t ht
  obtain ⟨s, t, ρ, β, hP, ind⟩ := group_action_analytic_solution.blowup_chart_existence_theorem _ _ U α C (han 0 hz) fun h => ne ((pa _ ht₁).symm.trans ((congrArg G.scaled_y0
    (han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h ht₁)).trans e₁))
  have block_extract_lower_right : ball (0 : ℂ) (min ρ 1) ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
  have p0 := lt_min hP.pos one_pos
  obtain ⟨u, hu, l, n1, shift_two, degree_triple⟩ := top a x j en choice_cp_log_q_bound Y (ρ := min ρ 1) ⟨p0, hP.analytic_on_ball.mono block_extract_lower_right, hP.mem.mono_left block_extract_lower_right, hP.analytic_at_coefficient.mono block_extract_lower_right, fun Q h =>
    (group_action_analytic_solution.height_submodule_existence_proof _).2 _ β (convex_ball _ _).isPreconnected hP.analytic_at_coefficient hP.ind 0 (mem_ball_self hP.pos) Q
      (mem_of_superset (ball_mem_nhds 0 p0) h), hP.ne, fun p => (hP.alg_dependence_2 p).imp fun _ x => ⟨x.1, fun w h => x.2 w (block_extract_lower_right h)⟩,
    fun p => (hP.etale_nonvanishing_coefficient p).imp fun _ x => ⟨x.1, fun w h => x.2 w (block_extract_lower_right h)⟩,
    fun i j => (hP.algebraic_dependence_g i j).imp fun _ x => ⟨x.1, fun w h => x.2 w (block_extract_lower_right h)⟩⟩ (fun v h => ⟨(hU v h).1, (hU v h).2.1⟩) hG
  replace hu := ball_subset_ball (min_le_right _ _) hu
  let ev : (Unit → ℂ) →L[ℂ] ℂ := .proj ()
  obtain ⟨_, rfl, square_cubic_bound⟩ := m_divisible_by_three g r B Unit (ev ⁻¹' ball 0 1) (fun w => z (ev w)) {shifted_set l (G.scaled_y0 (α u))} (isOpen_ball.preimage ev.continuous)
    (((convex_ball _ _).linear_preimage (ev.restrictScalars ℝ).toLinearMap).isConnected ⟨0, hz⟩)
    (fun w hw => (AnalyticAt.pi (analytic · _ hw)).comp (ev.analyticAt w)) (Set.image_subset_iff.2 fun w hw => ⟨m₁ _ hw, m₂ _ hw⟩)
    (Set.countable_singleton _) (fun _ e => ⟨l, _, n1, e⟩) ⟨fun _ => u, hu, ((ev.continuous.tendsto fun _ => u).eventually
      (shift_two.and (isOpen_ball.mem_nhds hu))).mono fun t ht => ⟨_, rfl, pa _ ht.2 ▸ ht.1⟩⟩
  obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, -⟩ := (((l1 g r B).2 l _).2 n1).2.2.1 (z 0) (square_cubic_bound ⟨0, hz, rfl⟩)
  refine ⟨l, matrix_right_inverse, fun t ht => matrix_left_inverse.ge (square_cubic_bound ⟨fun _ => t, ht, rfl⟩), fun a' b ha hb => ?_⟩
  have : ∀ p, ∃ k, ∀ v ∈ U.Ω, U.x v (C.f p) = matrix_quadratic_form_bounds.F.proportional_entries_from (slice_by_index (theta_series_lie_algebra.co M) θ) c₀ (G.scaled_y0 v) k := by
    rintro (p | p)
    · obtain ⟨k, e⟩ := Y.cf p
      refine ⟨(k, c₀.2), fun v h => ?_⟩
      rw [f₁, e]
      exact (congrFun (hU v h).2.1 _).trans (((Y.rat _ (hU v h).1).2 k).trans (mul_div_mul_right _ _ (hU v h).2.2.1).symm)
    · obtain ⟨k, e⟩ := f₂ p
      refine ⟨(c₀.1, k), fun v h => ?_⟩
      rw [e]
      exact ((hU v h).2.2.2 k).trans (mul_div_mul_left _ _ (Y.rat _ (hU v h).1).1).symm
  choose f hf using this
  have iterated_covering_nonvanishing : generic_point_condition_symmetric_matrix_foundation 0 fun u (i : s) => Sum.elim (α u) (fun p => matrix_quadratic_form_bounds.F.proportional_entries_from (slice_by_index (theta_series_lie_algebra.co M) θ) c₀ (z u) (f p)) i.1 := fun P hP' => by
    refine ind P ?_
    filter_upwards [hP', ball_mem_nhds _ hP.pos, ball_mem_nhds (0 : ℂ) one_pos] with u h1 h2 h3
    simpa only [hf _ _ (C.sub (hP.mem h2)), pa u h3] using h1
  have h1 := finset_card_bound_by_rank s _ iterated_covering_nonvanishing (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _
    ((a.G.f.trans_degree_bound _ _ a' _ α jet_implies (fun p t ht => (analyticAt_pi_iff.1 (han t ht) p).differentiableAt.differentiableWithinAt) ha).2
      fun p => (lin p).elim fun P e => ⟨Polynomial.X - Polynomial.C P, ⟨0, hz, ((Polynomial.monic_X_sub_C _).map _).ne_zero⟩,
        fun t ht => by simp [e t ht]⟩) (by
    rintro (p | p) hp
    · exact ⟨p, fun u _ => rfl⟩
    · simp at hp)
  have h2 := finset_card_bound_by_rank s _ iterated_covering_nonvanishing (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u _ => rfl⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  rw [Fintype.card_coe] at degree_triple
  omega
end automorphic_transfer_framework.A
end
