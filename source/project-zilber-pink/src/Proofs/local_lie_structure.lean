import Proofs.uniform_norm_bounds
import Proofs.reindex_finset_card_bound
import Proofs.diophantine_lie_approximation
import Proofs.adjoint_trace_form
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_solution
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra.good_uniformization_hypotheses
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds is_algebraically_dependent)
variable {D : data_bundle_almost_complex_lattice_automorphic} {M : ℕ}

theorem support_function_set {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {𝒯} (h : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting X θ 𝒯) {y : A} (hy : y ∈ X) {c₀ : κ}
    (h0 : θ y c₀ ≠ 0) : ∃ T ∈ 𝒯, ∃ 𝒰 : Finset κ, T ⊆ 𝒰 ∧ c₀ ∈ 𝒰 ∧ y ∈ nonvanishing_product_set X θ 𝒰 := by
  classical
  obtain ⟨T, hT, n⟩ := h.Z_F_family y hy
  exact ⟨T, hT, insert c₀ T, Finset.subset_insert _ _, Finset.mem_insert_self _ _, hy, Finset.prod_ne_zero_iff.2 fun k hk =>
    (Finset.mem_insert.1 hk).elim (fun e => e ▸ h0) (Finset.prod_ne_zero_iff.1 n k)⟩

theorem extended_hypotheses_conjunction_holds (n1 : height_bound_implications) (t1 : matrix_quadratic_form_bounds.transcendence_degree_bound_matrix_quadratic_form_bounds) : main_theorem_hypothesis_conjunction := by
  intro chart_data_nonempty triple_product_cubic_bound blowup_nonempty base_hypotheses_2 core mon top hermitian_det_algebraic_integer ub conn D M κ _ θ 𝒯 hM h3 hB y c₀ perturbed_matrix h0
  classical
  obtain ⟨c, hc⟩ := chart_data_nonempty D
  obtain ⟨a₀, ρ₀, auxiliary_element_data, bounded_degree_condition_witness_weighted_valuation, pair_relation_preserves_integrality, h₁, h₂⟩ := hc M
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have commutator_maps_B_to_L := fun t ht => c.bij.2 _ (perturbed_matrix.2.1 t ht)
  obtain ⟨A, hA⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have lin : ∀ t ∈ ball (0 : ℂ) 1, ∀ p, c.cd (y t) p = ∑ i, LinearMap.toMatrix' A p i * D.co D.y₀ (y t) i := fun t ht p =>
    (congrFun (LinearMap.congr_fun hA _) p).symm.trans (by
      rw [← (commutator_maps_B_to_L t ht).2.2]; exact congrFun (LinearMap.toMatrix'_mulVec A _).symm p)
  have jet_implies : matrix_quadratic_form_bounds.smooth_decay_condition fun t => c.cd (y t) := fun p =>
    (DifferentiableOn.fun_sum fun i _ => (perturbed_matrix.1 i).const_mul _).congr fun t ht => lin t ht p
  have han : AnalyticOnNhd ℂ (fun t => c.cd (y t)) (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (jet_implies p).analyticOnNhd isOpen_ball t ht
  obtain ⟨T, hT, 𝒰, s1, s2, cancellation_mod_three⟩ := support_function_set hB.model (perturbed_matrix.2.1 0 hz) (h0 0 hz)
  obtain ⟨U, -, sym_implies, hx, -, -, zc, im⟩ := ub D c M a₀ ρ₀ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation h₁ h₂ pair_relation_preserves_integrality κ θ 𝒯 hM hB T hT 𝒰 s1 c₀ s2
  have m0 : c.cd (y 0) ∈ U.Ω := sym_implies ▸ ⟨(commutator_maps_B_to_L 0 hz).1, by rwa [Set.mem_preimage, (commutator_maps_B_to_L 0 hz).2.1]⟩
  obtain ⟨P, hP⟩ := zc ⟨_, m0⟩
  obtain ⟨f, hf⟩ := im _ m0
  obtain ⟨C, inverse_twelve_k_sq⟩ := conn D c M a₀ ρ₀ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation h₁ h₂ pair_relation_preserves_integrality κ θ 𝒯 U P c₀ f hM h3 hB hP
    (fun v boolean_component_weight => ⟨Finset.prod_ne_zero_iff.1 (sym_implies.subset boolean_component_weight).2.2 _ s2, fun k => by rw [hx]; rfl⟩) _ m0 hf
  obtain ⟨s, t, ρ, a, hP, hind⟩ := triple_product_cubic_bound _ _ U (fun t => c.cd (y t)) C (han 0 hz) fun h => by
    obtain ⟨t, ht, n⟩ := perturbed_matrix.2.2
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h ht
    exact n ((commutator_maps_B_to_L t ht).2.1.symm.trans ((congrArg c.pt this).trans (commutator_maps_B_to_L 0 hz).2.1))
  have block_extract_lower_right : ball (0 : ℂ) (min ρ 1) ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
  have p0 := lt_min hP.pos one_pos
  replace hP : main_hypothesis_bundle_derivation_property_equivalence C _ (min ρ 1) a := ⟨p0, hP.analytic_on_ball.mono block_extract_lower_right, hP.mem.mono_left block_extract_lower_right, hP.analytic_at_coefficient.mono block_extract_lower_right, fun Q h =>
    (n1 _).2 _ a (convex_ball _ _).isPreconnected hP.analytic_at_coefficient hP.ind 0 (mem_ball_self hP.pos) Q
      (mem_of_superset (ball_mem_nhds 0 p0) h), hP.ne, fun p => (hP.alg_dependence_2 p).imp fun _ x => ⟨x.1, fun w h => x.2 w (block_extract_lower_right h)⟩,
    fun p => (hP.etale_nonvanishing_coefficient p).imp fun _ x => ⟨x.1, fun w h => x.2 w (block_extract_lower_right h)⟩,
    fun i j => (hP.algebraic_dependence_g i j).imp fun _ x => ⟨x.1, fun w h => x.2 w (block_extract_lower_right h)⟩⟩
  obtain ⟨R⟩ := blowup_nonempty _ _ s t U _ C _ _ a hP
  obtain ⟨X⟩ := base_hypotheses_2 _ _ s t U _ C _ _ a hP R
  obtain ⟨u, hu, S, Γ, 𝔥, E, -, block_to_move_alt, cn, -, sec, -, lie, co_exp_ad_eq_xi, hE, homogeneous_form_eval_diophantine_approximation_main_2⟩ := core _ _ s t U _ C _ _ a hP X
  obtain ⟨V, hV⟩ := mon D c M a₀ ρ₀ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation h₁ h₂ pair_relation_preserves_integrality _ _ _ S Γ block_to_move_alt cn
  have bound_iterated : ∀ u ∈ X.Δ, u ∈ ball (0 : ℂ) 1 := fun u h => ball_subset_ball (min_le_right _ _) (X.sub h)
  have hS := fun u (h : u ∈ X.Δ) => (congrArg c.pt (X.fiber_image_set_finite_branch_covering u h)).trans (commutator_maps_B_to_L u (bound_iterated u h)).2.1
  have product_height := (top D c M a₀ ρ₀ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation h₁ h₂ pair_relation_preserves_integrality _ Γ V 𝔥 E _ (commutator_maps_B_to_L u (bound_iterated u hu)).1 · hV lie co_exp_ad_eq_xi homogeneous_form_eval_diophantine_approximation_main_2 rfl)
  replace product_height := product_height ⟨_, (sec _ (X.perturbed_matrix.maps hu)).1, congrArg c.pt (X.fiber_image_set_finite_branch_covering u hu)⟩
  obtain ⟨kappa_injective, matrix_right_inverse⟩ := hV.exists_intermediate_set _ ⟨_, (sec _ (X.perturbed_matrix.maps hu)).1, hS u hu⟩
  obtain ⟨matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := hermitian_det_algebraic_integer D V y u perturbed_matrix (bound_iterated u hu) kappa_injective.1 (mem_of_superset (X.perturbed_matrix.isOpen.mem_nhds hu)
    fun w hw => matrix_right_inverse ⟨_, (sec _ (X.perturbed_matrix.maps hw)).1, hS w hw⟩)
  refine ⟨V, matrix_left_inverse, pair_four_eq_neg_2, fun a' b ha hb => ?_⟩
  have h1 := finset_card_bound_by_rank s _ hind (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _
    ((t1 _ _ a' _ _ perturbed_matrix.1 jet_implies ha).2 fun p => ⟨Polynomial.X - Polynomial.C (∑ i, MvPolynomial.C (LinearMap.toMatrix' A p i) *
      MvPolynomial.X i), ⟨0, hz, ((Polynomial.monic_X_sub_C _).map _).ne_zero⟩, fun t ht => by
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        lin t ht p]
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, sub_self]⟩) (by
    rintro (p | p) hp
    · exact ⟨p, fun u _ => rfl⟩
    · simp at hp)
  have h2 := finset_card_bound_by_rank s _ hind (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u h => by
        rw [Sum.elim_inr, inverse_twelve_k_sq, hx]
        exact congrArg (matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ · (f p)) (commutator_maps_B_to_L u h).2.1⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  rw [(commutator_maps_B_to_L u (bound_iterated u hu)).2.1, ← unit_shift_lemma] at product_height
  rw [Fintype.card_coe] at hE
  omega

theorem closure_under_operation_from_state_machine : alternative_conclusion := by
  intro chart_data_nonempty product_height G_property_6 symmetric_matrix_foundation_2 w_condition_implies_k_condition mon ub D M κ _ θ 𝒯 hM h3 hB W hW
  obtain ⟨c, hc⟩ := chart_data_nonempty D
  obtain ⟨a, ρ, auxiliary_element_data, bounded_degree_condition_witness_weighted_valuation, pair_relation_preserves_integrality, h₁, h₂⟩ := hc M
  obtain ⟨-, -, -, -, jet_implies⟩ := product_height D c
  have hWs : ∀ y ∈ W, y ∈ D.X := fun y h => by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact h.1
  obtain ⟨one_le_y_x, hy1⟩ := hW.2.1
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (hB.model.ne one_le_y_x (hWs _ hy1))
  obtain ⟨T, hT, 𝒰, s1, s2, cancellation_mod_three⟩ := support_function_set hB.model (hWs _ hy1) h0
  obtain ⟨U, -, sym_implies, hx, sep, -⟩ := ub D c M a ρ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation h₁ h₂ pair_relation_preserves_integrality κ θ 𝒯 hM hB T hT 𝒰 s1 c₀ s2
  obtain ⟨hhom, hprime⟩ := G_property_6 _ _ D.X θ 𝒰 _ s2
  obtain ⟨P, hP, one_point_weighted_sum_probabilistic_independence_bounds, hiff⟩ := hprime (fun x hx0 => hB.model.image x
    (Function.ne_iff.2 ⟨c₀, Finset.prod_ne_zero_iff.1 hx0 _ s2⟩) ⟨T, hT, Finset.prod_ne_zero_iff.2 fun k hk =>
      Finset.prod_ne_zero_iff.1 hx0 _ (s1 hk)⟩) W hW ⟨one_le_y_x, hy1, cancellation_mod_three⟩
  have hxp : ∀ v, U.x v = dx_ratio_eq_co_ratio θ c₀ 𝒰 (c.pt v) := fun v => by rw [hx]
  have sym_index_var : ∀ y ∈ nonvanishing_product_set D.X θ 𝒰, c.cd y ∈ U.Ω ∧ U.x (c.cd y) = dx_ratio_eq_co_ratio θ c₀ 𝒰 y := fun y h =>
    ⟨sym_implies ▸ ⟨(c.bij.2 y h.1).1, by rwa [Set.mem_preimage, (c.bij.2 y h.1).2.1]⟩, by rw [hxp, (c.bij.2 y h.1).2.1]⟩
  obtain ⟨n, i, Q, S, Γ, -, hcov, hconn, hS, h_morphism_eval_4⟩ := w_condition_implies_k_condition _ _ U P hP fun z hz => by
    obtain ⟨y, hy, rfl⟩ := one_point_weighted_sum_probabilistic_independence_bounds hz
    exact ⟨_, (sym_index_var y hy).1, (sym_index_var y hy).2⟩
  have hO := fun p hp => sym_implies.subset (hS p hp).1.2.1
  have ac := fun (γ : D.tag_of M) p hp => (congrArg c.pt (extend_action_on_domain γ (hO p hp).1)).trans (pair_relation_preserves_integrality.scaled_y0 γ (hO p hp).1)
  obtain ⟨V, hV⟩ := mon D c M a ρ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation h₁ h₂ pair_relation_preserves_integrality _ _ _ S Γ hcov hconn
  obtain ⟨Φ, hΦ, phi_zero⟩ := hhom (MvPolynomial.rename i Q.h)
  simp only [MvPolynomial.eval_rename] at phi_zero
  have h_wronskian_vanish : ∀ p ∈ S, c.pt p.2.1 ∈ W := fun p hp => (hiff _ (hO p hp).2).1 (hxp _ ▸ (hS p hp).2.1)
  refine ⟨(fun p => c.pt p.2.1) '' S, Φ, V, ?_, hΦ, ?_, fun y hy h0 => ?_, fun f f' hf hf' h => ?_, hV.exists_intermediate_set,
    fun x hx => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact h_wronskian_vanish p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, h_wronskian_vanish p hp, (phi_zero _ (hO p hp).2.1).2 ⟨(hO p hp).2, by rw [← hxp, (hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h3, h4⟩ := (phi_zero _ (hWs y hy)).1 h0
    obtain ⟨p, hp, hpx⟩ := h_morphism_eval_4 _ ((hiff _ h3).2 hy) h4
    obtain ⟨γ, -, hh⟩ := sep _ (hS p hp).1.2.1 _ (sym_index_var y h3).1 (hpx.trans (sym_index_var y h3).2.symm)
    exact ⟨γ.1, γ.2, _, ⟨p, hp, rfl⟩, (c.bij.2 y h3.1).2.1.symm.trans ((congrArg c.pt hh).trans (ac γ p hp))⟩
  · simp only [Set.forall_mem_image] at h ⊢
    exact symmetric_matrix_foundation_2 _ _ _ _ S Γ hcov hconn.isPreconnected (fun p => f (c.pt p.2.1)) (fun p => f' (c.pt p.2.1)) fun p hp =>
      ⟨((jet_implies f).1 hf _ (hO p hp).1).comp_of_eq (analyticAt_fst.comp analyticAt_snd) rfl,
        ((jet_implies f').1 hf' _ (hO p hp).1).comp_of_eq (analyticAt_fst.comp analyticAt_snd) rfl, h hp⟩
  · obtain ⟨m, t, γ, h1, h2⟩ := hV.span x hx
    have lv : ∀ j, γ j ∈ D.tag_of M := fun j => (h1 j).elim fun δ z => z.2 ▸ δ.2
    refine ⟨m, t, γ, fun j => ⟨lv j, ?_⟩, Matrix.ext_of_mulVec_single fun k => L.ad_L_injective_char_zero D.mem ?_⟩
    · obtain ⟨δ, hδ, e⟩ := h1 j
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hcov.u_range_countable δ hδ p hp, (ac δ p hp).trans (congrArg (multiplicative_action_instance · _) e)⟩
    · rw [L.ad_antisymmetry_lie_algebra_adjoint_properties, h2, sum_mulVec, L.ad_finset_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [smul_mulVec, L.ad_smul_linear_bilinear_symplectic_bounds, sub_mulVec, one_mulVec, L.ad_subtractive_simultaneous_diagonalization_lie, L.ad_conjugation_by_int (polynomial_data_structure.membership_implies_condition (lv j))]
end almost_complex_lattice_automorphic.group_action_analytic_solution
