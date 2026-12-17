import Proofs.smooth_subalgebra_separation
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.analytic_continuation_smooth_submodule
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra.good_uniformization_hypotheses almost_complex_lattice_automorphic.group_action_analytic_solution almost_complex_lattice_automorphic.L NormedSpace
def analytic_continuation_property_analytic_continuation_smooth_submodule : Prop := def_inductive_property_over_bases fun D M _ _ θ => ∀ W, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) W →
  ∃ (B : Set (vec_2 D.n ℝ)) (h : vec_2 D.n ℝ → ℂ) (U : nat_le_mul_class D.n), B ⊆ W ∧ h ∈ matrix_quadratic_form_bounds.F.theta_specialization θ ∧ (∃ y ∈ W, h y ≠ 0) ∧
    (∀ y ∈ W, h y ≠ 0 → y ∈ jet_universe_contains_special_set (D.tag_of M) B) ∧ D.irreducible_set_property B ∧
    (∀ y ∈ B, D.stewart_theorem_identity U y ∧ B ⊆ D.shifted_set U y ∧ ∀ f, D.smooth_decay_condition f → (∀ᶠ x in 𝓝[B] y, f x = 0) → ∀ x ∈ B, f x = 0) ∧
    ∃ Γ ≤ D.tag_of M, ∃ 𝓡 : Subalgebra ℂ (vec_2 D.n ℝ → ℂ), (∀ γ ∈ Γ, ∀ y ∈ B, multiplicative_action_instance γ y ∈ B) ∧ N.matrix_regularity_and_sqrt.is_polynomial_function_analytic_geometry_and_lie_algebra 𝓡 unit_conjugate ∧
      ∀ F ∈ 𝓡, ∀ x, (∀ γ ∈ Γ, F (multiplicative_action_instance γ x) = 0) → ∀ y ∈ B, ∀ z ∈ real_span_lie U, ∀ γ ∈ Γ,
        F (multiplicative_action_instance γ (exp (ad D.L ℝ (ad D.L ℝ y *ᵥ z)) *ᵥ x)) = 0
theorem analytic_continuation_proof (u1 : beta_representation_prop) (double_submodule_via_product : derivation_integrality) (key : degree_growth_transfer) (specialized_chart_implication : pair_transition_existence) (chart_data_nonempty : domain_topology_conditions) (product_height : m_property) (G_property_6 : prime_ideal_zero_locus_existence) (main_implies_analytic : group_action_analytic_solution.lattice_fundamental_domain_bound) (symmetric_matrix_foundation_2 : group_action_analytic_solution.identity_principle_on_preconnected)
    (w_condition_implies_k_condition : group_action_analytic_solution.prime_ideal_zero_locus_covering) (mon : group_action_analytic_solution.analytic_selection_on_convex_set) (ub : derivation_approximation_framework) : analytic_continuation_property_analytic_continuation_smooth_submodule := by
  intro D M κ _ θ 𝒯 hM h3 hB W hW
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
  obtain ⟨R, r1, r2⟩ := specialized_chart_implication D c M a ρ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation h₁ h₂ pair_relation_preserves_integrality
  obtain ⟨Φ, hΦ, phi_zero⟩ := hhom (MvPolynomial.rename i Q.h)
  simp only [MvPolynomial.eval_rename] at phi_zero
  have h_wronskian_vanish : ∀ p ∈ S, c.pt p.2.1 ∈ W := fun p hp => (hiff _ (hO p hp).2).1 (hxp _ ▸ (hS p hp).2.1)
  have analytic := fun f hf p hp => ((jet_implies f).1 hf _ (hO p hp).1).comp_of_eq (analyticAt_fst.comp (analyticAt_snd (p := p))) rfl
  have minimum_exponential_sum_implies_zero_derivative : ∀ γ x, int_to_real_matrix_map (R.ρ γ) *ᵥ x = multiplicative_action_instance γ.1 x := fun γ x => congrArg (int_to_real_matrix_map · *ᵥ x) (r1 γ)
  refine ⟨(fun p => c.pt p.2.1) '' S, Φ, V, ?_, hΦ, ?_, fun y hy h0 => ?_, fun f f' hf hf' h => ?_,
    fun y hy => ⟨(hV.exists_intermediate_set y hy).1, (hV.exists_intermediate_set y hy).2, fun f hf z => ?_⟩, Γ.map (D.tag_of M).subtype,
    Subgroup.map_subtype_le _, integrality_transfer_through_injective_map R, ?_, lift_to_extended_index u1 double_submodule_via_product D.mem (fun γ => r1 γ ▸ ad_int_equivariance (polynomial_data_structure.membership_implies_condition γ.2))
      fun w => ⟨_, (r2 w).trans (ad_smul_linear_bilinear_symplectic_bounds _ _).symm⟩, fun F hF x z => ?_⟩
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
      ⟨analytic f hf p hp, analytic f' hf' p hp, h hp⟩
  · obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨r, height_zero_real, 𝓑, -, bound_iterated, k_leq_R_bound⟩ := hcov.loc p.1 (hcov.mem p hp).1
    obtain ⟨γ, hγ, σ, hσ, e⟩ := k_leq_R_bound p hp (mem_ball_self height_zero_real)
    have m := (bound_iterated σ hσ).2 _ (mem_ball_self height_zero_real)
    have t := ((bound_iterated σ hσ).1 _ (mem_ball_self height_zero_real)).continuousAt
    have t1 := (((prove_group_action_analyticity _ (σ p.1).1).2 γ ((hcov.mem _ m).2 γ hγ)).1.continuousAt.comp (f := fun w => (σ w).1) t.fst).prodMk t.snd
    have ev := mem_of_superset (ball_mem_nhds p.1 height_zero_real) fun w hw => hcov.u_range_countable γ hγ _ ((bound_iterated σ hσ).2 w hw)
    have tt : Tendsto (fun w => c.pt (fiber_action_on_point γ (σ w)).1) (𝓝 p.1) (𝓝[(fun p => c.pt p.2.1) '' S] c.pt p.2.1) :=
      tendsto_nhdsWithin_iff.2 ⟨(c.analytic.1 _ (hO p hp).1).continuousAt.tendsto.comp (by rw [e]; exact t1.fst),
        mem_of_superset ev fun w hw => ⟨_, hw, rfl⟩⟩
    exact Set.forall_mem_image.2 (main_implies_analytic _ _ _ _ S Γ hcov hconn.isPreconnected (fun p => f (c.pt p.2.1))
      (fun p hp => (analytic f hf p hp).restrictScalars) ⟨p.1, fun w => fiber_action_on_point γ (σ w), t1, Filter.Eventually.and ev
        (tt.eventually z)⟩)
  · rintro _ ⟨δ, hδ, rfl⟩ _ ⟨p, hp, rfl⟩
    exact ⟨_, hcov.u_range_countable δ hδ p hp, ac δ p hp⟩
  rintro _ ⟨p, hp, rfl⟩ w hw _ ⟨δ, hδ, rfl⟩
  refine (congrArg F (minimum_exponential_sum_implies_zero_derivative δ _)).symm.trans (level_c_preservation key hcov hconn hF (fun γ m => minimum_exponential_sum_implies_zero_derivative γ x ▸ z _ ⟨γ, m, rfl⟩)
    (Submodule.mem_comap.1 (ad_real_span_closure (L := D.L) (y := c.pt p.2.1) (W := Submodule.comap (ad_linear_map_simultaneous_diagonalization_lie D.L ℝ) _) (fun x hx => ?_) w hw)) δ hδ)
  obtain ⟨m, t, γ, h1, h2⟩ := hV.span x hx
  have e : ad D.L ℚ x = ∑ j, t j • (int_vec_to_rat (γ j) - 1) := Matrix.ext_of_mulVec_single fun k => ad_L_injective_char_zero D.mem (by
    rw [ad_antisymmetry_lie_algebra_adjoint_properties, h2, sum_mulVec, ad_finset_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [smul_mulVec, ad_smul_linear_bilinear_symplectic_bounds, sub_mulVec, one_mulVec, ad_subtractive_simultaneous_diagonalization_lie, show int_vec_to_rat (γ j) = gl_int_to_matrix_R ℚ (γ j) from rfl,
        ad_conjugation_by_int (polynomial_data_structure.membership_implies_condition (M := M) ((h1 j).elim fun δ z => z.2 ▸ δ.2))])
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, ad_real_commutes_with_coe, e, show map_to_real_x (∑ j, t j • (int_vec_to_rat (γ j) - 1)) = ∑ j, (t j : ℝ) • (gl_int_to_matrix_R ℝ (γ j) - 1) from
    Matrix.ext fun i l => by simp [map_to_real_x, int_vec_to_rat, Matrix.sum_apply, one_apply, apply_ite (Rat.cast : ℚ → ℝ)], sum_mulVec]
  refine neg_mem (sum_mem fun j _ => ?_)
  obtain ⟨β, hβ, b⟩ := h1 j
  rw [smul_mulVec, sub_mulVec, one_mulVec]
  refine Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ (two_ne_zero' ℝ)).1
    (Submodule.subset_span ⟨_, hcov.u_range_countable β hβ p hp, p, hp, ?_⟩))
  rw [r2, r2, map_smul, map_sub, smul_sub, ← b]
  exact congrArg (fun y => (2 : ℝ) • ad D.L ℝ y - _) (ac β p hp).symm

theorem downstream_consequence (ch : N.arc_relation_property) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (al : master_axioms) (derive_transcendence_axioms_from_chain : F.axiom_compact_finiteness) (partial_sum_mul_element : analytic_continuation_property_analytic_continuation_smooth_submodule) : irreducibility_and_local_analyticity := fun D M κ _ θ 𝒯 M0 block_matrix_type hB => by
  have a1 : ∀ x : vec_2 D.n ℝ, multiplicative_action_instance 1 x = x := fun x => (congrArg (· *ᵥ x) gl_int_to_matrix_R_one).trans (one_mulVec x)
  refine ⟨fun x hx P z y' hy' => ?_, fun W hW => ?_⟩
  · have n0 : D.compatible_tau_lie ⊤ D.y₀ := ⟨polynomial_data_structure.y0_in_X_adjoint_action_invariant_subspace, fun _ _ _ _ => trivial, fun _ _ => mem_real_span_top⟩
    have hW := (al D M _ θ 𝒯 M0 block_matrix_type hB _ _ n0).1
    obtain ⟨B, h, U, -, h1, ⟨y₁, m1, n1⟩, h2, -, h3, Γ, le, 𝓡, -, predicate_from_base_condition, k⟩ := partial_sum_mul_element D M _ θ 𝒯 M0 block_matrix_type hB _ hW
    obtain ⟨-, -, y, hy, -⟩ := h2 _ m1 n1
    obtain ⟨t, sub, -⟩ := h3 y hy
    have h5 := (hW.2.2 _ {x ∈ D.X | ∀ f ∈ ({h} : Set _), f x = 0} (al D M _ θ 𝒯 M0 block_matrix_type hB _ _ t.1).1.1
      ⟨_, Set.singleton_subset_iff.2 h1, rfl⟩ fun x m => (ne_or_eq (h x) 0).imp
        (fun k => (h2 x m k).imp fun _ k => ⟨k.1, k.2.imp fun _ k => ⟨sub k.1, k.2⟩⟩)
        fun k => ⟨hW.1.elim fun _ e => (e.2.le m).1, fun f e => e ▸ k⟩).resolve_right fun k => n1 ((k m1).2 h rfl)
    obtain ⟨γ, hγ, reduction_coordinate_height_dichotomy⟩ := (derive_transcendence_axioms_from_chain D U y t.1).2 M _ _ n0 fun x m => h5 ⟨1, one_mem _, x, m, (a1 x).symm⟩
    have h7 : D.X ⊆ D.shifted_set U y := by
      have := Set.image_mono (f := multiplicative_action_instance γ⁻¹) (show D.X ⊆ _ from fun x m => reduction_coordinate_height_dichotomy ⟨m, mem_real_span_top⟩)
      rwa [(polynomial_data_structure.membership_implies_condition (inv_mem hγ)).2, ← action_composition_group_action_height_bounds_2, inv_mul_cancel, gl_rep_one] at this
    obtain ⟨F, hF, e⟩ := rational_num_bound ch predicate_from_base_condition P
    obtain ⟨z₁, i_two_ge_one, e1⟩ := orbit_decomposition_via_ad_exp galois_gl_finite_fiber_3 t.1 (h7 hx)
    obtain ⟨z₂, inv_gamma_mul_eq_one, e2⟩ := orbit_decomposition_via_ad_exp galois_gl_finite_fiber_3 t.1 (h7 hy')
    have := k F hF _ (k F hF x (fun γ m => (e _ (polynomial_data_structure.group_action_preserves_subset (polynomial_data_structure.membership_implies_condition (le m)) hx)).1 (z γ (le m))) y hy _ (neg_mem i_two_ge_one))
      y hy _ inv_gamma_mul_eq_one 1 (one_mem _)
    rw [a1, e1, mulVec_neg, ad_negation_simultaneous_diagonalization_lie, mulVec_mulVec y, mul_eq_one_comm.1 (exp_neg_exp_identity _), one_mulVec, ← e2] at this
    exact (e _ hy').2 this
  obtain ⟨B, h, U, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T, poly_struct_invariance, Γ, -, 𝓡, st, predicate_from_base_condition, k⟩ := partial_sum_mul_element D M _ θ 𝒯 M0 block_matrix_type hB _ hW
  refine ⟨B, h, U, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T, fun y hy => ⟨(poly_struct_invariance y hy).1, (poly_struct_invariance y hy).2.1, (poly_struct_invariance y hy).2.2, fun P z x hx => ?_⟩⟩
  obtain ⟨F, hF, e⟩ := rational_num_bound ch predicate_from_base_condition P
  obtain ⟨w, i, e1⟩ := orbit_decomposition_via_ad_exp galois_gl_finite_fiber_3 (poly_struct_invariance y hy).1.1 hx
  have := k F hF y (fun γ m => (e _ ((poly_struct_invariance y hy).2.1 (st γ m y hy)).1).1 (z _ (st γ m y hy))) y hy w i 1 (one_mem _)
  rw [a1, ← e1] at this
  exact (e _ hx.1).2 this
end almost_complex_lattice_automorphic.H.analytic_continuation_smooth_submodule
